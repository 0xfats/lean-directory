import LeanGuard

open LeanGuard

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    simp only [decLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    omega

private theorem encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w →
    encLE w (decLE k) = k := by
  intro w
  induction w with
  | zero =>
    intro k hk
    cases k with
    | nil => rfl
    | cons b bs => simp at hk
  | succ w ih =>
    intro k hk
    cases k with
    | nil => simp at hk
    | cons b bs =>
      have hlen : bs.length = w := by simpa using hk
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      simp only [decLE, encLE]
      have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
      have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
      rw [hmod, hdiv, ih bs hlen]
      simp

private theorem takeN_spec {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : k.length = w ∧ bs = k ++ r := by
  unfold takeN at h
  split at h
  · rename_i hle
    injection h with h
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
    exact ⟨List.length_take_of_le hle, (List.take_append_drop w bs).symm⟩
  · cases h

private theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => rw [ht] at h; cases h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some] at h
    injection h with h
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
    obtain ⟨hlen, rfl⟩ := takeN_spec ht
    constructor
    · have := decLE_lt k
      rwa [hlen] at this
    · rw [encLE_decLE w k hlen]

private theorem done_spec {α : Type} {a b : α} {r : Bytes}
    (h : done a r = some b) : r = [] ∧ a = b := by
  unfold done at h
  split at h
  · rename_i hr
    injection h with h
    exact ⟨hr, h⟩
  · cases h

/-- One `readLE` then `done`. -/
private theorem read_done {w : Nat} {r : Bytes} {f : Nat → Op} {op : Op}
    (h : (do let (n, r') ← readLE w r; done (f n) r') = some op) :
    ∃ n, n < 256 ^ w ∧ op = f n ∧ r = encLE w n := by
  cases hread : readLE w r with
  | none => rw [hread] at h; cases h
  | some p =>
    obtain ⟨n, r'⟩ := p
    simp only [hread, bind, Option.bind] at h
    obtain ⟨hr', hop⟩ := done_spec h
    subst hr'
    obtain ⟨hn, hd⟩ := readLE_spec hread
    exact ⟨n, hn, hop.symm, by simpa using hd⟩

/-- Two `readLE`s then `done`. -/
private theorem read_read_done {w₁ w₂ : Nat} {r : Bytes} {f : Nat → Nat → Op}
    {op : Op}
    (h : (do
      let (a, r') ← readLE w₁ r
      let (d, r2) ← readLE w₂ r'
      done (f a d) r2) = some op) :
    ∃ a d, a < 256 ^ w₁ ∧ d < 256 ^ w₂ ∧ op = f a d ∧
      r = encLE w₁ a ++ encLE w₂ d := by
  cases hread : readLE w₁ r with
  | none => rw [hread] at h; cases h
  | some p =>
    obtain ⟨a, r'⟩ := p
    simp only [hread, bind, Option.bind] at h
    cases hread2 : readLE w₂ r' with
    | none => rw [hread2] at h; cases h
    | some p =>
      obtain ⟨d, r''⟩ := p
      simp only [hread2] at h
      obtain ⟨hr'', hop⟩ := done_spec h
      subst hr''
      obtain ⟨ha, hd1⟩ := readLE_spec hread
      obtain ⟨hd, hd2⟩ := readLE_spec hread2
      refine ⟨a, d, ha, hd, hop.symm, ?_⟩
      rw [hd1, hd2]
      simp

/-- One `takeN` then `done`, for escrow ops. -/
private theorem take_done {w : Nat} {r : Bytes} {f : Bytes → EscOp}
    {e : EscOp}
    (h : (do let (k, r') ← takeN w r; done (f k) r') = some e) :
    ∃ k, k.length = w ∧ e = f k ∧ r = k := by
  cases htake : takeN w r with
  | none => rw [htake] at h; cases h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [htake, bind, Option.bind] at h
    obtain ⟨hr', hop⟩ := done_spec h
    subst hr'
    obtain ⟨hlen, hd⟩ := takeN_spec htake
    exact ⟨k, hlen, hop.symm, by simpa using hd⟩

private theorem optKey_spec {r r' : Bytes} {k : Option Pubkey}
    (h : decodeOptKey r = some (k, r')) :
    (k = none ∧ r = 0 :: r') ∨
      ∃ key, k = some key ∧ key.length = 32 ∧ r = 1 :: key ++ r' := by
  unfold decodeOptKey at h
  split at h
  · rename_i r₀
    injection h with h
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
    exact Or.inl ⟨rfl, rfl⟩
  · rename_i r₀
    cases htake : takeN 32 r₀ with
    | none => rw [htake] at h; cases h
    | some p =>
      obtain ⟨key, r''⟩ := p
      simp only [htake, Option.map_some] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
      obtain ⟨hlen, hd⟩ := takeN_spec htake
      exact Or.inr ⟨key, rfl, hlen, by rw [hd]; simp⟩
  · cases h

private theorem lt64 {n : Nat} (h : n < 256 ^ 8) : n < 2 ^ 64 := by
  have he : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
  omega

private theorem lt32 {n : Nat} (h : n < 256 ^ 4) : n < 2 ^ 32 := by
  have he : (2 : Nat) ^ 32 = 256 ^ 4 := by decide
  omega

private theorem lt8 {n : Nat} (h : n < 256 ^ 1) : n < 2 ^ 8 := by
  have he : (2 : Nat) ^ 8 = 256 ^ 1 := by decide
  omega

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    split at h
    · rename_i r
      obtain ⟨n, hn, rfl, rfl⟩ := read_done h
      exact ⟨rfl, lt64 hn, rfl⟩
    · cases h
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    split at h
    · rename_i r
      obtain ⟨n, hn, rfl, rfl⟩ := read_done h
      exact ⟨rfl, lt64 hn, rfl⟩
    · rename_i r
      obtain ⟨a, dd, ha, hd, rfl, rfl⟩ := read_read_done h
      exact ⟨rfl, ⟨lt64 ha, lt8 hd⟩, rfl⟩
    · rename_i r
      obtain ⟨n, hn, rfl, rfl⟩ := read_done h
      exact ⟨rfl, lt64 hn, rfl⟩
    · rename_i r
      obtain ⟨a, dd, ha, hd, rfl, rfl⟩ := read_read_done h
      exact ⟨rfl, ⟨lt64 ha, lt8 hd⟩, rfl⟩
    · rename_i r
      cases hread : readLE 1 r with
      | none => rw [hread] at h; cases h
      | some p =>
        obtain ⟨t, r'⟩ := p
        simp only [hread, bind, Option.bind] at h
        cases hkey : decodeOptKey r' with
        | none => rw [hkey] at h; cases h
        | some p =>
          obtain ⟨key, r''⟩ := p
          simp only [hkey] at h
          obtain ⟨hr'', hop⟩ := done_spec h
          subst hr''
          obtain ⟨ht, hd1⟩ := readLE_spec hread
          subst hop
          rcases optKey_spec hkey with ⟨rfl, hd2⟩ | ⟨kkey, rfl, hlen, hd2⟩
          · refine ⟨rfl, ⟨lt8 ht, fun key hk => by cases hk⟩, ?_⟩
            show 6 :: encLE 1 t ++ [0] = 6 :: r
            rw [hd1, hd2]
            simp
          · refine ⟨rfl, ⟨lt8 ht, fun key hk => ?_⟩, ?_⟩
            · injection hk with hk
              subst hk
              exact hlen
            · show 6 :: encLE 1 t ++ 1 :: kkey = 6 :: r
              rw [hd1, hd2]
              simp
    · rename_i r
      obtain ⟨hr, hop⟩ := done_spec h
      subst hr
      subst hop
      exact ⟨rfl, trivial, rfl⟩
    · rename_i r
      obtain ⟨n, hn, rfl, rfl⟩ := read_done h
      exact ⟨rfl, lt64 hn, rfl⟩
    · rename_i r
      obtain ⟨a, dd, ha, hd, rfl, rfl⟩ := read_read_done h
      exact ⟨rfl, ⟨lt64 ha, lt8 hd⟩, rfl⟩
    · cases h
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i r
      obtain ⟨n, hn, rfl, rfl⟩ := read_done h
      exact ⟨rfl, lt32 hn, rfl⟩
    · rename_i r
      obtain ⟨n, hn, rfl, rfl⟩ := read_done h
      exact ⟨rfl, lt64 hn, rfl⟩
    · cases h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · rename_i r
      obtain ⟨a, hlen, rfl, rfl⟩ := take_done he
      exact ⟨rfl, hlen, rfl⟩
    · rename_i r
      obtain ⟨a, hlen, rfl, rfl⟩ := take_done he
      exact ⟨rfl, hlen, rfl⟩
    · rename_i r
      cases ht1 : takeN 32 r with
      | none => rw [ht1] at he; cases he
      | some p =>
        obtain ⟨ph, r1⟩ := p
        simp only [ht1, bind, Option.bind] at he
        cases ht2 : takeN 32 r1 with
        | none => rw [ht2] at he; cases he
        | some p =>
          obtain ⟨pay, r2⟩ := p
          simp only [ht2] at he
          cases ht3 : takeN 32 r2 with
          | none => rw [ht3] at he; cases he
          | some p =>
            obtain ⟨salt, r3⟩ := p
            simp only [ht3] at he
            cases hread : readLE 4 r3 with
            | none => rw [hread] at he; cases he
            | some p =>
              obtain ⟨n, r4⟩ := p
              simp only [hread] at he
              cases ht4 : takeN n r4 with
              | none => rw [ht4] at he; cases he
              | some p =>
                obtain ⟨proof, r5⟩ := p
                simp only [ht4] at he
                cases ht5 : takeN 105 r5 with
                | none => rw [ht5] at he; cases he
                | some p =>
                  obtain ⟨pv, r6⟩ := p
                  simp only [ht5] at he
                  obtain ⟨hr6, hop⟩ := done_spec he
                  subst hr6
                  subst hop
                  obtain ⟨hph, hd1⟩ := takeN_spec ht1
                  obtain ⟨hpay, hd2⟩ := takeN_spec ht2
                  obtain ⟨hsalt, hd3⟩ := takeN_spec ht3
                  obtain ⟨hn, hd4⟩ := readLE_spec hread
                  obtain ⟨hproof, hd5⟩ := takeN_spec ht4
                  obtain ⟨hpv, hd6⟩ := takeN_spec ht5
                  refine ⟨rfl, ⟨hph, hpay, hsalt, ?_, hpv⟩, ?_⟩
                  · rw [hproof]
                    exact lt32 hn
                  · show 2 :: (ph ++ (pay ++ (salt ++
                        (encLE 4 proof.length ++ (proof ++ pv))))) = 2 :: r
                    rw [hd1, hd2, hd3, hd4, ← hproof, hd5, hd6]
                    simp
    · injection he with he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · injection he with he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · rename_i r
      obtain ⟨a, hlen, rfl, rfl⟩ := take_done he
      exact ⟨rfl, hlen, rfl⟩
    · cases he
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    split at h
    · injection h with h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    · cases h
  | memo =>
    simp only [decodeOp] at h
    injection h with h
    subst h
    exact ⟨rfl, trivial, rfl⟩
