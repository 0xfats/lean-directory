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
    (h : readLE w bs = some (n, r)) : bs = encLE w n ++ r := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => rw [ht] at h; cases h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp only [ht, Option.map_some] at h
    injection h with h
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
    obtain ⟨hlen, rfl⟩ := takeN_spec ht
    rw [encLE_decLE w k hlen]

/-- Accepted compact-u16 bytes are exactly the canonical encoding. -/
private theorem decCompact_spec {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  cases bs with
  | nil => cases h
  | cons b0 r0 =>
    unfold decCompact at h
    by_cases hb0 : b0 < 0x80
    · simp only [hb0, ite_true] at h
      injection h with h
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
      have hn : b0.toNat < 0x80 := hb0
      simp [encCompact, hn]
    · simp only [hb0, ite_false] at h
      have hb0' : 128 ≤ b0.toNat := Nat.le_of_not_lt hb0
      have hb0'' : b0.toNat < 256 := UInt8.toNat_lt b0
      cases r0 with
      | nil => cases h
      | cons b1 r1 =>
        by_cases hb1 : b1 < 0x80
        · simp only [hb1, ite_true] at h
          by_cases hb1z : b1 = 0
          · simp only [hb1z, ite_true] at h
            cases h
          · simp only [hb1z, ite_false] at h
            injection h with h
            obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
            have hb1' : b1.toNat < 128 := hb1
            have hb1z' : b1.toNat ≠ 0 := by
              intro hc
              apply hb1z
              have e : UInt8.ofNat b1.toNat = b1 := by simp
              rw [hc] at e
              simpa using e.symm
            have hge : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hlt : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have hmod : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by
              omega
            have hdiv : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by
              omega
            unfold encCompact
            rw [ite_eq_right hge, ite_eq_left hlt, hmod, hdiv]
            simp
        · simp only [hb1, ite_false] at h
          have hb1' : 128 ≤ b1.toNat := Nat.le_of_not_lt hb1
          have hb1'' : b1.toNat < 256 := UInt8.toNat_lt b1
          cases r1 with
          | nil => cases h
          | cons b2 r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp only [hb2, ite_true] at h
              cases h
            · simp only [hb2, ite_false] at h
              injection h with h
              obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
              have hb2' : 1 ≤ b2.toNat ∧ b2.toNat ≤ 3 := by
                have hne : b2.toNat ≠ 0 := by
                  intro hc
                  apply hb2
                  left
                  have e : UInt8.ofNat b2.toNat = b2 := by simp
                  rw [hc] at e
                  simpa using e.symm
                have hle : b2.toNat ≤ 3 :=
                  Nat.le_of_not_lt (fun hc => hb2 (Or.inr hc))
                omega
              have hge : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                  + 16384 * b2.toNat < 0x80) := by omega
              have hge2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                  + 16384 * b2.toNat < 0x4000) := by omega
              have hmod : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                  + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
              have hdiv : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                  + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
              have hdiv2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80)
                  + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
              unfold encCompact
              rw [ite_eq_right hge, ite_eq_right hge2, hmod, hdiv, hdiv2]
              simp

/-- Canonical encoding of a compiled instruction. -/
private def encIx (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

/-- Canonical encoding of the shared message body. -/
private def encBody (m : Msg) : Bytes :=
  encLE 1 m.header.numSig ++ encLE 1 m.header.numROSigned ++
    encLE 1 m.header.numROUnsigned ++ encCompact m.keys.length ++
    m.keys.flatten ++ m.blockhash ++ encCompact m.ixs.length ++
    (m.ixs.map encIx).flatten

/-- Canonical encoding of a whole message. -/
private def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++ encBody m ++
    (if m.versioned then [0] else [])

private theorem readKeys_spec : ∀ (n : Nat) (r : Bytes) (keys : List Pubkey)
    (rest : Bytes), readKeys n r = some (keys, rest) →
    keys.length = n ∧ r = keys.flatten ++ rest := by
  intro n
  induction n with
  | zero =>
    intro r keys rest h
    injection h with h
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro r keys rest h
    unfold readKeys at h
    cases ht : takeN 32 r with
    | none => rw [ht] at h; cases h
    | some p =>
      obtain ⟨k, r'⟩ := p
      simp only [ht, bind, Option.bind] at h
      cases hk : readKeys n r' with
      | none => rw [hk] at h; cases h
      | some p =>
        obtain ⟨ks, rest'⟩ := p
        simp only [hk, Option.pure_def] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
        obtain ⟨hlen, hd⟩ := ih r' ks rest' hk
        obtain ⟨_, hd0⟩ := takeN_spec ht
        refine ⟨by simp [hlen], ?_⟩
        rw [hd0, hd]
        simp [List.append_assoc]

private theorem map_ofNat_toNat (as : Bytes) :
    (as.map UInt8.toNat).map UInt8.ofNat = as := by
  induction as with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem readIx_spec {r rest : Bytes} {ix : CIx}
    (h : readIx r = some (ix, rest)) : r = encIx ix ++ rest := by
  unfold readIx at h
  cases h1 : readLE 1 r with
  | none => rw [h1] at h; cases h
  | some p =>
    obtain ⟨pidx, r1⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : decCompact r1 with
    | none => rw [h2] at h; cases h
    | some p =>
      obtain ⟨na, r2⟩ := p
      simp only [h2] at h
      cases h3 : takeN na r2 with
      | none => rw [h3] at h; cases h
      | some p =>
        obtain ⟨as, r3⟩ := p
        simp only [h3] at h
        cases h4 : decCompact r3 with
        | none => rw [h4] at h; cases h
        | some p =>
          obtain ⟨nd, r4⟩ := p
          simp only [h4] at h
          cases h5 : takeN nd r4 with
          | none => rw [h5] at h; cases h
          | some p =>
            obtain ⟨d, r5⟩ := p
            simp only [h5, Option.pure_def] at h
            injection h with h
            obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
            obtain ⟨haslen, hd3⟩ := takeN_spec h3
            obtain ⟨hdlen, hd5⟩ := takeN_spec h5
            have hmap := map_ofNat_toNat as
            simp only [encIx, List.length_map, haslen, hdlen, hmap]
            rw [readLE_spec h1, decCompact_spec h2, hd3, decCompact_spec h4, hd5]
            simp [List.append_assoc]

private theorem readIxs_spec : ∀ (n : Nat) (r : Bytes) (ixs : List CIx)
    (rest : Bytes), readIxs n r = some (ixs, rest) →
    ixs.length = n ∧ r = (ixs.map encIx).flatten ++ rest := by
  intro n
  induction n with
  | zero =>
    intro r ixs rest h
    injection h with h
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro r ixs rest h
    unfold readIxs at h
    cases h1 : readIx r with
    | none => rw [h1] at h; cases h
    | some p =>
      obtain ⟨ix, r'⟩ := p
      simp only [h1, bind, Option.bind] at h
      cases h2 : readIxs n r' with
      | none => rw [h2] at h; cases h
      | some p =>
        obtain ⟨ixs', rest'⟩ := p
        simp only [h2, Option.pure_def] at h
        injection h with h
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp h
        obtain ⟨hlen, hd⟩ := ih r' ixs' rest' h2
        refine ⟨by simp [hlen], ?_⟩
        rw [readIx_spec h1, hd]
        simp [List.append_assoc]

private theorem decodeBody_spec {r rest : Bytes} {header : Header}
    {keys : List Pubkey} {bh : Bytes} {ixs : List CIx}
    (h : decodeBody r = some (header, keys, bh, ixs, rest)) :
    r = encLE 1 header.numSig ++ encLE 1 header.numROSigned ++
      encLE 1 header.numROUnsigned ++ encCompact keys.length ++
      keys.flatten ++ bh ++ encCompact ixs.length ++
      (ixs.map encIx).flatten ++ rest := by
  unfold decodeBody at h
  cases h1 : readLE 1 r with
  | none => rw [h1] at h; cases h
  | some p =>
    obtain ⟨s, r1⟩ := p
    simp only [h1, bind, Option.bind] at h
    cases h2 : readLE 1 r1 with
    | none => rw [h2] at h; cases h
    | some p =>
      obtain ⟨ros, r2⟩ := p
      simp only [h2] at h
      cases h3 : readLE 1 r2 with
      | none => rw [h3] at h; cases h
      | some p =>
        obtain ⟨rou, r3⟩ := p
        simp only [h3] at h
        cases h4 : decCompact r3 with
        | none => rw [h4] at h; cases h
        | some p =>
          obtain ⟨nk, r4⟩ := p
          simp only [h4] at h
          cases h5 : readKeys nk r4 with
          | none => rw [h5] at h; cases h
          | some p =>
            obtain ⟨keys', r5⟩ := p
            simp only [h5] at h
            cases h6 : takeN 32 r5 with
            | none => rw [h6] at h; cases h
            | some p =>
              obtain ⟨bh', r6⟩ := p
              simp only [h6] at h
              cases h7 : decCompact r6 with
              | none => rw [h7] at h; cases h
              | some p =>
                obtain ⟨ni, r7⟩ := p
                simp only [h7] at h
                cases h8 : readIxs ni r7 with
                | none => rw [h8] at h; cases h
                | some p =>
                  obtain ⟨ixs', r8⟩ := p
                  simp only [h8, Option.pure_def] at h
                  injection h with h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
                    (Prod.mk.injEq ..).mp h
                  obtain ⟨hklen, hd5⟩ := readKeys_spec nk r4 keys r5 h5
                  obtain ⟨hilen, hd8⟩ := readIxs_spec ni r7 ixs rest h8
                  obtain ⟨_, hd6⟩ := takeN_spec h6
                  subst hklen
                  subst hilen
                  rw [readLE_spec h1, readLE_spec h2, readLE_spec h3,
                    decCompact_spec h4, hd5, hd6, decCompact_spec h7, hd8]
                  simp [List.append_assoc]

private theorem lookupsTail_spec {r : Bytes}
    (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => rw [hd] at h; cases h
  | some p =>
    obtain ⟨n, rest⟩ := p
    rw [hd] at h
    cases n with
    | zero =>
      cases rest with
      | nil =>
        have := decCompact_spec hd
        simpa [encCompact] using this
      | cons x xs => cases h
    | succ n => cases h

private theorem decodeMessage_spec {b : Bytes} {m : Msg}
    (h : decodeMessage b = .ok m) : b = encMsg m := by
  have hpure : ∀ (α : Type) (x : α), (pure x : Except Reason α) = .ok x :=
    fun _ _ => rfl
  cases b with
  | nil =>
    simp [decodeMessage, bind, Except.bind] at h
  | cons b0 r =>
    by_cases hb : b0 < 0x80
    · cases hbody : decodeBody (b0 :: r) with
      | none =>
        simp [decodeMessage, hb, need, hbody, bind, Except.bind, hpure] at h
      | some p =>
        obtain ⟨header, keys, bh, ixs, rest⟩ := p
        by_cases hrest : rest = []
        · subst hrest
          simp [decodeMessage, hb, need, hbody, bind, Except.bind, hpure] at h
          subst h
          simp only [encMsg, encBody, Bool.false_eq_true, ite_false,
            List.nil_append, List.append_nil]
          have hbd := decodeBody_spec hbody
          simpa [List.append_assoc] using hbd
        · simp [decodeMessage, hb, need, hbody, hrest, bind, Except.bind,
            hpure] at h
    · by_cases hb2 : b0 = 0x80
      · subst hb2
        cases hbody : decodeBody r with
        | none =>
          simp [decodeMessage, need, hbody, bind, Except.bind, hpure] at h
        | some p =>
          obtain ⟨header, keys, bh, ixs, rest⟩ := p
          cases htail : lookupsTail rest with
          | error e =>
            simp [decodeMessage, need, hbody, htail, bind, Except.bind,
              hpure] at h
          | ok u =>
            obtain ⟨rfl⟩ : u = () := by cases u; rfl
            have hrest : rest = [0] := lookupsTail_spec htail
            subst hrest
            simp [decodeMessage, need, hbody, htail, bind, Except.bind,
              hpure] at h
            subst h
            simp only [encMsg, encBody, ite_true]
            have hbd := decodeBody_spec hbody
            rw [hbd]
            simp [List.append_assoc]
      · simp [decodeMessage, hb, hb2, bind, Except.bind] at h

private theorem decodeTx_spec {b : Bytes} {m : Msg}
    (h : decodeTx b = .ok m) :
    ∃ sigs, sigs.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ encMsg m := by
  have hpure : ∀ (α : Type) (x : α), (pure x : Except Reason α) = .ok x :=
    fun _ _ => rfl
  cases hd : decCompact b with
  | none =>
    simp only [decodeTx, need, hd, bind, Except.bind] at h
    cases h
  | some p =>
    obtain ⟨ns, r⟩ := p
    cases ht : takeN (64 * ns) r with
    | none =>
      simp only [decodeTx, need, hd, ht, bind, Except.bind] at h
      cases h
    | some p =>
      obtain ⟨sigs, r2⟩ := p
      cases hm : decodeMessage r2 with
      | error e =>
        simp only [decodeTx, need, hd, ht, hm, bind, Except.bind] at h
        cases h
      | ok m' =>
        simp only [decodeTx, need, hd, ht, hm, bind, Except.bind] at h
        by_cases hns : ns = m'.header.numSig
        · simp only [hns, ne_eq, not_true_eq_false, ite_false, hpure,
            Except.ok.injEq] at h
          subst h
          obtain ⟨hlen, hd2⟩ := takeN_spec ht
          refine ⟨sigs, by rw [hlen, hns], ?_⟩
          rw [decCompact_spec hd, hd2, decodeMessage_spec hm, ← hns]
          simp [List.append_assoc]
        · simp only [ne_eq, hns] at h
          cases h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := decodeTx_spec h'
  exact ⟨sigs, sigs', encMsg m, hlen, hlen', hb, hb'⟩
