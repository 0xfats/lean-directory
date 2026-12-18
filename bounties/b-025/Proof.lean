import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  have key : ∀ m S r a : Nat, m * r ≤ a * S → m * (r + a) / (S + m) ≤ a := by
    intro m S r a h
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm m a, Nat.mul_comm S a]
    omega
  have bound : ∀ m S r a : Nat, m ≤ a * S / r → m * r ≤ a * S := by
    intro m S r a hm
    exact Nat.le_trans (Nat.mul_le_mul_right r hm) (Nat.div_mul_le_self _ _)
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, hr0, hr1, ite_true, Nat.min_self,
      Nat.zero_add]
    constructor
    · have h := key (Nat.sqrt (a0 * a1)) 0 0 a0 (by simp)
      simpa using h
    · have h := key (Nat.sqrt (a0 * a1)) 0 0 a1 (by simp)
      simpa using h
  · generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hb0 : m ≤ a0 * p.shares / p.r0 := hm ▸ Nat.min_le_left _ _
    have hb1 : m ≤ a1 * p.shares / p.r1 := hm ▸ Nat.min_le_right _ _
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    simp only [addLiq, removeLiq, hs, ite_false, hm]
    rw [hmin]
    constructor
    · exact key m p.shares p.r0 a0 (bound m p.shares p.r0 a0 hb0)
    · exact key m p.shares p.r1 a1 (bound m p.shares p.r1 a1 hb1)
