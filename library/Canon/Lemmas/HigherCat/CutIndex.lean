import Canon.HigherCat.SegalFunctor

/-!
# The pointed map induced by a monotone map: the step covering a given step

A characterisation of the values of `HigherCat.cutIndex` other than the base point.
-/

namespace HigherCat

/-- The map induced by a monotone map `f` sends `j` to `d + 1` exactly when `j` lies in the
step from `f d` to `f (d + 1)`: `f d < j ≤ f (d + 1)`. -/
theorem cutIndex_eq_succ_iff {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (j : Fin (m + 1))
    (d : Fin n) : cutIndex f j = d.succ ↔ f d.castSucc < j ∧ j ≤ f d.succ := by
  have hc : (Finset.univ.filter fun i => f i < j).card ≤ n + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) fun i => f i < j
  have h1 := lt_iff_val_lt_card f j d.castSucc
  have h2 := lt_iff_val_lt_card f j d.succ
  have hd := d.isLt
  rw [Fin.val_castSucc] at h1
  rw [Fin.val_succ] at h2
  rw [← not_lt, h1, h2, Fin.ext_iff, Fin.val_succ]
  change (Finset.univ.filter fun i => f i < j).card % (n + 1) = (d : ℕ) + 1 ↔ _
  constructor
  · intro h
    rcases Nat.lt_or_ge (Finset.univ.filter fun i => f i < j).card (n + 1) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
    · rw [le_antisymm hc h', Nat.mod_self] at h
      omega
  · rintro ⟨h3, h4⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The map induced by a monotone map `f` sends `j` to the base point exactly when `j` lies
in no step of `f`: `j ≤ f 0` or `f n < j`. -/
theorem cutIndex_eq_zero_iff {n m : ℕ} (f : Fin (n + 1) →o Fin (m + 1)) (j : Fin (m + 1)) :
    cutIndex f j = 0 ↔ j ≤ f 0 ∨ f (Fin.last n) < j := by
  have hc : (Finset.univ.filter fun i => f i < j).card ≤ n + 1 := by
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) fun i => f i < j
  have h1 := lt_iff_val_lt_card f j 0
  have h2 := lt_iff_val_lt_card f j (Fin.last n)
  rw [Fin.val_zero] at h1
  rw [Fin.val_last] at h2
  rw [← not_lt, h1, h2, Fin.ext_iff, Fin.val_zero]
  change (Finset.univ.filter fun i => f i < j).card % (n + 1) = 0 ↔ _
  constructor
  · intro h
    rcases Nat.lt_or_ge (Finset.univ.filter fun i => f i < j).card (n + 1) with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
    · omega
  · rintro (h | h)
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [le_antisymm hc (by omega), Nat.mod_self]

end HigherCat
