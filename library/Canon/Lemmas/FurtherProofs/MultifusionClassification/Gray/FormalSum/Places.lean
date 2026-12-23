/-
Places in products of three and four finite families.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Index

/-!
# Places in products of four factors

* `FurtherProofs.GrayCategories.FormalSum.pair`: the place with given numbers in a product of two
  families.
* `FurtherProofs.GrayCategories.FormalSum.swap`: the exchange of the two factors in the middle of
  a product of four families.
-/

namespace FurtherProofs.GrayCategories.FormalSum

variable {m n m' n' : ℕ}

/-- The place with given numbers. -/
abbrev pair (s : Fin m) (t : Fin n) : Fin (m * n) := finProdFinEquiv (s, t)

/-- The first number of a place. -/
theorem pair_divNat (s : Fin m) (t : Fin n) : (pair s t).divNat = s :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (s, t))

/-- The second number of a place. -/
theorem pair_modNat (s : Fin m) (t : Fin n) : (pair s t).modNat = t :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (s, t))

/-- A place in terms of its numbers. -/
theorem val_eq (c : Fin (m * n)) : (c : ℕ) = n * c.divNat + c.modNat :=
  (Nat.div_add_mod _ _).symm

/-- The exchange of the two factors in the middle. -/
def swap : Fin (m * n * (m' * n')) ≃ Fin (m * m' * (n * n')) where
  toFun c := pair (pair c.divNat.divNat c.modNat.divNat) (pair c.divNat.modNat c.modNat.modNat)
  invFun c := pair (pair c.divNat.divNat c.modNat.divNat) (pair c.divNat.modNat c.modNat.modNat)
  left_inv c := by
    refine index_ext (index_ext ?_ ?_) (index_ext ?_ ?_) <;> simp only [pair_divNat, pair_modNat]
  right_inv c := by
    refine index_ext (index_ext ?_ ?_) (index_ext ?_ ?_) <;> simp only [pair_divNat, pair_modNat]

/-- The first number of the exchanged place. -/
theorem swap_divNat (c : Fin (m * n * (m' * n'))) :
    (swap c).divNat = pair c.divNat.divNat c.modNat.divNat :=
  pair_divNat _ _

/-- The second number of the exchanged place. -/
theorem swap_modNat (c : Fin (m * n * (m' * n'))) :
    (swap c).modNat = pair c.divNat.modNat c.modNat.modNat :=
  pair_modNat _ _

/-- The numbers of a place in a product of three factors with one place in between. -/
theorem index_one_right {l : ℕ} {c : Fin (m * n * (1 * l))} {c' : Fin (m * (n * l))}
    (h : (c : ℕ) = c') : c.divNat.divNat = c'.divNat ∧ c.divNat.modNat = c'.modNat.divNat ∧
      c.modNat.modNat = c'.modNat.modNat := by
  have h₁ : c.divNat = (Fin.cast (by rw [Nat.one_mul]) c : Fin (m * n * l)).divNat :=
    Fin.ext (by simp)
  have h₂ : c.modNat.modNat = (Fin.cast (by rw [Nat.one_mul]) c : Fin (m * n * l)).modNat :=
    Fin.ext (by simp)
  rw [h₁, h₂]
  exact index_assoc h

/-- The numbers of a place in a product of three factors with one place in between. -/
theorem index_one_left {l : ℕ} {c : Fin (m * 1 * (n * l))} {c' : Fin (m * n * l)}
    (h : (c : ℕ) = c') : c.divNat.divNat = c'.divNat.divNat ∧ c.modNat.divNat = c'.divNat.modNat ∧
      c.modNat.modNat = c'.modNat := by
  have h₁ : c.divNat.divNat = (Fin.cast (by rw [Nat.mul_one]) c : Fin (m * (n * l))).divNat :=
    Fin.ext (by simp)
  have h₂ : c.modNat = (Fin.cast (by rw [Nat.mul_one]) c : Fin (m * (n * l))).modNat :=
    Fin.ext (by simp)
  obtain ⟨h₃, h₄, h₅⟩ := index_assoc (c := c')
    (c' := (Fin.cast (by rw [Nat.mul_one]) c : Fin (m * (n * l)))) h.symm
  rw [h₁, h₂, h₃, h₄, h₅]
  exact ⟨rfl, rfl, rfl⟩

end FurtherProofs.GrayCategories.FormalSum
