/-
Symplectic shears and the quarter turn, for computations of Meyer's signature.
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Canon.Lemmas.LinearAlgebra.MeyerTransvection
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Examples of symplectic matrices and a signature

## Main definitions and results

* `Matrix.symplecticShear l t`: the matrix with the blocks `1`, `t`, `0`, `1`.
* `Matrix.quarterTurn l`: the matrix `J` of order four, as an invertible matrix.
* `QuadraticForm.sigPos_sub_sigNeg_eq_of_dotProduct`: the signature of a multiple of a sum of
  squares of independent linear forms.
-/

open Module QuadraticMap Matrix

noncomputable section

namespace QuadraticForm

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- A multiple of the sum of the squares of independent linear forms has as signature the sign
of the multiple times the number of the forms. -/
theorem sigPos_sub_sigNeg_eq_of_dotProduct {ι : Type*} [Fintype ι] (Q : QuadraticForm ℝ M)
    (f : M →ₗ[ℝ] ι → ℝ) (c : ℝ) (hf : Function.Surjective f)
    (hQ : ∀ x, Q x = c * (f x ⬝ᵥ f x)) :
    ((sigPos Q : ℤ) - sigNeg Q) = (SignType.sign c : ℤ) * Fintype.card ι := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hsf : ∀ v, f (s v) = v := fun v => congrArg (fun k => k v) hs
  have hinj : Function.Injective s := fun v w h => by rw [← hsf v, h, hsf]
  have key : ∀ (Q : QuadraticForm ℝ M) (c : ℝ), (∀ x, Q x = c * (f x ⬝ᵥ f x)) →
      (sigPos Q : ℤ) = if 0 < c then (Fintype.card ι : ℤ) else 0 := by
    intro Q c hQ
    by_cases hc : 0 < c
    · rw [if_pos hc]
      have hker := f.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hf, finrank_top, Module.finrank_fintype_fun_eq_card] at hker
      have hle := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := LinearMap.ker f) fun x hx => by
        rw [hQ, LinearMap.mem_ker.1 hx]; simp
      have hge : finrank ℝ (LinearMap.range s) ≤ sigPos Q := le_sigPos_of_posDef Q fun x hx => by
        obtain ⟨v, hv⟩ := x.2
        have hv0 : v ≠ 0 := fun h => hx (Subtype.ext (by rw [← hv, h, map_zero]; rfl))
        rw [QuadraticMap.restrict_apply, hQ, ← hv, hsf]
        exact mul_pos hc ((Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)).lt_of_ne fun h =>
          hv0 (dotProduct_self_eq_zero.1 h.symm))
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at hge
      omega
    · rw [if_neg hc]
      have hle := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := ⊤) fun x _ => by
        rw [hQ]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      rw [finrank_top] at hle
      omega
  rw [key Q c hQ, sigNeg, key (-Q) (-c) fun x => by simp [hQ]]
  rcases lt_trichotomy c 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

end QuadraticForm

namespace Matrix

variable (l : Type*) [Fintype l] [DecidableEq l]

/-- The shear with the blocks `1`, `t`, `0`, `1`: it fixes the first half of the basis and adds
`t` times the `i`-th of it to the `i`-th vector of the second half. -/
def symplecticShear (t : ℝ) : GL (l ⊕ l) ℝ where
  val := fromBlocks 1 (t • 1) 0 1
  inv := fromBlocks 1 (-t • 1) 0 1
  val_inv := by simp [fromBlocks_multiply]
  inv_val := by simp [fromBlocks_multiply]

/-- The matrix `J` with the blocks `0`, `-1`, `1`, `0`, as an invertible matrix. -/
def quarterTurn : GL (l ⊕ l) ℝ where
  val := J l ℝ
  inv := -J l ℝ
  val_inv := by rw [Matrix.mul_neg, J_squared, neg_neg]
  inv_val := by rw [Matrix.neg_mul, J_squared, neg_neg]

variable {l}

/-- The shears are symplectic. -/
theorem symplecticShear_mem (t : ℝ) :
    (symplecticShear l t : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈ symplecticGroup l ℝ := by
  simp [SymplecticGroup.mem_iff, symplecticShear, J, fromBlocks_transpose, fromBlocks_multiply]

/-- The quarter turn is symplectic. -/
theorem quarterTurn_mem : (quarterTurn l : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈ symplecticGroup l ℝ :=
  SymplecticGroup.J_mem l ℝ

/-- The shear as a member of the symplectic group. -/
def symplecticShearElem (l : Type*) [Fintype l] [DecidableEq l] (t : ℝ) : symplecticGroup l ℝ :=
  ⟨symplecticShear l t, symplecticShear_mem t⟩

/-- The quarter turn as a member of the symplectic group. -/
def quarterTurnElem (l : Type*) [Fintype l] [DecidableEq l] : symplecticGroup l ℝ :=
  ⟨quarterTurn l, quarterTurn_mem⟩

/-- The inverse of a shear in the symplectic group. -/
theorem symplecticShearElem_inv (t : ℝ) :
    (symplecticShearElem l t)⁻¹ = symplecticShearElem l (-t) :=
  inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    change (symplecticShear l t : Matrix (l ⊕ l) (l ⊕ l) ℝ) * symplecticShear l (-t) = 1
    simp [symplecticShear, fromBlocks_multiply]

/-- The inverse of a shear. -/
theorem symplecticShear_inv (t : ℝ) : (symplecticShear l t)⁻¹ = symplecticShear l (-t) :=
  Units.ext rfl

/-- The values of a shear. -/
theorem symplecticShear_mulVec (t : ℝ) (x : l ⊕ l → ℝ) :
    (symplecticShear l t : Matrix (l ⊕ l) (l ⊕ l) ℝ) *ᵥ x =
      Sum.elim (fun i => x (.inl i) + t * x (.inr i)) (fun i => x (.inr i)) := by
  ext (i | i) <;> simp [symplecticShear, fromBlocks_mulVec, smul_mulVec]

/-- The values of `J`. -/
theorem J_mulVec (x : l ⊕ l → ℝ) :
    J l ℝ *ᵥ x = Sum.elim (fun i => -x (.inr i)) (fun i => x (.inl i)) := by
  ext (i | i) <;> simp [J, fromBlocks_mulVec, neg_mulVec]

/-- The bilinear form of `-J` pairs the two halves with the sign `1` in this order. -/
theorem toBilin'_neg_J_apply (x y : l ⊕ l → ℝ) :
    Matrix.toBilin' (-J l ℝ) x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := by
  rw [Matrix.toBilin'_apply', neg_mulVec, J_mulVec, dotProduct, Fintype.sum_sum_type,
    Finset.sum_sub_distrib]
  simp [sub_eq_add_neg]

end Matrix
