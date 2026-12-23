/-
The dimension of the homology of an endomorphism over the field with two elements.
-/
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The dimension of the homology of an endomorphism

On a finite basis `G` the homology of an endomorphism has at most as many dimensions as `G` has
elements, and exactly as many when the endomorphism is zero.

## Main result

* `HeegaardFloer.finrank_differentialHomology_eq_natCard_iff`
-/

open HeegaardFloer

namespace HeegaardFloer

variable {G : Type*} [Finite G] {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- A non-zero endomorphism has homology smaller than the complex. -/
theorem finrank_differentialHomology_lt (h : δ ≠ 0) :
    Module.finrank (ZMod 2) (differentialHomology δ) < Nat.card G := by
  have := Fintype.ofFinite G
  unfold differentialHomology
  have hne : LinearMap.ker δ ≠ ⊤ := fun htop => h (LinearMap.ker_eq_top.1 htop)
  refine lt_of_le_of_lt (Submodule.finrank_quotient_le _) ((Submodule.finrank_lt hne).trans_eq ?_)
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- The homology has one dimension for each element of the basis exactly when the endomorphism is
zero. -/
theorem finrank_differentialHomology_eq_natCard_iff :
    Module.finrank (ZMod 2) (differentialHomology δ) = Nat.card G ↔ δ = 0 := by
  refine ⟨fun h => by_contra fun h0 => (finrank_differentialHomology_lt h0).ne h, ?_⟩
  rintro rfl
  have := Fintype.ofFinite G
  unfold differentialHomology
  have hb : (LinearMap.range (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))).comap
      (LinearMap.ker (0 : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2))).subtype = ⊥ := by
    simp [LinearMap.range_zero, Submodule.comap_bot]
  refine ((Submodule.quotEquivOfEqBot _ hb).trans
    ((LinearEquiv.ofEq _ _ LinearMap.ker_zero).trans Submodule.topEquiv)).finrank_eq.trans ?_
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- An endomorphism given by a matrix is zero exactly when the matrix is. -/
theorem linearCombination_finsum_single_eq_zero_iff {n : G → G → ZMod 2} :
    (Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y, Finsupp.single y (n x y)) = 0 ↔
      ∀ x y, n x y = 0 := by
  classical
  have := Fintype.ofFinite G
  have e : ∀ x y, (∑ᶠ z, Finsupp.single z (n x z)) y = n x y := fun x y => by
    rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  constructor
  · intro h x y
    have hx := LinearMap.congr_fun h (Finsupp.single x 1)
    rw [Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply] at hx
    rw [← e, hx, Finsupp.zero_apply]
  · intro h
    refine Finsupp.lhom_ext fun x c => ?_
    simp [h]

end HeegaardFloer
