import Canon.Published2.GNS
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Positive functionals on a C*-algebra are admissible

For a positive functional `f` on a unital C*-algebra, `f (b* a* a b) ≤ ‖a‖² f (b* b)`.  So left
multiplications are bounded, and the construction of Gelfand, Naimark and Segal applies.
-/

namespace Published2.AdmissibleFunctional

open scoped ComplexOrder

variable {A : Type*} [CStarAlgebra A]

/-- On a unital C*-algebra a positive functional `f` has `f ((a b)* (a b)) ≤ ‖a‖² f (b* b)`. -/
theorem map_star_mul_mul_le {f : A →ₗ[ℂ] ℂ} (hf : ∀ a, 0 ≤ f (star a * a)) (a b : A) :
    f (star (a * b) * (a * b)) ≤ ((‖a‖ ^ 2 : ℝ) : ℂ) * f (star b * b) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h : star (a * b) * (a * b) ≤ ‖a‖ ^ 2 • (star b * b) := by
    have := CStarAlgebra.star_left_conjugate_le_norm_smul (a := b) (b := star a * a)
    rwa [CStarRing.norm_star_mul_self, ← sq, ← mul_assoc, mul_assoc _ _ b, ← mul_assoc,
      mul_assoc _ a b, ← star_mul] at this
  obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (sub_nonneg.2 h)
  have := hf c
  rw [← hc, map_sub, sub_nonneg] at this
  rwa [← Complex.coe_smul, map_smul, smul_eq_mul] at this

/-- A positive functional on a unital C*-algebra, as an admissible functional. -/
def ofCStarAlgebra (f : A →ₗ[ℂ] ℂ) (hf : ∀ a, 0 ≤ f (star a * a)) : AdmissibleFunctional A where
  toLinearMap := f
  nonneg := hf
  bounded a := ⟨‖a‖ ^ 2, map_star_mul_mul_le hf a⟩

end Published2.AdmissibleFunctional
