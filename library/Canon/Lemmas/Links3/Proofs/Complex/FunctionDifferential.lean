import Canon.Lemmas.Links3.Proofs.Manifold.StandardKahlerForm
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Levi

/-!
# The form `d^c φ` of a function on `ℂ^d`

The proof that the Fubini-Study form is a Kähler form has the form `d^c φ` of a function by its
coefficients at the real coordinates.  It is the official operator `d^c` on functions.

## Main result

* `Published3.Links.FunctionDifferential.alternating_dcForm`: the two forms agree.
-/

open HodgeRiemann HodgeRiemann.Form
open scoped Manifold

namespace Published3.Links.FunctionDifferential

open CoordinateForms StandardKahlerForm

variable {d : ℕ}

/-- The alternating form of a covector. -/
theorem alternating_covForm (x : Coord d → ℝ) (v : Fin d → ℂ) :
    alternating 1 (covForm x) ![v] = covector d x v := by
  have h : (exteriorAlgEquiv d).symm (covForm x) = ExteriorAlgebra.ι ℝ x * 1 := by
    rw [mul_one]
    exact (exteriorEquiv d).symm_apply_apply _
  refine (congrArg (fun w => ExteriorAlgebra.toForms (covector d) w 1 ![v]) h).trans ?_
  rw [ExteriorAlgebra.toForms_ι_mul_apply]
  simp [ExteriorAlgebra.toForms_one_zero]

/-- A covector is the sum of its coefficients times the real coordinates. -/
theorem covector_apply (x : Coord d → ℝ) (v : Fin d → ℂ) :
    covector d x v = ∑ a, x a * coordFun a v := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← covector_single]

/-- **The form `d^c φ` is the official one**: the alternating form with the coefficients of the form
of the proof is the value of the operator `d^c` on the function `φ`. -/
theorem alternating_dcForm (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) :
    alternating 1 (dcForm φ z) = Published3.dc (fun y : Fin d → ℂ =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) y) (Fin 0) (φ y))
        z := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0] := funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [hv]
  refine Eq.trans ?_ (dc_eq φ z (v 0))
  rw [dcForm, dcMap_apply, alternating_covForm, covector_apply]
  have h : HodgeRiemann.dc φ z (v 0) =
      HodgeRiemann.dc φ z (∑ a, coordFun a (v 0) • coordVec a) := by
    rw [sum_coordFun]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [HodgeRiemann.dc, mul_comm]

end Published3.Links.FunctionDifferential
