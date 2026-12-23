import Canon.Lemmas.Links3.Proofs.Manifold.CoordinateForms
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Levi
import Canon.Published3.Complex.LeviForm

/-!
# The two-form `dd^c φ` on `ℂ^d`

The proof of the Hodge-Riemann relations has its own version of the two-form `dd^c φ` of a real
function on `ℂ^d`, with coefficients at the pairs of real coordinates.  It is the official one.

## Main result

* `Published3.Links.PotentialForm.alternating_ddForm`: the two-forms agree, for every function.
-/

open HodgeRiemann HodgeRiemann.Form
open scoped Manifold

namespace Published3.Links.PotentialForm

open CoordinateForms

variable {d : ℕ}

/-- The alternating form of a covector with the coefficients of a linear functional. -/
private theorem alternating_covForm (l : (Fin d → ℂ) →ₗ[ℝ] ℝ) (v : Fin 1 → Fin d → ℂ) :
    alternating 1 (covForm fun a => l (coordVec a)) v = l (v 0) := by
  have h1 : ∀ w : Fin 0 → Fin d → ℂ, alternating 0 (1 : Form d) w = 1 := fun w => by
    refine (congrArg (fun x => ExteriorAlgebra.toForms (covector d) x 0 w)
      (map_one (exteriorAlgEquiv d).symm)).trans ?_
    rw [ExteriorAlgebra.toForms_one_zero]
    rfl
  conv_rhs => rw [← sum_coordFun (v 0), map_sum]
  rw [covForm_eq_sum, map_sum, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := alternating_coordForm_mul 0 a 1 v
  rw [mul_one, Fin.sum_univ_one, h1] at h
  rw [map_smul, map_smul, ContinuousAlternatingMap.smul_apply, h]
  simp [mul_comm]

/-- The values of the official one-form `d^c φ`, for every function `φ`. -/
private theorem dc_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : E → ℝ) (x : E)
    (v : Fin 1 → E) : dc (fun y : E =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (φ y)) x v =
        -fderiv ℝ φ x (Complex.I • v 0) := by
  have h : Manifold.extDeriv 𝓘(ℝ, E) (fun y : E => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (φ y)) x =
        ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (fderiv ℝ φ x) :=
    (congrFun (Manifold.extDeriv_self (E := E) (V := ℝ) (k := 0) fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (φ y)) x).trans
        (extDeriv_constOfIsEmpty φ x)
  refine (congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℝ => η fun i => (-Complex.I) • v i) h).trans ?_
  simp

/-- The values of the one-form `d^c φ` of the proof. -/
private theorem alternating_dcForm (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) (v : Fin 1 → Fin d → ℂ) :
    alternating 1 (dcForm φ z) v = -fderiv ℝ φ z (Complex.I • v 0) := by
  have h := alternating_covForm (-(fderiv ℝ φ z).toLinearMap ∘ₗ
    (Complex.I • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).restrictScalars ℝ) v
  rw [dcForm, dcMap_apply]
  exact h

/-- The one-forms `d^c φ` agree. -/
private theorem dcForm_eq (φ : (Fin d → ℂ) → ℝ) :
    (fun z => alternating 1 (dcForm φ z)) = dc (X := Fin d → ℂ) fun z =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) z) (Fin 0) (φ z) :=
  funext fun z => ContinuousAlternatingMap.ext fun v =>
    (alternating_dcForm φ z v).trans (dc_apply φ z v).symm

/-- **The two-form `dd^c φ`.**  The alternating form with the coefficients of that of the proof is
the official one. -/
theorem alternating_ddForm (φ : (Fin d → ℂ) → ℝ) (z : Fin d → ℂ) :
    alternating 2 (ddForm φ z) = ddc (Fin d → ℂ) φ z := by
  refine Eq.trans ?_ (congrArg (fun η => Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) η z)
    (dcForm_eq φ))
  by_cases hf : DifferentiableAt ℝ (dcForm φ) z
  · exact alternating_extD (fun _ : Unit => dcForm φ) () z hf 1
  · have hg : ¬ DifferentiableAt ℝ (fun y => alternating 1 (dcForm φ y)) z := fun hg => hf <| by
      have h : dcForm φ = fun y => covForm fun a =>
          alternating 1 (dcForm φ y) fun _ => coordVec a :=
        funext fun y => congrArg covForm (funext fun a =>
          (alternating_dcForm φ y fun _ => coordVec a).symm)
      rw [h]
      refine covForm.toContinuousLinearMap.differentiableAt.comp z
        (differentiableAt_pi.2 fun a => ?_)
      exact ((ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ fun _ =>
        coordVec a).differentiableAt (x := alternating 1 (dcForm φ z))).comp z hg
    rw [Manifold.extDeriv_self, _root_.extDeriv, fderiv_zero_of_not_differentiableAt hg, ddForm,
      extD, fderiv_zero_of_not_differentiableAt hf]
    simp only [_root_.zero_apply, mul_zero, Finset.sum_const_zero, map_zero]
    exact (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin d → ℂ) ℝ)).symm

end Published3.Links.PotentialForm
