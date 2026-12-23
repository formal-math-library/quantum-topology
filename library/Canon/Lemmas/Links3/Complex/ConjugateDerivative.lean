/-
Values of the operator `d^c` on the functions of a complex manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Dolbeault.Naturality
import Canon.Published3.Complex.ConjugateDifferential

/-!
# The operator `d^c` on functions

## Main results

* `Published3.ComplexForm.dc_apply`: `d^c φ (v) = -dφ (i v)`.
* `Published3.ComplexForm.extDeriv_dc_apply`: the two-form `dd^c φ` on a vector space.
-/

open Manifold Filter
open scoped Manifold ContDiff Topology
open Complex (I)

noncomputable section

namespace Published3.ComplexForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A function as a form of degree zero. -/
abbrev ofFunction (φ : X → V) : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 0]→L[ℝ] V := fun x =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0) (φ x)

/-- Multiplication by `i` as a real linear map. -/
def mulI (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℝ] E :=
  (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

variable [IsManifold 𝓘(ℂ, E) ω X]

/-- **The operator `d^c` on functions**: `d^c φ (v) = -dφ (i v)`. -/
theorem dc_apply {φ : X → V} {x : X} (h : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ x) (v : E) :
    dc (ofFunction φ) x ![v] = -mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ x (I • v : E) := by
  have h₁ := extDeriv_constOfIsEmpty_apply φ x h (-(I • v) : E)
  refine Eq.trans (congrArg (extDeriv 𝓘(ℝ, E) (ofFunction φ) x) ?_) (h₁.trans (map_neg _ _))
  funext i
  have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  rw [Subsingleton.elim i 0]
  exact neg_smul I v

/-- The one-form on a vector space given by a linear map, with its argument multiplied by `-i`. -/
def oneForm (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] : (E →L[ℝ] V) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] V) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (-(ContinuousLinearMap.compL ℝ E E V).flip (mulI E))

theorem oneForm_apply (f : E →L[ℝ] V) (v : E) : oneForm E V f ![v] = -f (I • v) := rfl

/-- The one-form `d^c φ` of a function on a vector space. -/
theorem dc_eq {φ : E → V} {z : E} (h : DifferentiableAt ℝ φ z) :
    dc (ofFunction φ) z = oneForm E V (fderiv ℝ φ z) := by
  refine ContinuousAlternatingMap.ext_fin_one fun v => ?_
  refine (dc_apply h.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  rfl

/-- The derivative of the one-form `d^c φ` of a function on a vector space. -/
theorem hasFDerivAt_dc {φ : E → V} {z : E} (h : ContDiffAt ℝ 2 φ z) :
    HasFDerivAt (dc (ofFunction φ) : E → E [⋀^Fin 1]→L[ℝ] V)
      (oneForm E V ∘L fderiv ℝ (fderiv ℝ φ) z) z := by
  have h₁ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ y :=
    (h.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (h.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h₃ : dc (ofFunction φ) =ᶠ[𝓝 z] fun y => oneForm E V (fderiv ℝ φ y) :=
    h₁.mono fun y hy => dc_eq hy
  exact ((oneForm E V).hasFDerivAt.comp z h₂.hasFDerivAt).congr_of_eventuallyEq h₃

/-- **The two-form `dd^c φ`** of a function on a vector space. -/
theorem extDeriv_dc_apply {φ : E → V} {z : E} (h : ContDiffAt ℝ 2 φ z) (u v : E) :
    extDeriv 𝓘(ℝ, E) (dc (ofFunction φ)) z ![u, v] =
      fderiv ℝ (fderiv ℝ φ) z v (I • u) - fderiv ℝ (fderiv ℝ φ) z u (I • v) := by
  have h₄ := hasFDerivAt_dc h
  have h₅ : ∀ v : E, fderiv ℝ (fun y => (dc (ofFunction φ) y : E [⋀^Fin 1]→L[ℝ] V) ![v]) z =
      (ContinuousAlternatingMap.apply ℝ E V ![v]) ∘L (oneForm E V ∘L fderiv ℝ (fderiv ℝ φ) z) :=
    fun v => ((ContinuousAlternatingMap.apply ℝ E V ![v]).hasFDerivAt.comp z h₄).fderiv
  refine (extDeriv_oneForm_apply (η := dc (ofFunction φ)) h₄.differentiableAt u v).trans
    ((congrArg₂ (· - ·) (DFunLike.congr_fun (h₅ v) u) (DFunLike.congr_fun (h₅ u) v)).trans ?_)
  change -(fderiv ℝ (fderiv ℝ φ) z u (I • v)) - -(fderiv ℝ (fderiv ℝ φ) z v (I • u)) = _
  abel

/-! ### Charts -/

variable {k : ℕ}

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- Multiplication of the arguments by a number on one vector space. -/
theorem scaleArguments_self (c : ℂ) (η : E → E [⋀^Fin k]→L[ℝ] V) (z : E) :
    scaleArguments c (X := E) η z = ContinuousAlternatingMap.compContinuousLinearMapCLM
      (c • ContinuousLinearMap.id ℝ E) (η z) := rfl

/-- Multiplication of the arguments by a number can be done in every chart. -/
theorem formInChart_scaleArguments (c : ℂ)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V) (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    formInChartB 𝓘(ℝ, E) x₀ (scaleArguments c η) z =
      scaleArguments c (X := E) (formInChartB 𝓘(ℝ, E) x₀ η) z := by
  have h := tangentCoordChange_real (x := x₀) (y := (extChartAt 𝓘(ℝ, E) x₀).symm z)
    ((extChartAt 𝓘(ℝ, E) x₀).map_target hz) (mem_extChartAt_source _)
  refine ContinuousAlternatingMap.ext fun v => congrArg (η ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ?_
  funext i
  change c • (tangentCoordChange 𝓘(ℝ, E) x₀ _ _ (v i) : E) =
    tangentCoordChange 𝓘(ℝ, E) x₀ _ _ (c • v i : E)
  rw [h]
  exact (map_smul (tangentCoordChange 𝓘(ℂ, E) x₀ _ _) c (v i)).symm

/-- Multiplying the arguments of a smooth form by a number gives a smooth form. -/
theorem isSmoothForm_scaleArguments (c : ℂ)
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V} (h : IsSmoothForm 𝓘(ℝ, E) η) :
    IsSmoothForm 𝓘(ℝ, E) (scaleArguments c η) := fun x₀ =>
  ((ContinuousAlternatingMap.compContinuousLinearMapCLM (F := V) (ι := Fin k)
    (c • ContinuousLinearMap.id ℝ E)).contDiff.comp_contDiffOn (h x₀)).congr
      fun _ hz => formInChart_scaleArguments c η x₀ hz

/-- **The square of the operator `d^c` is zero.** -/
theorem dc_dc {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V}
    (h : IsSmoothForm 𝓘(ℝ, E) η) : dc (dc η) = 0 := by
  have h₁ : ∀ ζ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (k + 1)]→L[ℝ] V,
      scaleArguments I (scaleArguments (-I) ζ) = ζ := fun ζ => by
    funext x
    refine ContinuousAlternatingMap.ext fun v => congrArg (ζ x) (funext fun i => ?_)
    change (-I) • I • (show E from v i) = v i
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [dc, dc, h₁, extDeriv_extDeriv (isSmoothForm_scaleArguments I h)]
  rfl

/-- Changing the signs of all arguments of a form. -/
theorem map_neg_args (ζ : E [⋀^Fin k]→L[ℝ] V) (v : Fin k → E) :
    ζ (fun i => -v i) = (-1 : ℝ) ^ k • ζ v := by
  simpa using ζ.toContinuousMultilinearMap.map_smul_univ (fun _ => (-1 : ℝ)) v

/-- **The operator `∂̄`** is half of `d - i d^c`. -/
theorem dolbeault_apply (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℂ) (x : X)
    (v : Fin (k + 1) → E) :
    dolbeault η x v = (extDeriv 𝓘(ℝ, E) η x v - I * dc η x v) / 2 := by
  have h₁ : rotateForm (-I) η = (-1 : ℝ) ^ k • scaleArguments I η := by
    funext x
    refine ContinuousAlternatingMap.ext fun w => ?_
    refine Eq.trans (congrArg (η x) (funext fun i => ?_))
      (map_neg_args (E := E) (V := ℂ) (η x) fun i => I • (show E from w i))
    exact neg_smul I (show E from w i)
  let ζ : E [⋀^Fin (k + 1)]→L[ℝ] ℂ := extDeriv 𝓘(ℝ, E) (scaleArguments I η) x
  have h₂ : dc η x v = (-1 : ℝ) ^ (k + 1) • ζ fun i => I • v i :=
    (congrArg ζ (funext fun i => neg_smul I (v i))).trans (map_neg_args ζ fun i => I • v i)
  have h₃ : extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x (fun i => I • v i) =
      (-1 : ℝ) ^ k • ζ fun i => I • v i := by
    rw [h₁, Manifold.extDeriv_smul]
    rfl
  change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η x v +
    I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) η) x (fun i => I • v i)) = _
  rw [h₂, h₃, pow_succ, mul_neg_one, neg_smul]
  ring

/-- The operator `d^c` can be computed in every chart. -/
theorem formInChart_dc {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] V} (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (hd : DifferentiableWithinAt ℝ (formInChartB 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z)
      (scaleArguments I η)) (Set.range 𝓘(ℝ, E))
      (extChartAt 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm z) ((extChartAt 𝓘(ℝ, E) x₀).symm z))) :
    formInChartB 𝓘(ℝ, E) x₀ (dc η) z = dc (X := E) (formInChartB 𝓘(ℝ, E) x₀ η) z := by
  have h₁ : formInChartB 𝓘(ℝ, E) x₀ (scaleArguments I η) =ᶠ[𝓝 z]
      scaleArguments I (X := E) (formInChartB 𝓘(ℝ, E) x₀ η) :=
    eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz) fun y hy =>
      formInChart_scaleArguments I η x₀ hy
  have h₂ : formInChartB 𝓘(ℝ, E) x₀ (extDeriv 𝓘(ℝ, E) (scaleArguments I η)) z =
      extDeriv 𝓘(ℝ, E) (M := E) (scaleArguments I (X := E) (formInChartB 𝓘(ℝ, E) x₀ η)) z := by
    refine (formInChart_extDeriv_of_differentiableWithinAt x₀ hz hd).trans ?_
    refine Eq.trans ?_ (congrFun (extDeriv_self _) z).symm
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
    exact h₁.extDeriv_eq
  exact (formInChart_scaleArguments (-I) _ x₀ hz).trans (congrArg
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := V) (ι := Fin (k + 1))
      ((-I) • ContinuousLinearMap.id ℝ E)) h₂)

/-- The one-form `d^c φ` read in the chart at a point. -/
theorem formInChart_dc_eventuallyEq {φ : X → V} {x : X}
    (h : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ y) :
    formInChartB 𝓘(ℝ, E) x (dc (ofFunction φ)) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) x x)]
      dc (X := E) (ofFunction (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm)) := by
  have hc : Tendsto (extChartAt 𝓘(ℝ, E) x).symm (𝓝 (extChartAt 𝓘(ℝ, E) x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) x).tendsto
  filter_upwards [hc.eventually h, (isOpen_extChartAt_target x).mem_nhds
    (mem_extChartAt_target (I := 𝓘(ℝ, E)) x)] with z hz hz'
  refine formInChart_dc x hz' ?_
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E V
    (Fin 0)).toContinuousLinearEquiv.differentiableAt.comp_differentiableWithinAt _
      ((mdifferentiableAt_iff _ _).1 hz).2

/-- **The two-form `dd^c φ` can be computed in the chart at the point.** -/
theorem extDeriv_dc_eq_chart {φ : X → V} {x : X}
    (h : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ y) :
    extDeriv 𝓘(ℝ, E) (dc (ofFunction φ)) x = extDeriv 𝓘(ℝ, E) (M := E)
      (dc (ofFunction (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm))) (extChartAt 𝓘(ℝ, E) x x) := by
  change extDerivWithin (formInChartB 𝓘(ℝ, E) x (dc (ofFunction φ))) _ _ = _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  exact (formInChart_dc_eventuallyEq h).extDeriv_eq.trans (congrFun (extDeriv_self _) _).symm

end Published3.ComplexForm

end
