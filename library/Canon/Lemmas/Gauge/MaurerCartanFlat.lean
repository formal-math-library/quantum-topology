/-
The Maurer–Cartan equation.
-/
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Canon.Lemmas.Gauge.FlatDeformation.Connection
import Canon.Lemmas.Gauge.TrivializationForm

/-!
# The Maurer–Cartan equation

The logarithmic derivative of a smooth map to a Lie group is a flat one-form.  On the group itself
every tangent vector is vertical for the bundle over a point, and curvature is horizontal.

## Main results

* `LieGroup.curvatureForm_comp_mfderiv_of_eventually`: curvature is natural in maps that are smooth
  near the point.
* `LieGroup.curvatureForm_logDeriv`: logarithmic derivatives are flat.
-/

open Set Filter MulOpposite
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type*} [TopologicalSpace HZ]
  {K : ModelWithCorners ℝ EZ HZ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IsManifold K ∞ Z]

/-- Curvature is natural in maps that are smooth near the point. -/
theorem curvatureForm_comp_mfderiv_of_eventually {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X] {f : Z → X} {z : Z}
    (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt K J ∞ f y)
    {Θ : ∀ x : X, TangentSpace J x →L[ℝ] GroupLieAlgebra I G}
    (hΘ : DifferentiableWithinAt ℝ (formInChart I J Θ (f z)) (range J) (extChartAt J (f z) (f z)))
    (v w : TangentSpace K z) :
    curvatureForm I K (fun z => Θ (f z) ∘L mfderiv K J f z) z v w =
      curvatureForm I J Θ (f z) (mfderiv K J f z v) (mfderiv K J f z w) := by
  have h1 := formInChartB_oneForm_eventuallyEq (fun z => Θ (f z) ∘L mfderiv K J f z) z
  have h2 := formInChartB_oneForm_eventuallyEq Θ (f z)
  have e : extDerivWithin (formInChart I K (fun z => Θ (f z) ∘L mfderiv K J f z) z) (range K)
      (extChartAt K z z) = (extDerivWithin (formInChart I J Θ (f z)) (range J)
        (extChartAt J (f z) (f z))).compContinuousLinearMap
          (show EZ →L[ℝ] E' from mfderiv K J f z) := by
    rw [← h1.extDerivWithin_eq_of_mem (mem_range_self _),
      ← h2.extDerivWithin_eq_of_mem (mem_range_self _), oneForm_comp_mfderiv]
    exact Manifold.extDeriv_pullback_apply hf
      (hΘ.congr_of_eventuallyEq h2 (h2.self_of_nhdsWithin (mem_range_self _)))
  show @id (GroupLieAlgebra I G) (extDerivWithin (formInChart I K _ z) (range K)
    (extChartAt K z z) ![v, w]) + ⁅_, _⁆ = _
  rw [e]
  refine congrArg₂ (· + ·) (congrArg (@id (GroupLieAlgebra I G)) ?_) rfl
  refine congrArg (extDerivWithin (formInChart I J Θ (f z)) (range J)
    (extChartAt J (f z) (f z))) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The trivialisation of the group over a point. -/
private def overPointTrivialization (G : Type u) [TopologicalSpace G] :
    Bundle.Trivialization G fun _ : G => (0 : EuclideanSpace ℝ (Fin 0)) where
  toFun g := (0, g)
  invFun := Prod.snd
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := rfl
  right_inv' _ _ := Prod.ext (Subsingleton.elim _ _) rfl
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_const.prodMk continuous_id).continuousOn
  continuousOn_invFun := continuous_snd.continuousOn
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

/-- The group as a principal bundle over a point. -/
private def overPoint (G : Type u) [TopologicalSpace G] [Group G] [ContinuousMul G] :
    PrincipalBundle.{u} G (EuclideanSpace ℝ (Fin 0)) where
  E := G
  proj _ := 0
  proj_smul _ _ := rfl
  exists_trivialization b := ⟨overPointTrivialization G, mem_univ b, fun _ _ _ => rfl⟩

variable [FiniteDimensional ℝ E]

/-- The **Maurer–Cartan equation**: the logarithmic derivative of a map to a Lie group that is
smooth near a point is flat there. -/
theorem curvatureForm_logDeriv {f : Z → G} {z : Z} (hf : ∀ᶠ y in 𝓝 z, ContMDiffAt K I ∞ f y)
    (v w : TangentSpace K z) :
    curvatureForm I K (fun y => (show TangentSpace K y →L[ℝ] GroupLieAlgebra I G from
      mfderiv K I (fun y' => (f y)⁻¹ * f y') y)) z v w = 0 := by
  have : ContinuousMul G := continuousMul_of_contMDiffMul I ∞
  let _ : ChartedSpace H (overPoint G).E := inferInstanceAs (ChartedSpace H G)
  have : IsManifold I ∞ (overPoint G).E := inferInstanceAs (IsManifold I ∞ G)
  have hQ : (overPoint G).IsSmooth (𝓡 0) I I := {
    contMDiff_proj := contMDiff_const
    exists_trivialization := fun b => ⟨overPointTrivialization G, mem_univ b, fun _ _ _ => rfl,
      (contMDiff_const.prodMk (contMDiff_id (I := I) (M := G))).contMDiffOn,
      (contMDiff_snd (N := G)).contMDiffOn⟩
    contMDiff_smul := contMDiff_mul (G := G) I ∞ }
  have hθ := PrincipalBundle.isConnection_trivializationForm hQ
    (τ := (id : (overPoint G).E → G)) (contMDiff_id (M := G)) fun _ _ => rfl
  set θ := PrincipalBundle.trivializationForm I I (Q := overPoint G) (id : (overPoint G).E → G)
  have hvert : ∀ (g : (overPoint G).E) (v w : TangentSpace I g), curvatureForm I I θ g v w = 0 := by
    intro g v w
    obtain ⟨ξ, rfl⟩ : ∃ ξ : GroupLieAlgebra I G,
        mfderiv I I (fun a : G => (op a • g : (overPoint G).E)) 1 ξ = v := by
      let L : E →L[ℝ] E := mfderiv I I (fun a : G => (op a • g : (overPoint G).E)) 1
      have hL : Function.Injective L := fun ξ η h => (hθ.vertical g ξ).symm.trans
        ((congrArg (fun c : E => θ g c) h).trans (hθ.vertical g η))
      exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hL v
    exact hθ.curvatureForm_vertical g ξ w
  let F : Z → (overPoint G).E := f
  have hF : ∀ᶠ y in 𝓝 z, ContMDiffAt K I ∞ F y := hf
  have e : ∀ᶠ y in 𝓝 z, (show TangentSpace K y →L[ℝ] GroupLieAlgebra I G from
      mfderiv K I (fun y' => (f y)⁻¹ * f y') y) = θ (F y) ∘L mfderiv K I F y := by
    filter_upwards [hf] with y hy
    refine ContinuousLinearMap.ext fun u => ?_
    exact mfderiv_comp_apply (g := fun h : G => (f y)⁻¹ * h) (f := f) y
      ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
      (hy.mdifferentiableAt (by simp)) u
  rw [curvatureForm_congr_of_eventuallyEq e]
  exact (curvatureForm_comp_mfderiv_of_eventually hF
    (differentiableWithinAt_formInChart hθ.contMDiff (F z)) v w).trans (hvert _ _ _)

end LieGroup
