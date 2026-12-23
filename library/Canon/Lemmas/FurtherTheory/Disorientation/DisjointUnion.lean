/-
Orientation of the disjoint union of a family of manifolds.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# Orientation of the disjoint union of a family

Orientations of the members of a family of manifolds are an orientation of their disjoint union
(`FieldTheoryResults.RTDefect.sigmaChartedSpace`).

## Main definition

* `FurtherTheory.Disorientation.sigmaOrientation`.

## Main result

* `FurtherTheory.Disorientation.preserves_sigmaMk`: the inclusions preserve orientation.
-/

open Set Topology Module Manifold Filter FieldTheoryResults.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Disorientation

variable {ι : Type*} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)]

attribute [local instance] sigmaChartedSpace

theorem extChartAt_sigmaMk (i : ι) (x y : M i) :
    extChartAt I (Sigma.mk i x) (Sigma.mk i y) = extChartAt I x y := by
  have : Nonempty H := ⟨chartAt H x x⟩
  exact congrArg I ((chartAt H x).lift_openEmbedding_apply IsOpenEmbedding.sigmaMk)

theorem extChartAt_sigmaMk_symm (i : ι) (x : M i) (v : E) :
    (extChartAt I (Sigma.mk i x)).symm v = Sigma.mk i ((extChartAt I x).symm v) := rfl

theorem mfderiv_sigmaMk [∀ i, IsManifold I 1 (M i)] (i : ι) (x : M i) :
    mfderiv I I (Sigma.mk i) x = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt I I (Sigma.mk i : M i → Σ i, M i) x :=
    ((isLocalDiffeomorph_sigmaMk M I (n := 1) i).contMDiff.mdifferentiable one_ne_zero) x
  rw [hd.mfderiv]
  have hev : ∀ᶠ q in 𝓝[Set.range I] (extChartAt I x x),
      writtenInExtChartAt I I x (Sigma.mk i) q = id q := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with q hq
    exact (extChartAt_sigmaMk i x _).trans ((extChartAt I x).right_inv hq)
  rw [Filter.EventuallyEq.fderivWithin_eq hev
    ((extChartAt_sigmaMk i x _).trans ((extChartAt I x).right_inv (mem_extChartAt_target x)))]
  exact fderivWithin_id (I.uniqueDiffWithinAt_image)

variable [∀ i, IsManifold I 1 (M i)]

/-- The orientation of the disjoint union with given restrictions to the members. -/
def sigmaOrientation (o : ∀ i, Manifold.Orientation I (M i)) :
    letI := isManifold_sigmaChartedSpace M I (n := 1)
    Manifold.Orientation I (Σ i, M i) :=
  letI := isManifold_sigmaChartedSpace M I (n := 1)
  { toFun := fun p => (o p.1).toFun p.2
    locally_const := fun ⟨i, x₀⟩ => by
      rw [Sigma.nhds_mk, Filter.eventually_map]
      filter_upwards [(o i).locally_const x₀] with x ⟨A, hA, h⟩
      refine ⟨A, fun v => (hA v).trans ?_, h⟩
      rw [tangentCoordChange_def, tangentCoordChange_def, extChartAt_sigmaMk]
      refine congrArg (fun f : E → E => fderivWithin ℝ f (range I) (extChartAt I x x) v)
        (funext fun q => ?_)
      exact (extChartAt_sigmaMk i x₀ _).symm }

/-- The inclusions of the members preserve orientation. -/
theorem preserves_sigmaMk (o : ∀ i, Manifold.Orientation I (M i)) (i : ι) :
    letI := isManifold_sigmaChartedSpace M I (n := 1)
    (o i).Preserves (sigmaOrientation o) (Sigma.mk i) := by
  let := isManifold_sigmaChartedSpace M I (n := 1)
  rw [Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_sigmaMk]
    rfl
  · exact Orientation.map_refl_apply (V := E) ((o i).toFun x)

end FurtherTheory.Disorientation
