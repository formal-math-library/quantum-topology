/-
Orientations and framings of the disjoint union of a family of manifolds.
-/
import Canon.Lemmas.FactorizationHomology.FramingOpens
import Canon.Lemmas.Manifold.TangentFramingContinuous
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion

/-!
# Orientations and framings of disjoint unions of families

## Main definitions and results

* `Manifold.Orientation.sigma o`: the orientation of the disjoint union of a family of oriented
  manifolds.
* `Manifold.isTangentFraming_sigma`: framings of the members are a framing of the disjoint union.
* `Manifold.hasMFDerivAt_sigmaMk`: the differential of the inclusion of a member is the identity.
-/

open FieldTheoryResults.RTDefect Function Topology OpenPartialHomeomorph Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

attribute [local instance] sigmaChartedSpace

variable {ι : Type*} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)]

theorem chartAt_sigma (i : ι) (x : M i) (y : M i) :
    chartAt H (⟨i, x⟩ : Σ i, M i) ⟨i, y⟩ = chartAt H x y := by
  have : Nonempty H := ⟨chartAt H x x⟩
  exact lift_openEmbedding_apply (chartAt H x) IsOpenEmbedding.sigmaMk

theorem chartAt_sigma_symm (i : ι) (x : M i) (y : H) :
    (chartAt H (⟨i, x⟩ : Σ i, M i)).symm y = ⟨i, (chartAt H x).symm y⟩ :=
  rfl

/-- The differential of the inclusion of a member in the disjoint union is the identity. -/
theorem hasMFDerivAt_sigmaMk (i : ι) (x : M i) :
    HasMFDerivAt I I (Sigma.mk i : M i → Σ i, M i) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_sigmaMk.continuousAt, ?_⟩
  have hmem : I.symm ⁻¹' (chartAt H x).target ∩ Set.range I ∈ 𝓝[Set.range I] (extChartAt I x x) := by
    rw [← I.image_eq (chartAt H x).target]
    exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source H x)
  have h : ∀ y ∈ I.symm ⁻¹' (chartAt H x).target ∩ Set.range I,
      writtenInExtChartAt I I x (Sigma.mk i : M i → Σ i, M i) y = y := by
    rintro _ ⟨hy, z, rfl⟩
    change I (chartAt H (⟨i, x⟩ : Σ i, M i) ⟨i, (chartAt H x).symm (I.symm (I z))⟩) = I z
    rw [chartAt_sigma, (chartAt H x).right_inv hy, I.left_inv]
  refine (hasFDerivWithinAt_id (extChartAt I x x) _).congr_of_eventuallyEq
    (Filter.mem_of_superset hmem h) (h _ ?_)
  exact ⟨by simp, by simp [extChartAt]⟩

/-- A change of charts in the disjoint union is one of the member. -/
theorem tangentCoordChange_sigma [∀ i, IsManifold I 1 (M i)] (i : ι) (x y z : M i) :
    have := isManifold_sigmaChartedSpace M I (n := 1)
    tangentCoordChange I (⟨i, x⟩ : Σ i, M i) ⟨i, y⟩ ⟨i, z⟩ = tangentCoordChange I x y z := by
  intro _
  have h : extChartAt I (⟨i, y⟩ : Σ i, M i) ∘ (extChartAt I (⟨i, x⟩ : Σ i, M i)).symm =
      extChartAt I y ∘ (extChartAt I x).symm :=
    funext fun v => congrArg I (chartAt_sigma i y _)
  rw [tangentCoordChange_def, tangentCoordChange_def, h]
  exact congrArg (fderivWithin ℝ _ _) (congrArg I (chartAt_sigma i x z))

/-- The orientation of the disjoint union of a family of oriented manifolds. -/
def Orientation.sigma [∀ i, IsManifold I 1 (M i)] (o : ∀ i, Orientation I (M i)) :
    have := isManifold_sigmaChartedSpace M I (n := 1)
    Orientation I (Σ i, M i) :=
  have := isManifold_sigmaChartedSpace M I (n := 1)
  { toFun := fun x => (o x.1).toFun x.2
    locally_const := fun ⟨i, x₀⟩ => by
      rw [IsOpenEmbedding.sigmaMk.map_nhds_eq x₀ |>.symm, Filter.eventually_map]
      filter_upwards [(o i).locally_const x₀] with x hx
      rwa [tangentCoordChange_sigma] }

variable {n : ℕ} {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}

/-- Framings of the members of a family of manifolds form a framing of the disjoint union. -/
theorem isTangentFraming_sigma [∀ i, IsManifold I 1 (M i)]
    {F : ∀ i (p : M i), EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}
    (hF : ∀ i, IsTangentFraming (F i)) :
    have := isManifold_sigmaChartedSpace M I (n := 1)
    IsTangentFraming (I := I) (M := Σ i, M i) fun p => F p.1 p.2 := by
  intro _
  refine .of_continuous (continuous_iff_continuousAt.2 fun ⟨⟨i, x₀⟩, v₀⟩ => ?_)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt, ?_⟩
  have h := ((FiberBundle.continuousAt_totalSpace _ _).1 ((hF i).1.continuousAt (x := (x₀, v₀)))).2
  have he : IsOpenEmbedding (Prod.map (Sigma.mk i) id :
      M i × EuclideanSpace ℝ (Fin n) → (Σ i, M i) × EuclideanSpace ℝ (Fin n)) :=
    IsOpenEmbedding.sigmaMk.prodMap .id
  refine (he.continuousAt_iff (x := (x₀, v₀))).1 (h.congr (.of_forall fun q => ?_))
  exact (DFunLike.congr_fun (tangentCoordChange_sigma (I := I) i q.1 x₀ q.1) (F i q.1 q.2)).symm

end Manifold
