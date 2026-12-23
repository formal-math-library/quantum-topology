import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Links2.Proofs.PlaneDiagram.Basic
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows

/-!
# Windows and disc charts

The moves of marked diagrams take place, in the proofs, in the unit disc of a window, an embedding
of the plane into the surface (`Canon.IsSurfaceWindow`), and officially in the closed disc of a
chart (`Diagram.MarkedDiagram.IsDiscChart`).  The windows are the inverses of the disc charts onto
the whole plane.

## Main definitions and results

* `Published2.Links.MarkedDiagram.chartWindow`: the embedding of the plane given by a chart.
* `Published2.Links.MarkedDiagram.isSurfaceWindow_chartWindow`, `exists_chartWindow_eq`: the
  windows are the embeddings given by the disc charts onto the plane.
-/

open Set Filter Function Metric
open scoped Topology ContDiff Manifold Real

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc)
open Published2.Links.PlaneDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- A smooth map from a complete normed space with surjective differential at a point takes an
interior point there. -/
theorem isInteriorPoint_of_surjective_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [CompleteSpace E] {φ : V → F} {z : V} (hφ : ContMDiffAt 𝓘(ℝ, V) J 1 φ z)
    (h : Surjective (mfderiv 𝓘(ℝ, V) J φ z)) : J.IsInteriorPoint (φ z) := by
  have h1 : ContDiffAt ℝ 1 (extChartAt J (φ z) ∘ φ) z :=
    ((contMDiffAt_extChartAt (x := φ z)).comp z hφ).contDiffAt
  have h2 : mfderiv 𝓘(ℝ, V) J φ z = fderiv ℝ (extChartAt J (φ z) ∘ φ) z := by
    rw [(hφ.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt]
    rfl
  have h3 : (fderiv ℝ (extChartAt J (φ z) ∘ φ) z).range = ⊤ :=
    LinearMap.range_eq_top.2 (by rw [h2] at h; exact h)
  have h4 := (h1.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj h3
  refine mem_interior_iff_mem_nhds.2 (h4 ▸ mem_map.2 (univ_mem' fun w => ?_))
  exact mem_range_self _

/-- The embedding of the plane given by a chart onto the plane. -/
noncomputable def chartWindow (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (z : ℝ × ℝ) : F :=
  e.symm (planeCoord.symm z)

/-- The coordinates of a chart onto the plane undo its embedding of the plane. -/
theorem planeCoord_chartWindow (htar : e.target = univ) (z : ℝ × ℝ) :
    planeCoord (e (chartWindow e z)) = z := by
  rw [chartWindow, e.right_inv (by rw [htar]; exact mem_univ _), planeCoord.apply_symm_apply]

/-- The embedding of the plane given by a chart undoes the coordinates of the chart. -/
theorem chartWindow_planeCoord {x : F} (hx : x ∈ e.source) :
    chartWindow e (planeCoord (e x)) = x := by
  rw [chartWindow, planeCoord.symm_apply_apply, e.left_inv hx]

/-- The embedding of the plane given by a chart takes values in the domain of the chart. -/
theorem chartWindow_mem_source (htar : e.target = univ) (z : ℝ × ℝ) :
    chartWindow e z ∈ e.source :=
  e.map_target (by rw [htar]; exact mem_univ _)

/-- **The disc charts onto the plane are the windows of the proofs**: a smooth chart of a surface
onto the whole plane gives a window. -/
theorem isSurfaceWindow_chartWindow [IsManifold J ∞ F] (hE : Module.finrank ℝ E = 2)
    (he : IsDiscChart J e) (htar : e.target = univ) : Canon.IsSurfaceWindow J (chartWindow e) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (chartWindow e) := by
    have h1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm :=
      contMDiffOn_univ.1 (htar ▸ he.2.1)
    exact h1.comp planeCoord.symm.contDiff.contMDiff
  have hg : ∀ z, MDifferentiableAt J 𝓘(ℝ, ℝ × ℝ) (fun x => planeCoord (e x)) (chartWindow e z) :=
    fun z => ((planeCoord.contDiff.contMDiff.contMDiffAt.comp _ (he.1.contMDiffAt
      (e.open_source.mem_nhds (chartWindow_mem_source htar z)))).mdifferentiableAt (by simp))
  refine Canon.isSurfaceWindow_of_leftInverse hs (g := fun x => planeCoord (e x))
    (planeCoord_chartWindow htar) hg fun z =>
    isInteriorPoint_of_surjective_mfderiv (hs.contMDiffAt.of_le (by simp)) fun v => ?_
  -- the embedding also undoes the coordinates near the point
  have h1 : (chartWindow e ∘ fun x => planeCoord (e x)) =ᶠ[𝓝 (chartWindow e z)] id := by
    filter_upwards [e.open_source.mem_nhds (chartWindow_mem_source htar z)] with x hx
      using chartWindow_planeCoord hx
  have h2 := mfderiv_comp (chartWindow e z) (I' := 𝓘(ℝ, ℝ × ℝ))
    (hs.mdifferentiable (by simp) (planeCoord (e (chartWindow e z)))) (hg z)
  rw [h1.mfderiv_eq, mfderiv_id, planeCoord_chartWindow htar] at h2
  exact ⟨_, (DFunLike.congr_fun h2 v).symm⟩

/-- Every window of the proofs is given by a disc chart onto the plane. -/
theorem exists_chartWindow_eq (hE : Module.finrank ℝ E = 2) {φ : ℝ × ℝ → F}
    (hφ : Canon.IsSurfaceWindow J φ) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsDiscChart J e ∧ e.target = univ ∧
      chartWindow e = φ := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let ψ : OpenPartialHomeomorph (ℝ × ℝ) F := (hφ.isOpenEmbedding hE).toOpenPartialHomeomorph φ
  have hψs : ψ.source = univ := (hφ.isOpenEmbedding hE).toOpenPartialHomeomorph_source _
  have hψt : ψ.target = range φ := (hφ.isOpenEmbedding hE).toOpenPartialHomeomorph_target _
  have hψ : ∀ x ∈ range φ, ψ.symm x = invFun φ x := by
    rintro _ ⟨z, rfl⟩
    rw [hφ.invFun_apply]
    exact ψ.left_inv (hψs ▸ mem_univ z)
  refine ⟨ψ.symm.transHomeomorph planeCoord.symm.toHomeomorph, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · change ContMDiffOn J _ ∞ (fun x => planeCoord.symm (ψ.symm x)) ψ.target
    rw [hψt]
    exact planeCoord.symm.contDiff.contMDiff.comp_contMDiffOn
      ((hφ.contMDiffOn_invFun hE).congr hψ)
  · exact (hφ.1.comp planeCoord.contDiff.contMDiff).contMDiffOn
  · intro w _
    change planeCoord w ∈ ψ.source
    rw [hψs]
    exact mem_univ _
  · change planeCoord ⁻¹' ψ.source = univ
    rw [hψs, preimage_univ]
  · funext z
    change φ (planeCoord (planeCoord.symm z)) = φ z
    rw [planeCoord.apply_symm_apply]

/-- The points of a window with coordinates in a set. -/
private theorem mem_chartWindow_image (htar : e.target = univ) {A : Set (ℝ × ℝ)} {x : F} :
    x ∈ chartWindow e '' A ↔ x ∈ e.source ∧ planeCoord (e x) ∈ A := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨chartWindow_mem_source htar z, by rwa [planeCoord_chartWindow htar]⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, h, chartWindow_planeCoord hx⟩

/-- The square of the norm of a vector of the plane in coordinates. -/
private theorem norm_sq_eq_planeCoord (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = ((planeCoord w).1 - (0 : ℝ × ℝ).1) ^ 2 + ((planeCoord w).2 - (0 : ℝ × ℝ).2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The points of the closed unit disc of a window. -/
theorem mem_chartWindow_roundDisc (htar : e.target = univ) {x : F} :
    x ∈ chartWindow e '' Canon.roundDisc 0 1 ↔ x ∈ e.source ∧ ‖e x‖ ≤ 1 := by
  rw [mem_chartWindow_image htar, ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_planeCoord]
  rfl

/-- The points of the open unit disc of a window. -/
theorem mem_chartWindow_openRoundDisc (htar : e.target = univ) {x : F} :
    x ∈ chartWindow e '' Canon.openRoundDisc 0 1 ↔ x ∈ e.source ∧ ‖e x‖ < 1 := by
  rw [mem_chartWindow_image htar, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_planeCoord]
  rfl

/-- The velocity of a curve in the coordinates of a window. -/
theorem windowVelocity_chartWindow (htar : e.target = univ) {γ : ℝ → F} {t : ℝ}
    (hγ : ContinuousAt γ t) (ht : γ t ∈ e.source) :
    Canon.windowVelocity (chartWindow e) γ t = planeCoord (deriv (fun u => e (γ u)) t) := by
  have hinj : Injective (chartWindow e) := LeftInverse.injective (g := fun x => planeCoord (e x))
    (planeCoord_chartWindow htar)
  have h : (fun u => invFun (chartWindow e) (γ u)) =ᶠ[𝓝 t] fun u => planeCoord (e (γ u)) := by
    filter_upwards [hγ.eventually (e.open_source.mem_nhds ht)] with u hu
    conv_lhs => rw [← chartWindow_planeCoord hu]
    exact leftInverse_invFun hinj _
  rw [Canon.windowVelocity, h.deriv_eq]
  exact deriv_equiv_comp planeCoord _ t

end Published2.Links.MarkedDiagram
