/-
Ribbon graphs in a chart of space as loose data.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.CGP.Modification.DiscWinding
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Ribbon graphs in a chart as loose data

A ribbon graph whose points lie in the image of a chart of space is the image of loose data in
the domain of the chart.

## Main results

* `LatticeConjectures.Skein.exists_shape_of_support_subset`: the loose data in the chart.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M}
  {W : Set (ℝ × ℝ × ℝ)}

/-- The inverse of a chart carries the orientation back to that of space. -/
theorem IsSpaceChart.preservesAt_inverse (hψ : IsSpaceChart o ψ W) {q : ℝ × ℝ × ℝ} (hq : q ∈ W) :
    o.PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (invFunOn ψ W) (ψ q) :=
  Manifold.Orientation.PreservesAt.of_comp_right (hψ.preservesAt q hq)
    ((Manifold.Orientation.preservesAt_id _ q).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hψ.isOpen.mem_nhds hq) fun x hx =>
        (hψ.injOn.leftInvOn_invFunOn hx).symm))
    ((hψ.inverse.2.contMDiffAt (hψ.inverse.1.mem_nhds (mem_image_of_mem _ hq))).mdifferentiableAt
      (by simp))
    (hψ.mdifferentiableAt hq)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Data without ribbons and coupons are loose. -/
theorem isLoose_void :
    (Diagram.void Boundary.empty_pts Boundary.empty_pts :
      Diagram (Boundary.empty : Boundary C) Boundary.empty).shape.IsLoose :=
  Diagram.isLoose_shape _

/-- **A ribbon graph in a chart is the image of loose data in the chart.** -/
theorem exists_shape_of_support_subset (hψ : IsSpaceChart o ψ W) {T : InManifold C o}
    (hT : T.support ⊆ ψ '' W) :
    ∃ S : Shape C, S.IsLoose ∧ shapePoints S ⊆ W ∧
      T.figure = Figure.image I ψ (shapeFigure S) := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · set D := (Diagram.void Boundary.empty_pts Boundary.empty_pts :
      Diagram (Boundary.empty : Boundary C) Boundary.empty)
    refine ⟨D.shape, isLoose_void, ?_, ?_⟩
    · rw [shapePoints_shape, Diagram.void_support]
      exact empty_subset _
    · rw [InManifold.void_figure, shapeFigure_shape, Diagram.void_figure]
      refine Prod.ext (image_empty _).symm (eq_empty_iff_forall_notMem.2 ?_).symm
      rintro w ⟨w₀, hw₀, -⟩
      exact hw₀
  obtain ⟨hWo, hinv⟩ := hψ.inverse
  have hS : P.diagram.shape.IsLoose := P.diagram.isLoose_shape
  have hK : shapePoints P.diagram.shape ⊆ P.nhd ∩ P.chart ⁻¹' (ψ '' W) := fun p hp =>
    ⟨P.support_subset_nhd hp, hT (P.support_graph.symm ▸ mem_image_of_mem _ hp)⟩
  have hO : IsOpen (P.nhd ∩ P.chart ⁻¹' (ψ '' W)) :=
    P.contMDiffOn_chart.continuousOn.isOpen_inter_preimage P.isOpen_nhd hWo
  have hg : ContDiffOn ℝ ∞ (invFunOn ψ W ∘ P.chart) (P.nhd ∩ P.chart ⁻¹' (ψ '' W)) :=
    (hinv.comp (P.contMDiffOn_chart.mono inter_subset_left) fun p hp => hp.2).contDiffOn
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hO (isCompact_shapePoints hS) hK hg
  have hev : ∀ p ∈ shapePoints P.diagram.shape, G =ᶠ[𝓝 p] invFunOn ψ W ∘ P.chart := fun p hp =>
    hGg.filter_mono (nhds_le_nhdsSet hp)
  have hmem : ∀ p ∈ shapePoints P.diagram.shape, G p ∈ W ∧ ψ (G p) = P.chart p := fun p hp => by
    rw [(hev p hp).self_of_nhds]
    exact ⟨invFunOn_mem (hK hp).2, invFunOn_eq (hK hp).2⟩
  have hdet : ∀ p ∈ shapePoints P.diagram.shape, 0 < det3 (fderiv ℝ G p (1, 0, 0))
      (fderiv ℝ G p (0, 1, 0)) (fderiv ℝ G p (0, 0, 1)) := fun p hp => by
    obtain ⟨hpN, q, hq, hpq⟩ := hK hp
    have h := hψ.preservesAt_inverse hq
    have hd := (hinv.contMDiffAt (hWo.mem_nhds (mem_image_of_mem _ hq))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [hpq] at h hd
    exact det3_fderiv_pos_of_preservesAt_space ((h.comp (P.preservesAt_chart p hpN) hd
      ((isSpaceChart_drawing P).mdifferentiableAt hpN)).congr_of_eventuallyEq (hev p hp).symm)
  refine ⟨P.diagram.shape.move G, isLoose_moveOn hS hG (fun a ha b hb e => ?_) hdet, ?_, ?_⟩
  · exact P.injOn_chart (hK ha).1 (hK hb).1
      ((hmem a ha).2.symm.trans ((congrArg ψ e).trans (hmem b hb).2))
  · rw [shapePoints_move]
    rintro _ ⟨p, hp, rfl⟩
    exact (hmem p hp).1
  · rw [figure_graph_drawing]
    refine (image_shapeFigure_move_eq hS (fun p hp => hψ.mdifferentiableAt (hmem p hp).1)
      (fun p _ => hG.differentiable (by simp) p) fun p hp => ?_).symm
    filter_upwards [hev p hp, hO.mem_nhds (hK hp)] with x hx hxO
    simp only [Function.comp_apply, hx]
    exact invFunOn_eq hxO.2

end LatticeConjectures.Skein
