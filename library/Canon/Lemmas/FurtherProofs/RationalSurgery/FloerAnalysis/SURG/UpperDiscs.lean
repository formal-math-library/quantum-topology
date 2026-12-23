/-
The discs of the upper handlebody of a filling bounded by the upper circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FillingSplitting

/-!
# The discs of the upper circles

In a filling, the circles on the sides of the tunnels and the circle of the slope bound discs of
the upper piece which meet the lower piece in their boundary circles only.

## Main results

* `FloerAnalysis.Surgery.Filling.exists_sideDisc`, `FloerAnalysis.Surgery.Filling.exists_slopeDisc`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling
  FurtherProofs.RationalSurgery.Manifold3.TunnelFilling Manifold3.SurgeryData

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Filling

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
  {p q r s : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T p q r s M oM) {t : ℕ}
  {φ : Fin t → E3 → Y} (hφ : IsTunnelCharts T.closedTube φ)

include hφ

/-- A circle around a tunnel bounds a disc of the upper piece. -/
theorem exists_sideDisc (i : Fin t) {c : ℝ} (hc : |c| < 1) :
    ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ F.upperBody φ ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ F.lowerBody φ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = F.extend (φ i (sidePoint c u)) := by
  obtain ⟨D, hDc, hDi, hD, hDfr, hDu⟩ :=
    exists_tunnelDisc (f := fun _ => c) continuous_const fun _ => hc
  have hmem : ∀ z, φ i (D z) ∈ K.complement := fun z =>
    apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) (hD z).1.le
  have hbody : ∀ z, φ i (D z) ∈ tunnelBody T φ := fun z =>
    Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ (hD z).2⟩)
  refine ⟨fun z => F.extend (φ i (D z)), ?_, ?_, fun z => ?_,
    fun z u hz => by simp only [hDu z u hz]⟩
  · refine (Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun z =>
      (F.isLocalDiffeomorphAt_extend (hmem z)).contMDiffAt.continuousAt.comp
        (f := fun z => φ i (D z)) ((continuous_chart hφ i).comp hDc).continuousAt)
      fun z z' h => hDi ((hφ.1 i).2 (F.extend_injOn (hmem z) (hmem z') h))).isEmbedding
  · rintro _ ⟨z, rfl⟩
    exact (F.extend_mem_upperBody_iff hφ (hmem z)).2 (hbody z)
  · rw [F.extend_mem_lowerBody_iff (hmem z), ← hDfr z, frontier_tunnelModel,
      ← preimage_frontier_tunnelBody hφ i, mem_preimage, ← tunnelExterior_inter_tunnelBody hφ]
    exact (and_iff_left (hbody z)).symm

/-- The circle of the slope bounds a disc of the upper piece. -/
theorem exists_slopeDisc {f : Circle → ℝ} (hf : Continuous f)
    (hdis : Disjoint (range (slopeLoop T p q r s f)) (⋃ i, φ i '' tunnelFeet)) :
    ∃ D : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding D ∧ range D ⊆ F.upperBody φ ∧
      (∀ z : closedBall (0 : ℂ) 1, D z ∈ F.lowerBody φ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = F.extend (slopeLoop T p q r s f u) := by
  obtain ⟨D, hDe, hDs, hDt, hDu⟩ := F.exists_disc hf
  refine ⟨D, hDe, hDs.trans subset_union_left, fun z => ⟨fun h => ?_, fun h => ?_⟩, hDu⟩
  · obtain ⟨y, hy, hyD⟩ := h
    have hyc := tunnelExterior_subset_complement hy
    have htube : y ∈ T.closedTube :=
      (F.extend_mem_solidTorus_iff hyc).1 (hyD ▸ hDs (mem_range_self z))
    have hyT : y ∈ T.boundaryTorus 0 := by
      have hext : y ∈ T.exterior := closure_minimal
        (compl_subset_compl.2 ((T.closedTube_eq ▸ subset_union_left).trans subset_union_left))
        T.isClosed_exterior hy
      rw [T.closedTube_eq] at htube
      obtain ⟨j, hj⟩ := mem_iUnion.1 (htube.resolve_left hext)
      rwa [Subsingleton.elim j 0] at hj
    obtain ⟨⟨a, w⟩, ⟨-, hw⟩, haw⟩ := hyT
    obtain ⟨x, hx, hxn⟩ :=
      exists_apply_eq (fun _ : Fin 1 => F.det) F.glue' (0 : Fin 1) ⟨y, hyc⟩ haw.symm
    rw [mem_sphere_zero_iff_norm] at hw
    refine (hDt z).1 ⟨x, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (hxn.trans hw)⟩, ?_⟩
    rw [← hyD, F.extend_apply ⟨y, hyc⟩, hx]
  · rw [hDu z ⟨z, mem_sphere_zero_iff_norm.2 h⟩ rfl]
    refine mem_image_of_mem _ (tunnelExterior_inter_tunnelBody hφ ▸ ?_ :
      slopeLoop T p q r s f _ ∈ tunnelExterior T φ ∩ tunnelBody T φ).1
    rw [frontier_tunnelBody hφ]
    exact Or.inl ⟨slopeLoop_mem_boundaryTorus T p q r s f _, fun hfeet =>
      hdis.le_bot ⟨mem_range_self _, hfeet⟩⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.Filling
