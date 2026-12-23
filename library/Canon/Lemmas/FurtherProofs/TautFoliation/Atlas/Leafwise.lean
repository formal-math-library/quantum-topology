/-
The plaques of a chart with continuously differentiable leaves are uniformly close to planes.
-/
import Canon.Topology.Pseudogroup.Taut
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Plaques near a point

* `Topology.Pseudogroup.IsLeafwiseC1Chart.exists_approx`: near a point `x` the differences of points
  of one plaque, read in the chart of the manifold at `x`, are given by the derivative of the plaque
  at `x`, up to an error that is small against the difference.
-/

namespace Topology.Pseudogroup

open Set Filter Bundle
open scoped _root_.Manifold _root_.Topology ContDiff

variable {M : Type*} [TopologicalSpace M] {V H : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [ChartedSpace H M]
  [IsManifold I 1 M] {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup N]

/-- The plaques near `x` are uniformly approximated by the derivative of the plaque at `x`. -/
theorem IsLeafwiseC1Chart.exists_approx {φ : OpenPartialHomeomorph M (E × N)}
    (hL : IsLeafwiseC1Chart I φ) {x : M} (hx : x ∈ φ.source) :
    ∃ D : E →L[ℝ] V, (∀ v, D v = mfderiv I 𝓘(ℝ, V) (extChartAt I x) x
        (mfderiv 𝓘(ℝ, E) I (fun u => φ.symm (u, (φ x).2)) (φ x).1 v)) ∧
      Function.Injective D ∧ ∀ η > 0, ∀ᶠ p : M × M in 𝓝 (x, x), (φ p.1).2 = (φ p.2).2 →
        ‖extChartAt I x p.2 - extChartAt I x p.1 - D ((φ p.2).1 - (φ p.1).1)‖ ≤
          η * ‖(φ p.2).1 - (φ p.1).1‖ := by
  set e := extChartAt I x with he
  set q₀ := φ x with hq₀
  -- the derivative along the plaques, read in the chart of the manifold at `x`
  let P : E × N → E → M := fun q u => φ.symm (u, q.2)
  let D : E × N → E →L[ℝ] V := fun q => fderiv ℝ (e ∘ P q) q.1
  set W := φ.target ∩ φ.symm ⁻¹' e.source with hW
  have hWo : IsOpen W := φ.isOpen_inter_preimage_symm (isOpen_extChartAt_source x)
  have hWq : q₀ ∈ W := ⟨φ.map_source hx, show φ.symm (φ x) ∈ e.source by
    rw [φ.left_inv hx]; exact mem_extChartAt_source x⟩
  have hE : ∀ y ∈ e.source, MDifferentiableAt I 𝓘(ℝ, V) e y := fun y hy =>
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hP : ∀ q ∈ W, DifferentiableAt ℝ (e ∘ P q) q.1 := fun q hq =>
    ((hE _ hq.2).comp q.1 (hL.1 q hq.1).1).differentiableAt
  have hDv : ∀ v, ContinuousOn (fun q => D q v) W := by
    intro v
    have hT : ContinuousOn (tangentMap I 𝓘(ℝ, V) e) (TotalSpace.proj ⁻¹' e.source) := by
      refine ((contMDiffOn_extChartAt (n := 1) (I := I) (x := x)).continuousOn_tangentMapWithin
        le_rfl (chartAt H x).open_source.uniqueMDiffOn).mono ?_ |>.congr fun p hp => ?_
      · rw [he, extChartAt_source]
      · refine (tangentMapWithin_eq_tangentMap ?_ (hE _ hp)).symm
        exact (chartAt H x).open_source.uniqueMDiffOn p.1 (by rwa [← extChartAt_source I])
    have hS : ContinuousOn (fun q => tangentMap 𝓘(ℝ, E) I (P q) ⟨q.1, v⟩) W :=
      hL.2.comp (continuous_id.prodMk continuous_const).continuousOn fun q hq =>
        ⟨hq.1, mem_univ _⟩
    have hsnd : Continuous fun p : TangentBundle 𝓘(ℝ, V) V => (p.2 : V) :=
      continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous
    refine (hsnd.comp_continuousOn (hT.comp hS fun q hq => hq.2)).congr fun q hq => ?_
    show fderiv ℝ (e ∘ P q) q.1 v = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp q.1 (hE _ hq.2) (hL.1 q hq.1).1]
    rfl
  have hD : ContinuousOn D W := continuousOn_clm_apply.2 hDv
  have hPq : P q₀ q₀.1 = x := φ.left_inv hx
  have hcomp : ∀ v, D q₀ v = mfderiv I 𝓘(ℝ, V) e x
      (mfderiv 𝓘(ℝ, E) I (P q₀) q₀.1 v) := fun v => by
    show fderiv ℝ (e ∘ P q₀) q₀.1 v = _
    rw [← mfderiv_eq_fderiv, mfderiv_comp q₀.1 (hE _ hWq.2) (hL.1 q₀ hWq.1).1]
    rw [← hPq]
    rfl
  refine ⟨D q₀, hcomp, fun v w hvw => ?_, fun η hη => ?_⟩
  · rw [hcomp, hcomp] at hvw
    exact (hL.1 q₀ hWq.1).2
      ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective hvw)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hWq)
    ((hD.continuousAt (hWo.mem_nhds hWq)).preimage_mem_nhds (Metric.ball_mem_nhds _ hη)))
  have hnear : ∀ᶠ a in 𝓝 x, a ∈ φ.source ∧ φ a ∈ Metric.ball q₀ r :=
    (φ.open_source.eventually_mem hx).and
      ((φ.continuousAt hx).eventually (Metric.ball_mem_nhds _ hr))
  filter_upwards [hnear.prodMk_nhds hnear] with ⟨a, b⟩ ⟨⟨hsa, hba⟩, hsb, hbb⟩ hy
  simp only at hsa hba hsb hbb hy ⊢
  have hseg : ∀ u ∈ segment ℝ (φ a).1 (φ b).1, (u, (φ a).2) ∈ Metric.ball q₀ r := fun u hu => by
    rw [← ball_prod_same] at hba hbb ⊢
    exact ⟨(convex_ball _ _).segment_subset hba.1 hbb.1 hu, hba.2⟩
  have hmvt := (convex_segment (φ a).1 (φ b).1).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := e ∘ P (φ a)) (f' := fun u => D (u, (φ a).2)) (φ := D q₀) (C := η)
    (fun u hu => ((hP (u, (φ a).2) (hball (hseg u hu)).1).hasFDerivAt).hasFDerivWithinAt)
    (fun u hu => le_of_lt (by simpa [dist_eq_norm] using (hball (hseg u hu)).2))
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hPa : (e ∘ P (φ a)) (φ a).1 = e a := congrArg e (φ.left_inv hsa)
  have hPb : (e ∘ P (φ a)) (φ b).1 = e b := by
    show e (φ.symm ((φ b).1, (φ a).2)) = e b
    rw [hy, Prod.mk.eta, φ.left_inv hsb]
  rwa [hPa, hPb] at hmvt

end Topology.Pseudogroup
