/-
Small cone charts of either orientation.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.TightWeb.Web

/-!
# Small and positive cone charts

Space is shrunk into a small ball along its rays, and the reflection in the plane of the tripod
changes the orientation of a cone chart.

## Main results

* `FurtherProofs.TightWeb.IsConeChart.comp`: changes of the chart that keep the tripod.
* `FurtherProofs.TightWeb.IsConeChart.exists_isometry`: changes of the orientation.
* `FurtherProofs.TightWeb.IsConeChart.exists_positive`: small charts of the given orientation.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The tripod consists of rays. -/
theorem smul_mem_tripod {c : ℝ} (hc : 0 < c) {x : Space} : c • x ∈ tripod ↔ x ∈ tripod := by
  have h {c : ℝ} (hc : 0 < c) {x : Space} (hx : x ∈ tripod) : c • x ∈ tripod := by
    obtain ⟨h2, k, t, ht, h0, h1⟩ := hx
    exact ⟨by simp [h2], k, c * t, by positivity, by simp [h0, mul_assoc], by simp [h1, mul_assoc]⟩
  refine ⟨fun hx => ?_, h hc⟩
  have h1 := h (inv_pos.2 hc) hx
  rwa [inv_smul_smul₀ hc.ne'] at h1

/-- Space is shrunk into a ball along its rays. -/
theorem univBall_zero_apply {r : ℝ} (hr : 0 < r) (x : Space) :
    OpenPartialHomeomorph.univBall 0 r x = (r * (√(1 + ‖x‖ ^ 2))⁻¹) • x := by
  simp only [OpenPartialHomeomorph.univBall, dif_pos hr]
  show r • (√(1 + ‖x‖ ^ 2))⁻¹ • x + 0 = _
  rw [add_zero, smul_smul]

theorem isLocalDiffeomorph_univBall {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (OpenPartialHomeomorph.univBall (0 : Space) r) := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn _
    OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn ?_ (by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hr]
  exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] {K V : Set N} {b : Space → N}

/-- A cone chart after an embedding of space that keeps the tripod. -/
theorem IsConeChart.comp (hb : IsConeChart K V b) {σ : Space → Space} (hσ : IsOpenEmbedding σ)
    (hs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ) (h0 : σ 0 = 0) (ht : ∀ x, σ x ∈ tripod ↔ x ∈ tripod) :
    IsConeChart K V (b ∘ σ) where
  isOpenEmbedding := hb.isOpenEmbedding.comp hσ
  isLocalDiffeomorphOn x := (hs x).comp (hg := hb.isLocalDiffeomorphOn ⟨σ x, fun h =>
    x.2 (hσ.injective (h.trans h0.symm))⟩)
  preimage_web := by
    rw [preimage_comp, hb.preimage_web]
    exact ext ht
  preimage_vertices := by
    rw [preimage_comp, hb.preimage_vertices]
    exact ext fun x => ⟨fun h => hσ.injective (h.trans h0.symm), fun h => (congrArg σ h).trans h0⟩

/-- A cone chart which only uses the points in a ball. -/
theorem IsConeChart.comp_univBall (hb : IsConeChart K V b) {r : ℝ} (hr : 0 < r) :
    IsConeChart K V (b ∘ OpenPartialHomeomorph.univBall 0 r) := by
  refine hb.comp ((OpenPartialHomeomorph.univBall (0 : Space) r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)) (isLocalDiffeomorph_univBall hr)
    (OpenPartialHomeomorph.univBall_apply_zero _ _) fun x => ?_
  rw [univBall_zero_apply hr]
  exact smul_mem_tripod (by positivity)

theorem univBall_mem_ball {r : ℝ} (hr : 0 < r) (x : Space) :
    OpenPartialHomeomorph.univBall 0 r x ∈ ball (0 : Space) r := by
  rw [← OpenPartialHomeomorph.univBall_target _ hr]
  exact (OpenPartialHomeomorph.univBall (0 : Space) r).map_source (by simp)

/-- Every vertex with a cone chart has one with a small range. -/
theorem IsConeChart.exists_small (hb : IsConeChart K V b) {U : Set N} (hU : U ∈ 𝓝 (b 0)) :
    ∃ b' : Space → N, IsConeChart K V b' ∧ b' 0 = b 0 ∧ range b' ⊆ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hb.isOpenEmbedding.continuous.continuousAt hU)
  refine ⟨_, hb.comp_univBall hε, ?_, range_subset_iff.2 fun x => h (univBall_mem_ball hε x)⟩
  rw [Function.comp_apply, OpenPartialHomeomorph.univBall_apply_zero]

/-- A cone chart in an oriented 3-manifold is positive or becomes so after the reflection in the
plane of the tripod. -/
theorem IsConeChart.exists_isometry [IsManifold (𝓡 3) ∞ N] (hb : IsConeChart K V b)
    (o : Manifold.Orientation (𝓡 3) N) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, (∀ x, R x ∈ tripod ↔ x ∈ tripod) ∧
      ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b ∘ R) x := by
  have hc : IsPreconnected ({0}ᶜ : Set Space) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0).isPreconnected
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (Manifold.Orientation.euclidean 3) o
    (by simp) hc fun x hx => hb.isLocalDiffeomorphOn ⟨x, hx⟩ with h | h
  · exact ⟨.refl ℝ Space, fun _ => Iff.rfl, h⟩
  set e : Space := EuclideanSpace.single 2 1
  have he : e ≠ 0 := by simp [e]
  set R : Space ≃ₗᵢ[ℝ] Space := (Submodule.span ℝ {e})ᗮ.reflection
  have hR (x : Space) : R x = x - (2 * x 2) • e := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [e, EuclideanSpace.inner_single_left, mul_smul, ofNat_smul_eq_nsmul]
  refine ⟨R, fun x => ?_, fun x hx => ?_⟩
  · have h2 : (R x) 2 = -x 2 := by
      simp [hR, e]
      ring
    have h0 : (R x) 0 = x 0 := by simp [hR, e]
    have h1 : (R x) 1 = x 1 := by simp [hR, e]
    simp only [tripod, mem_ofPred_eq, h0, h1, h2, neg_eq_zero]
  · have h1 := Manifold.Orientation.euclidean_reverses_reflection e he x
    have hx' : R x ≠ 0 := by simpa using hx
    have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (R x) hx')
    rw [Manifold.Orientation.neg_neg] at h2
    exact h2.comp h1 ((hb.isLocalDiffeomorphOn ⟨_, hx'⟩).mdifferentiableAt (by simp))
      (R.toContinuousLinearEquiv.differentiable x).mdifferentiableAt

/-- A cone chart after an isometry that keeps the tripod. -/
theorem IsConeChart.comp_isometry (hb : IsConeChart K V b) {R : Space ≃ₗᵢ[ℝ] Space}
    (hR : ∀ x, R x ∈ tripod ↔ x ∈ tripod) : IsConeChart K V (b ∘ R) :=
  hb.comp R.toHomeomorph.isOpenEmbedding (fun x =>
    R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (map_zero R) hR

/-- In an oriented 3-manifold every vertex with a cone chart has a positive one with a small
range. -/
theorem IsConeChart.exists_positive [IsManifold (𝓡 3) ∞ N] (hb : IsConeChart K V b) {U : Set N}
    (hU : U ∈ 𝓝 (b 0)) (o : Manifold.Orientation (𝓡 3) N) :
    ∃ b' : Space → N, IsConeChart K V b' ∧ b' 0 = b 0 ∧ range b' ⊆ U ∧
      ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o b' x := by
  obtain ⟨b', hb', h0, hr⟩ := hb.exists_small hU
  obtain ⟨R, hR, h⟩ := hb'.exists_isometry o
  exact ⟨b' ∘ R, hb'.comp_isometry hR, by rw [Function.comp_apply, map_zero, h0],
    (range_comp_subset_range _ _).trans hr, h⟩

end FurtherProofs.TightWeb
