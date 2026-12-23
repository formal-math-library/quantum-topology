/-
Derivatives of sections along maps which are smooth on an open set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FormOrder

/-!
# Derivatives along maps on open sets

`FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_iteratedFDeriv_read_comp_le` bounds the
derivatives of a section along a smooth map from a vector space by covariant derivatives.  Here the
map is smooth on an open set only.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_iteratedFDeriv_read_le_of_isOpen`
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {K O : Set Z}
  {θ : Z → M}

/-- **Derivatives in a gauge along a map** which is smooth on an open set. -/
theorem exists_enorm_iteratedFDeriv_read_le_of_isOpen (F : MetricBundle T V) (hO : IsOpen O)
    (hθ : ContMDiffOn 𝓘(ℝ, Z) I ∞ θ O) (hθk : MapsTo θ O (T.source k)) (hK : IsCompact K)
    (hKO : K ⊆ O) (m : ℕ) : ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ z ∈ K, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z => F.read k f (θ z)) z‖ₑ ≤ C * F.orderSize m f (θ z) := by
  refine hK.induction_on (p := fun K => ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ z ∈ K, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z => F.read k f (θ z)) z‖ₑ ≤ C * F.orderSize m f (θ z))
    ⟨0, by simp⟩ (fun L L' h ⟨C, hC⟩ => ⟨C, fun f hf z hz => hC f hf z (h hz)⟩)
    (fun L L' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun f hf z hz i hi => ?_⟩) fun z₀ hz₀ => ?_
  · rcases hz with hz | hz
    · exact (hC f hf z hz i hi).trans (mul_le_mul' (by exact_mod_cast le_max_left C C') le_rfl)
    · exact (hC' f hf z hz i hi).trans (mul_le_mul' (by exact_mod_cast le_max_right C C') le_rfl)
  · obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO z₀ (hKO hz₀)
    let χ : ContDiffBump z₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
    let κ (z : Z) : Z := z₀ + χ z • (z - z₀)
    have hκ : ContDiff ℝ ∞ κ :=
      contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))
    have hκO (z : Z) : κ z ∈ O := by
      refine hrO ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
      by_cases hz : z ∈ Metric.ball z₀ (r / 2)
      · exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans_lt
          ((mem_ball_iff_norm.1 hz).trans (by linarith))
      · rw [χ.zero_of_le_dist (not_lt.1 hz), zero_mul]
        exact hr
    have hκ1 {z : Z} (hz : z ∈ Metric.ball z₀ (r / 3)) : κ z = z := by
      simp only [κ]
      rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul, add_sub_cancel]
    have hθκ : ContMDiff 𝓘(ℝ, Z) I ∞ fun z => θ (κ z) := fun z =>
      (hθ.contMDiffAt (hO.mem_nhds (hκO z))).comp z hκ.contMDiff.contMDiffAt
    obtain ⟨C, hC⟩ := F.exists_enorm_iteratedFDeriv_read_comp_le (k := k) hθκ
      (isCompact_closedBall z₀ (r / 4)) (fun z _ => hθk (hκO z)) m
    refine ⟨Metric.closedBall z₀ (r / 4), mem_nhdsWithin_of_mem_nhds
      (Metric.closedBall_mem_nhds z₀ (by positivity)), C, fun f hf z hz i hi => ?_⟩
    have hz' : z ∈ Metric.ball z₀ (r / 3) :=
      Metric.closedBall_subset_ball (by linarith) hz
    have h1 : (fun z => F.read k f (θ z)) =ᶠ[𝓝 z] fun z => F.read k f (θ (κ z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with y hy
      rw [hκ1 hy]
    have h2 := hC f hf z hz i hi
    rw [hκ1 hz'] at h2
    rwa [(h1.iteratedFDeriv ℝ i).eq_of_nhds]

end FurtherProofs.InstantonKnot.MetricBundle
