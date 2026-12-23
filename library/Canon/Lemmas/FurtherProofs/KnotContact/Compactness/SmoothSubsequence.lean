/-
Subsequences that converge with all derivatives on a part of a convex domain.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target

/-!
# Subsequences that converge with all derivatives

## Main results

* `KnotContact.Compactness.exists_subseq_tendstoSmoothlyOn`: local bounds on all derivatives, on a
  part of a convex domain, give a subsequence that converges with all derivatives.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Compactness

/-- Maps that are eventually smooth, with bounded derivatives of every order, near each point of a
part `D ∩ S` of a convex domain `S` have a subsequence that converges with all derivatives there. -/
theorem exists_subseq_tendstoSmoothlyOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S D : Set E} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) {f : ℕ → E → F}
    (hf : ∀ x ∈ D ∩ S, ∃ r > 0, (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (ball x r ∩ S)) ∧
      ∀ k : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ y ∈ ball x r ∩ S, ‖iteratedFDerivWithin ℝ k (f n) S y‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ContDiffOn ℝ ∞ g (D ∩ S) ∧
      TendstoSmoothlyOn S D (fun n => f (φ n)) g := by
  choose! r hr hf using hf
  obtain ⟨t, htS, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := D ∩ S)
    (f := fun x => ball x (r x)) fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx))
  obtain ⟨c, hc⟩ := countable_iff_exists_subset_range.1 htc
  let B (m : ℕ) : Set E := S ∩ ball (c m) (r (c m))
  have hiter {m : ℕ} (k : ℕ) (h : E → F) {y : E} (hy : y ∈ B m) :
      iteratedFDerivWithin ℝ k h (B m) y = iteratedFDerivWithin ℝ k h S y :=
    iteratedFDerivWithin_inter_open isOpen_ball hy.2
  obtain ⟨φ, hφ, h⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => c m ∈ D ∩ S → ∃ g : E → F, ContDiffOn ℝ ∞ g (B m) ∧
      (∀ y ∈ B m, Tendsto (fun n => f (φ n) y) atTop (𝓝 (g y))) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f (φ n)) S)
        (iteratedFDerivWithin ℝ k g S) atTop (B m))
    (fun m φ hφ => by
      by_cases hm : c m ∈ D ∩ S
      · obtain ⟨ψ, g, hψ, hg, hψg, hψ'⟩ := FloerAnalysis.exists_subseq_contDiffOn_tendsto
          (hS.inter (convex_ball (c m) (r (c m)))) (hu.inter isOpen_ball) (f := fun n => f (φ n))
          fun x hx => ⟨1, one_pos, (hφ.tendsto_atTop.eventually (hf _ hm).1).mono fun n hn =>
            hn.mono fun y hy => ⟨hy.1.2, hy.1.1⟩, fun k => by
              obtain ⟨C, hC⟩ := (hf _ hm).2 k
              exact ⟨C, (hφ.tendsto_atTop.eventually hC).mono fun n hn y hy =>
                (congrArg norm (hiter k _ hy.1)).trans_le (hn y ⟨hy.1.2, hy.1.1⟩)⟩⟩
        exact ⟨ψ, hψ, fun _ => ⟨g, hg, fun y hy => hψg.tendsto_at hy, fun k =>
          ((hψ' k).congr fun n y hy => hiter k _ hy).congr_right fun y hy => hiter k _ hy⟩⟩
      · exact ⟨id, strictMono_id, fun h => (hm h).elim⟩)
    (fun m φ φ' σ hP hσ h hm => by
      obtain ⟨g, hg, hg', hg''⟩ := hP hm
      refine ⟨g, hg, fun y hy => ((hg' y hy).comp hσ).congr' (h.mono fun n hn => by simp [hn]),
        fun k u hu y hy => ?_⟩
      obtain ⟨t, ht, ht'⟩ := hg'' k u hu y hy
      refine ⟨t, ht, ?_⟩
      filter_upwards [h, hσ.eventually ht'] with n hn hn'
      rw [hn]
      exact hn')
  let g := fun y => limUnder atTop fun n => f (φ n) y
  have key (x : E) (hx : x ∈ D ∩ S) : ∃ V ∈ 𝓝[D ∩ S] x, x ∈ V ∧ ContDiffOn ℝ ∞ g V ∧ ∀ k : ℕ,
      TendstoLocallyUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f (φ n)) S)
        (iteratedFDerivWithin ℝ k g S) atTop V := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    obtain ⟨m, rfl⟩ := hc hy
    obtain ⟨g', hg', h₀, h⟩ := h m (htS hy)
    have hg : EqOn g g' (B m) := fun y hy => (h₀ y hy).limUnder_eq
    refine ⟨B m, inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_right)
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxy)), ⟨hx.2, hxy⟩, hg'.congr hg, fun k =>
        (h k).congr_right fun y hy => ?_⟩
    rw [← hiter k g hy, ← hiter k g' hy]
    exact (iteratedFDerivWithin_congr hg hy k).symm
  refine ⟨φ, g, hφ, fun x hx => ?_, fun k u hu x hx => ?_⟩
  · obtain ⟨V, hV, hxV, hg, -⟩ := key x hx
    exact (hg x hxV).mono_of_mem_nhdsWithin hV
  · obtain ⟨V, hV, hxV, -, h⟩ := key x hx
    obtain ⟨t, ht, h⟩ := h k u hu x hxV
    exact ⟨t, nhdsWithin_le_of_mem hV ht, h⟩

end KnotContact.Compactness
