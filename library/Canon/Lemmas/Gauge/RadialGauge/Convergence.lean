/-
Subsequences of maps with bounded derivatives that converge with all derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CPT.SmoothAscoli
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Subsequences that converge with all derivatives

A sequence of maps on a convex open set whose derivatives are bounded order by order has a
subsequence that tends with all derivatives to a smooth map near every point of the set.  In
Uhlenbeck's compactness theorem the maps are the components of connection forms in radial gauges.

## Main results

* `Gauge.RadialGauge.exists_subseq_tendstoNear`: Ascoli's theorem for all derivatives.
* `Gauge.RadialGauge.exists_subseq_tendstoNear_pi`: the same for finite families of maps.
-/

open Set Metric Filter Topology SmoothConvergence
open scoped ContDiff

noncomputable section

namespace Gauge.RadialGauge

/-- **Ascoli's theorem with all derivatives**, on a convex open set. -/
theorem exists_subseq_tendstoNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U) {f : ℕ → E → F}
    (hf : ∀ m, ContDiffOn ℝ ∞ (f m) U)
    (hb : ∀ k : ℕ, ∃ C, ∀ m, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f m) x‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : E → F), StrictMono φ ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ x ∈ U, TendstoNear atTop (fun m => f (φ m)) g x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨φ, g, hφ, hg, -, hlim⟩ := FloerAnalysis.exists_subseq_contDiffOn_tendsto hconv
    hU.uniqueDiffOn (f := f) fun x hx => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x hx
      refine ⟨r, hr, Eventually.of_forall fun m => (hf m).mono inter_subset_left, fun k => ?_⟩
      obtain ⟨C, hC⟩ := hb k
      refine ⟨C, Eventually.of_forall fun m y hy => ?_⟩
      rw [iteratedFDerivWithin_of_isOpen k hU hy.1]
      exact hC m y hy.1
  refine ⟨φ, g, hφ, hg, fun x hx => ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hB : ball x r ⊆ U := ball_subset_closedBall.trans hsub
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr, Eventually.of_forall fun m => (hf _).mono hB,
    hg.mono hB, fun k j _ ε hε => ?_⟩
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 (hlim j) (closedBall x r) hsub
    (isCompact_closedBall x r)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with m hm y hy
  have h := hm y (ball_subset_closedBall hy)
  rw [iteratedFDerivWithin_of_isOpen j hU (hB hy), iteratedFDerivWithin_of_isOpen j hU (hB hy),
    dist_eq_norm, ← norm_neg, neg_sub] at h
  rwa [iteratedFDeriv_sub_apply
    (((hf _).contDiffAt (hU.mem_nhds (hB hy))).of_le (by exact_mod_cast le_top))
    ((hg.contDiffAt (hU.mem_nhds (hB hy))).of_le (by exact_mod_cast le_top))]

/-- **Ascoli's theorem with all derivatives for finite families of maps.** -/
theorem exists_subseq_tendstoNear_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : Type} [Fintype κ] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : ℕ → κ → E → V} {B : ℕ → ℝ} (hf : ∀ j e, ∀ x ∈ U, ContDiffAt ℝ ∞ (f j e) x)
    (hb : ∀ j e k, ∀ x ∈ U, ‖iteratedFDeriv ℝ k (f j e) x‖ ≤ B k) :
    ∃ (φ : ℕ → ℕ) (g : κ → E → V), StrictMono φ ∧ (∀ e, ContDiffOn ℝ ∞ (g e) U) ∧
      ∀ e, ∀ x ∈ U, TendstoNear atTop (fun j => f (φ j) e) (g e) x := by
  classical
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoNear hU hconv
    (f := fun j x e => f j e x)
    (fun j => contDiffOn_pi.2 fun e x hx => (hf j e x hx).contDiffWithinAt)
    fun k => ⟨∑ e : κ, ‖ContinuousLinearMap.single ℝ (fun _ : κ => V) e‖ * B k,
      fun j x hx => by
      set L := fun e => ContinuousLinearMap.single ℝ (fun _ : κ => V) e
      have h : ∀ e, ContDiffAt ℝ k (f j e) x := fun e =>
        (hf j e x hx).of_le (by exact_mod_cast le_top)
      rw [show (fun y e => f j e y) = ∑ e : κ, L e ∘ f j e by
          funext y e
          simp [L, Finset.sum_apply, Pi.single_apply],
        iteratedFDeriv_sum_apply fun e _ => (L e).contDiff.contDiffAt.comp x (h e)]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
      exact ((L e).norm_iteratedFDeriv_comp_left (h e) le_rfl).trans
        (mul_le_mul_of_nonneg_left (hb j e k x hx) (L e).opNorm_nonneg)⟩
  refine ⟨φ, fun e y => g y e, hφ, fun e => contDiffOn_pi.1 hg e, fun e x hx => ?_⟩
  exact (hlim x hx).comp isOpen_univ (contDiff_apply ℝ V e).contDiffOn (mem_univ _)

end Gauge.RadialGauge
