/-
Bounds for critical connections of sums of cylinder functions with bounded coefficients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Combination

/-!
# Bounds for combinations of cylinder functions

The gradients of sums of given cylinder functions with bounded coefficients are tame uniformly in
the coefficients.  So the critical connections are bounded with all derivatives in axial gauges.

## Main results

* `FurtherProofs.InstantonKnot.isBoundedFamily_critical_combination`: the bounds.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Multiples by bounded numbers. -/
theorem isBoundedFamily_smul {ι : Type*} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : ι → E → F} {U : Set E}
    (h : IsBoundedFamily k f U) {c : ι → ℝ} {K : ℝ} (hc : ∀ t, |c t| ≤ K) :
    IsBoundedFamily k (fun t x => c t • f t x) U := by
  obtain ⟨C, hC0, hC⟩ := h.exists_bound
  refine ⟨h.isOpen, fun t => (h.contDiffOn t).const_smul (c t), |K| * C, by positivity,
    fun t l hl x hx => ?_⟩
  rw [show (fun y => c t • f t y) = c t • f t from rfl,
    iteratedFDeriv_const_smul_apply ((h.contDiffAt t hx).of_le (mod_cast le_top)), norm_smul]
  exact mul_le_mul ((hc t).trans (le_abs_self K)) (hC t l hl x hx) (norm_nonneg _) (abs_nonneg K)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {A : BifoldAtlas 3 I M (∅ : Set M)} {U w : Set M} {N : ℕ}
  {s : Set (Patch A)} (hs : ∀ m : M, ∃ a ∈ s, m ∈ a.point '' cube 3 (1 / 2))
  (g : BifoldMetric A) {P : BifoldBundle A} (L : SpinLift P (U \ (∅ ∪ w)))
  (D : Fin N → CylinderDatum A U w) {c : ℕ → Fin N → ℝ} {K : ℝ} (hc : ∀ n j, |c n j| ≤ K)

include hs hc

/-- **Critical connections of combinations are bounded of every order in axial gauges.** -/
theorem isBoundedFamily_critical_combination {B : ℕ → FrameOneForm A}
    (hB : ∀ n, B n ∈ criticalForms g (combination D (c n)) L) {u : ℕ → Patch A → Coord 3 → End3}
    (hu : ∀ n, ∀ a ∈ s, a.IsGauge (B n) (u n a)) (k : ℕ) : ∀ a ∈ s, ∀ r < 1, ∀ μ,
      IsBoundedFamily k (fun n => a.gaugedForm (B n) (u n a) μ) (cube 3 r) ∧
        IsBoundedFamily k (fun n => a.gaugedValue ((combination D (c n)).gradient g L (B n))
          (u n a) μ) (cube 3 r) := by
  have hC : ∀ n, P.IsConnection (B n) := fun n => (hB n).1
  have htame := fun j => isTamePerturbation hs g [(1, D j)]
  have hsum : ∀ k (a : Patch A) l r, (∀ j, IsBoundedFamily k (fun n => a.gaugedValue
      (Perturbation.gradient [(1, D j)] g L (B n)) (u n a) l) (cube 3 r)) →
      IsBoundedFamily k (fun n => a.gaugedValue ((combination D (c n)).gradient g L (B n))
        (u n a) l) (cube 3 r) := fun k a l r h =>
    (IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun j _ =>
      isBoundedFamily_smul (h j) fun n => hc n j).congr fun n x _ => by
        rw [gradient_combination g L D (c n) (hC n), Patch.gaugedValue_sum]
        exact Finset.sum_congr rfl fun j _ => by simp [Patch.gaugedValue, Gauge.RadialGauge.conj]
  refine isBoundedFamily_gaugedForm g hC hu (fun n i y hy μ => congrFun ((hB n).2 i y hy) μ)
    (fun a ha l r hr => hsum 0 a l r fun j => ?_)
    (fun k h1 h2 a ha l r hr => hsum _ a l r fun j =>
      (htame j).gain (fun _ => P) (fun _ => L) B u k hC hu h1 h2 a ha l r hr) k
  exact ((a.isBoundedFamily_star_gauge hr.le fun t => hu t a ha).mul
    ((htame j).bounded (fun _ => P) (fun _ => L) B hC a ha l r hr)).mul
      (a.isBoundedFamily_gauge hr.le fun t => hu t a ha)

end FurtherProofs.InstantonKnot

end
