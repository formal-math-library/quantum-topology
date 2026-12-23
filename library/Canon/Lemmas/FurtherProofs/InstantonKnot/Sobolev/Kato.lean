/-
The length of a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Kato

/-!
# The inequality of Kato

The length of a smooth section changes at most as fast as the section, for every connection which
preserves lengths.  It need not be smooth, but it is a limit of smooth functions which change at
most as fast.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.abs_frameDeriv_norm_sq_le`: the change of the
  length.
* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.exists_seq_tendsto_norm`: the functions.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle.IsSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {w : M → V}

/-- The square of the length of a smooth section is smooth. -/
theorem contMDiff_norm_sq (hw : F.IsSmooth w) : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using hw.contMDiff_inner hw

/-- The square of the length changes at most as fast as the section in its own direction. -/
theorem abs_frameDeriv_norm_sq_le (hw : F.IsSmooth w) {g : Fin n → M → ℝ}
    (hg : ∀ i x, |⟪w x, F.deriv i w x⟫| ≤ ‖w x‖ * |g i x|) (i : Fin n) (x : M) :
    |frameDeriv T.frame i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x| := by
  have h := frameDeriv_inner (i := i) (hw.isDiffAt x) (hw.isDiffAt x)
  simp only [real_inner_self_eq_norm_sq] at h
  rw [h, real_inner_comm, ← two_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg i x) two_pos.le

/-- **The inequality of Kato**: the length of a smooth section is a limit of smooth functions which
change at most as fast as the length. -/
theorem exists_seq_tendsto_norm (hw : F.IsSmooth w) {g : Fin n → M → ℝ}
    (hg : ∀ i x, |⟪w x, F.deriv i w x⟫| ≤ ‖w x‖ * |g i x|) :
    ∃ f : ℕ → M → ℝ, (∀ m, ContMDiff I 𝓘(ℝ) ∞ (f m)) ∧ (∀ m x, |f m x| ≤ ‖w x‖) ∧
      (∀ m i x, |frameDeriv T.frame i (f m) x| ≤ |g i x|) ∧
      ∀ x, Tendsto (fun m => f m x) atTop (𝓝 ‖w x‖) :=
  PropertyP.exists_seq_tendsto_norm_of_sq hw.contMDiff_norm_sq (hw.abs_frameDeriv_norm_sq_le hg)

end FurtherProofs.InstantonKnot.MetricBundle.IsSmooth
