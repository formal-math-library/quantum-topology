/-
Limits of families with uniformly bounded derivatives.
-/
import Canon.Lemmas.FloerAnalysis.REG.EquationCalculus

/-!
# Limits of derivatives

If the members of a family with uniformly bounded derivatives converge at every point of an open
set, then their derivatives converge as well.

## Main results

* `FloerAnalysis.tendsto_of_forall_tendsto_apply`: operators that converge at every vector.
* `FloerAnalysis.HasUniformDerivBounds.tendsto_fderiv`: limits of derivatives.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace FloerAnalysis

/-- Operators on a finite-dimensional space converge if their values do. -/
theorem tendsto_of_forall_tendsto_apply {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι}
    {A : ι → X →L[ℝ] Y} {B : X →L[ℝ] Y} (h : ∀ u, Tendsto (fun i => A i u) l (𝓝 (B u))) :
    Tendsto A l (𝓝 B) := by
  let e : (X →L[ℝ] Y) ≃L[ℝ] Fin (Module.finrank ℝ X) → Y :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (1 : Y ≃L[ℝ] Y)).trans (ContinuousLinearEquiv.piRing _)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.2 fun i => h _

/-- **Limits of derivatives.**  If the members of a family with uniformly bounded derivatives
converge at every point, then their derivatives converge, too. -/
theorem HasUniformDerivBounds.tendsto_fderiv {ι X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ι → X → Y} {s : Set X} (h : HasUniformDerivBounds ⊤ f s) (hs : IsOpen s) {a : ℕ → ι}
    {j : ι} (hlim : ∀ x ∈ s, Tendsto (fun n => f (a n) x) atTop (𝓝 (f j x))) {x : ℕ → X} {x' : X}
    (hx' : x' ∈ s) (hx : Tendsto x atTop (𝓝 x')) :
    Tendsto (fun n => f (a n) (x n)) atTop (𝓝 (f j x')) ∧
      Tendsto (fun n => fderiv ℝ (f (a n)) (x n)) atTop (𝓝 (fderiv ℝ (f j) x')) := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x' hx'
  obtain ⟨C, hC, hb⟩ := h.exists_bounds_two hs.uniqueDiffOn isOpen_ball (convex_ball x' r) hrs
  have hm := mem_ball_self (x := x') hr
  have hn : ∀ᶠ n in atTop, x n ∈ ball x' r := hx.eventually (isOpen_ball.mem_nhds hm)
  have h0 : Tendsto (fun n => C * ‖x n - x'‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx).const_mul C
  constructor
  · have h1 : Tendsto (fun n => f (a n) (x n) - f (a n) x') atTop (𝓝 0) :=
      squeeze_zero_norm' (hn.mono fun n hn => ((hb (a n) x' hm).2.2.2 _ hn).1) h0
    simpa using h1.add (hlim x' hx')
  have h1 : Tendsto (fun n => fderiv ℝ (f (a n)) (x n) - fderiv ℝ (f (a n)) x') atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n hn => ((hb (a n) x' hm).2.2.2 _ hn).2) h0
  suffices h2 : Tendsto (fun n => fderiv ℝ (f (a n)) x') atTop (𝓝 (fderiv ℝ (f j) x')) by
    simpa using h1.add h2
  refine tendsto_of_forall_tendsto_apply fun u => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  -- Taylor's formula
  have hT {t : ℝ} (ht : 0 < t) (htr : t * ‖u‖ < r) (i : ι) :
      ‖f i (x' + t • u) - f i x' - t • fderiv ℝ (f i) x' u‖ ≤ C * (t * ‖u‖) * (t * ‖u‖) := by
    have h3 : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    have h4 : closedBall x' (t * ‖u‖) ⊆ ball x' r := closedBall_subset_ball htr
    have h5 := (convex_closedBall x' (t * ‖u‖)).norm_image_sub_le_of_norm_fderiv_le'
      (f := f i) (φ := fderiv ℝ (f i) x') (C := C * (t * ‖u‖)) (y := x' + t • u)
      (fun y hy => (hb i y (h4 hy)).1) (fun y hy => ((hb i x' hm).2.2.2 y (h4 hy)).2.trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) hC))
      (mem_closedBall_self (by positivity)) (by simp [h3])
    rwa [add_sub_cancel_left, map_smul, h3] at h5
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨t, ⟨htr, hte⟩, ht⟩ :
      ∃ t : ℝ, (t * ‖u‖ < r ∧ 2 * C * (t * ‖u‖) * ‖u‖ < ε / 2) ∧ 0 < t := by
    have h3 : Tendsto (fun t : ℝ => t * ‖u‖) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_mul_const ‖u‖).tendsto 0)
    have h4 : Tendsto (fun t : ℝ => 2 * C * (t * ‖u‖) * ‖u‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h3.const_mul (2 * C)).mul_const ‖u‖
    exact (((h3.eventually_lt_const hr).and (h4.eventually_lt_const (half_pos hε))).and
      self_mem_nhdsWithin).exists
  have hs' : x' + t • u ∈ s := hrs (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    exact htr)
  have h3 := ((tendsto_iff_norm_sub_tendsto_zero.1 (hlim _ hs')).add
    (tendsto_iff_norm_sub_tendsto_zero.1 (hlim x' hx'))).eventually_lt_const
      (u := t * (ε / 2)) (by simp; positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  refine ⟨N, fun n hn => ?_⟩
  have h4 := hN n hn.le
  have h5 := hT ht htr (a n)
  have h6 := hT ht htr j
  rw [Real.dist_0_eq_abs, abs_norm]
  have h7 : t • (fderiv ℝ (f (a n)) x' u - fderiv ℝ (f j) x' u) =
      (f j (x' + t • u) - f j x' - t • fderiv ℝ (f j) x' u) -
      (f (a n) (x' + t • u) - f (a n) x' - t • fderiv ℝ (f (a n)) x' u) +
      ((f (a n) (x' + t • u) - f j (x' + t • u)) - (f (a n) x' - f j x')) := by
    module
  have h8 := congrArg norm h7
  rw [norm_smul, Real.norm_of_nonneg ht.le] at h8
  have h9 := (h8.trans_le ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
    (norm_sub_le _ _))))
  have h10 : t * ‖fderiv ℝ (f (a n)) x' u - fderiv ℝ (f j) x' u‖ < t * ε := by
    nlinarith
  exact lt_of_mul_lt_mul_left h10 ht.le

end FloerAnalysis
