/-
Compact sets of covectors, and how far a curve with a bounded gradient moves.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Target
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Boxes

The covectors of bounded base point whose sizes lie between `exp (-b)` and `exp b` form a compact
set, and every compact set of non-zero covectors lies in one of them.  A curve with gradient at most
`G` in the cylindrical metric moves from the box of size `b` to that of size `b + G d` at most, over
a distance `d`.

## Main definition

* `KnotContact.Compactness.box b`: the compact sets.

## Main result

* `KnotContact.Compactness.mem_box_of_gradientSize_le`: the values stay in a box.
-/

open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

/-- The covectors with `‖q‖ ≤ b` and `|log ‖p‖| ≤ b`. -/
def box (b : ℝ) : Set Phase :=
  {x | ‖x.1‖ ≤ b ∧ Real.exp (-b) ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ Real.exp b}

theorem box_subset_punctured (b : ℝ) : box b ⊆ punctured := fun _ hx =>
  norm_pos_iff.1 ((Real.exp_pos _).trans_le hx.2.1)

theorem isCompact_box (b : ℝ) : IsCompact (box b) := by
  refine (isCompact_closedBall (0 : Phase) (max b (Real.exp b))).of_isClosed_subset ?_
    fun x hx => ?_
  · exact (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))
  · rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max hx.1 hx.2.2

theorem box_mono {b c : ℝ} (h : b ≤ c) : box b ⊆ box c := fun _ hx =>
  ⟨hx.1.trans h, (Real.exp_le_exp.2 (neg_le_neg h)).trans hx.2.1,
    hx.2.2.trans (Real.exp_le_exp.2 h)⟩

/-- A larger box is a neighbourhood of a box. -/
theorem box_mem_nhds {x : Phase} {b c : ℝ} (hx : x ∈ box b) (h : b < c) : box c ∈ 𝓝 x := by
  filter_upwards [continuous_fst.norm.tendsto x |>.eventually_le_const (hx.1.trans_lt h),
    continuous_snd.norm.tendsto x |>.eventually_const_le
      ((Real.exp_lt_exp.2 (neg_lt_neg h)).trans_le hx.2.1),
    continuous_snd.norm.tendsto x |>.eventually_le_const
      (hx.2.2.trans_lt (Real.exp_lt_exp.2 h))] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem mem_box_iff {x : Phase} {b : ℝ} (hx : x ∈ punctured) :
    x ∈ box b ↔ ‖x.1‖ ≤ b ∧ |Real.log ‖x.2‖| ≤ b := by
  have h0 : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  rw [abs_le, Real.le_log_iff_exp_le h0, Real.log_le_iff_le_exp h0]
  rfl

/-- A compact set of non-zero covectors lies in a box. -/
theorem exists_subset_box {K : Set Phase} (hK : IsCompact K) (hK' : K ⊆ punctured) :
    ∃ b, K ⊆ box b := by
  obtain ⟨a, ha⟩ := (hK.image_of_continuousOn (f := fun x => ‖x.1‖)
    continuous_fst.norm.continuousOn).bddAbove
  obtain ⟨c, hc⟩ := (hK.image_of_continuousOn (f := fun x => |Real.log ‖x.2‖|)
    ((continuous_snd.norm.continuousOn.log fun x hx => norm_ne_zero_iff.2 (hK' hx)).abs)).bddAbove
  exact ⟨max a c, fun x hx => (mem_box_iff (hK' hx)).2
    ⟨(ha (mem_image_of_mem _ hx)).trans (le_max_left _ _),
      (hc (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩⟩

variable {S D : Set ℂ} {u : ℂ → Phase} {G : ℝ}

/-- **How far a curve moves** over a convex set on which its gradient is bounded. -/
theorem norm_sub_le_of_gradientSize_le (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hu' : MapsTo u (D ∩ S) punctured) {s : Set ℂ} (hs : Convex ℝ s) (hsD : s ⊆ D ∩ S)
    (hG : ∀ y ∈ s, gradientSize S u y ≤ G) {y y' : ℂ} (hy : y ∈ s) (hy' : y' ∈ s) :
    ‖(u y').1 - (u y).1‖ ≤ G * ‖y' - y‖ ∧
      |Real.log ‖(u y').2‖ - Real.log ‖(u y).2‖| ≤ G * ‖y' - y‖ := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt u (fderivWithin ℝ u S x) s x := fun x hx =>
    ((((hu x (hsD hx)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_comm S D ▸ inter_mem_nhdsWithin S (hD.mem_nhds (hsD hx).1))).hasFDerivWithinAt).mono
        fun x hx => (hsD hx).2
  have h0 : ∀ x ∈ s, 0 < ‖(u x).2‖ := fun x hx => norm_pos_iff.2 (hu' (hsD hx))
  constructor
  · refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun y => (u y).1)
      (fun x hx => (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasFDerivWithinAt x
        (hd x hx)) (fun x hx => ?_) hy hy'
    exact (le_add_of_nonneg_right (by positivity)).trans (hG x hx)
  · have hp : ∀ x ∈ s, HasFDerivWithinAt (fun y => (u y).2)
        ((ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ u S x)) s x := fun x hx =>
      (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasFDerivWithinAt x (hd x hx)
    have hlog : ∀ x ∈ s, HasFDerivWithinAt (fun y => Real.log ‖(u y).2‖) ((‖(u x).2‖ ^ 2)⁻¹ •
        (innerSL ℝ (u x).2).comp ((ContinuousLinearMap.snd ℝ Space Space).comp
          (fderivWithin ℝ u S x))) s x := fun x hx => by
      have h1 := ((hp x hx).norm_sq.log (pow_ne_zero 2 (h0 x hx).ne')).const_mul (1 / 2 : ℝ)
      have e : ∀ y, Real.log ‖(u y).2‖ = 1 / 2 * Real.log (‖(u y).2‖ ^ 2) := fun y => by
        rw [Real.log_pow]
        push_cast
        ring
      refine HasFDerivWithinAt.congr (h1.congr_fderiv ?_) (fun y _ => e y) (e x)
      ext v
      simp
      ring
    refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hlog (fun x hx => ?_) hy hy'
    refine le_trans ?_ ((le_add_of_nonneg_left (norm_nonneg _)).trans (hG x hx))
    rw [norm_smul, norm_inv, norm_pow, norm_norm]
    refine (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq
      (by rw [innerSL_apply_norm])) (by positivity)).trans_eq ?_
    field_simp [(h0 x hx).ne']

/-- **The values of a curve stay in a box** over a convex set on which its gradient is bounded. -/
theorem mem_box_of_gradientSize_le (hu : ContDiffOn ℝ ∞ u (D ∩ S)) (hD : IsOpen D)
    (hu' : MapsTo u (D ∩ S) punctured) {s : Set ℂ} (hs : Convex ℝ s) (hsD : s ⊆ D ∩ S)
    (hG : ∀ y ∈ s, gradientSize S u y ≤ G) {y y' : ℂ} (hy : y ∈ s) (hy' : y' ∈ s) {b : ℝ}
    (hb : u y ∈ box b) : u y' ∈ box (b + G * ‖y' - y‖) := by
  obtain ⟨h1, h2⟩ := norm_sub_le_of_gradientSize_le hu hD hu' hs hsD hG hy hy'
  rw [mem_box_iff (hu' (hsD hy))] at hb
  exact (mem_box_iff (hu' (hsD hy'))).2
    ⟨(norm_le_norm_add_norm_sub' _ _).trans (add_le_add hb.1 h1),
      by linarith [abs_sub_abs_le_abs_sub (Real.log ‖(u y').2‖) (Real.log ‖(u y).2‖), hb.2]⟩

end KnotContact.Compactness

end
