/-
Continuous angles of functions with values in the plane.
-/
import Canon.Kuperberg.FramedDiagram
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Continuous angles

A function without zeros on a simply connected open set of the plane has a continuous angle. Two
continuous angles of one function on a connected set differ by an integer.

## Main definitions

* `IsAngleOn f a S`: on the set `S` the function `a` is a continuous angle of `f`, in full turns.

## Main results

* `exists_isAngleOn`: a continuous angle exists on a simply connected open set.
* `IsAngleOn.exists_int`: two continuous angles differ by an integer.
-/

open Set Filter Kuperberg
open scoped Topology Real

namespace FurtherProofs.KuperbergFramed

/-- The angles of a complex number. -/
theorem isAngle_iff {w : ℂ} {a : ℝ} :
    IsAngle w.re w.im a ↔ ∃ r : ℝ, 0 < r ∧ w = r * Complex.exp ((2 * π * a : ℝ) * Complex.I) := by
  have hcs := Real.cos_sq_add_sin_sq (2 * π * a)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨_, h2, Complex.ext ?_ ?_⟩
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      linear_combination (-w.re) * hcs + Real.sin (2 * π * a) * h1
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      linear_combination (-w.im) * hcs - Real.cos (2 * π * a) * h1
  · rintro ⟨r, hr, rfl⟩
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im]
    refine ⟨by ring, ?_⟩
    have h : r * Real.cos (2 * π * a) * Real.cos (2 * π * a) +
        r * Real.sin (2 * π * a) * Real.sin (2 * π * a) = r := by linear_combination r * hcs
    rwa [h]

/-- A number with an angle is not zero. -/
theorem ne_zero_of_isAngle {w : ℂ} {a : ℝ} (h : IsAngle w.re w.im a) : w ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := isAngle_iff.1 h
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)

/-- The angles of a product. -/
theorem isAngle_complex_mul {v w : ℂ} {a b : ℝ} (hv : IsAngle v.re v.im a)
    (hw : IsAngle w.re w.im b) : IsAngle (v * w).re (v * w).im (a + b) := by
  obtain ⟨r, hr, rfl⟩ := isAngle_iff.1 hv
  obtain ⟨s, hs, rfl⟩ := isAngle_iff.1 hw
  refine isAngle_iff.2 ⟨r * s, mul_pos hr hs, ?_⟩
  have e : ((2 * π * (a + b) : ℝ) : ℂ) * Complex.I =
      (2 * π * a : ℝ) * Complex.I + (2 * π * b : ℝ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.exp_add]
  push_cast
  ring

/-- The argument is an angle. -/
theorem isAngle_arg_div {w : ℂ} (hw : w ≠ 0) : IsAngle w.re w.im (w.arg / (2 * π)) := by
  refine isAngle_iff.2 ⟨‖w‖, norm_pos_iff.2 hw, ?_⟩
  rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Complex.norm_mul_exp_arg_mul_I]

/-- Two angles of one number differ by an integer. -/
theorem exists_int_of_isAngle {w : ℂ} {a b : ℝ} (ha : IsAngle w.re w.im a)
    (hb : IsAngle w.re w.im b) : ∃ n : ℤ, b = a + n := by
  obtain ⟨r, hr, hw⟩ := isAngle_iff.1 ha
  obtain ⟨s, hs, hw'⟩ := isAngle_iff.1 hb
  have hrs : r = s := by
    have h := congrArg norm (hw.symm.trans hw')
    rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hs.le] at h
  subst hrs
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (hw'.symm.trans hw))
  refine ⟨n, ?_⟩
  have h2 : ((2 * π * b : ℝ) : ℂ) = (2 * π * (a + n) : ℝ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
    push_cast
    ring
  exact mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (Complex.ofReal_injective h2)

/-- An integer may be added to an angle. -/
theorem isAngle_add_int {w : ℂ} {a : ℝ} (ha : IsAngle w.re w.im a) (n : ℤ) :
    IsAngle w.re w.im (a + n) := by
  obtain ⟨r, hr, hw⟩ := isAngle_iff.1 ha
  refine isAngle_iff.2 ⟨r, hr, hw.trans (congrArg ((r : ℂ) * ·)
    (Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩))⟩
  push_cast
  ring

/-- On the set `S` the function `a` is a continuous angle of the function `f`, in full turns. -/
structure IsAngleOn {X : Type*} [TopologicalSpace X] (f : X → ℂ) (a : X → ℝ) (S : Set X) :
    Prop where
  continuousOn : ContinuousOn a S
  isAngle : ∀ x ∈ S, IsAngle (f x).re (f x).im (a x)

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f f' : X → ℂ} {a b : X → ℝ}
  {S T : Set X}

namespace IsAngleOn

/-- A continuous angle on a smaller set. -/
theorem mono (h : IsAngleOn f a S) (hT : T ⊆ S) : IsAngleOn f a T :=
  ⟨h.continuousOn.mono hT, fun x hx => h.isAngle x (hT hx)⟩

/-- A continuous angle along a continuous map. -/
theorem comp (h : IsAngleOn f a S) {φ : Y → X} {U : Set Y} (hφ : ContinuousOn φ U)
    (hU : MapsTo φ U S) : IsAngleOn (fun y => f (φ y)) (fun y => a (φ y)) U :=
  ⟨h.continuousOn.comp hφ hU, fun _ hy => h.isAngle _ (hU hy)⟩

/-- The angle of a positive multiple. -/
theorem of_pos (h : IsAngleOn f a S) (hf : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ f' x = r * f x) :
    IsAngleOn f' a S := by
  refine ⟨h.continuousOn, fun x hx => ?_⟩
  obtain ⟨r, hr, e⟩ := hf x hx
  obtain ⟨s, hs, e'⟩ := isAngle_iff.1 (h.isAngle x hx)
  refine isAngle_iff.2 ⟨r * s, mul_pos hr hs, ?_⟩
  rw [e, e']
  push_cast
  ring

/-- The angle of an equal function. -/
theorem congr (h : IsAngleOn f a S) (hf : ∀ x ∈ S, f' x = f x) : IsAngleOn f' a S :=
  h.of_pos fun x hx => ⟨1, one_pos, by rw [hf x hx, Complex.ofReal_one, one_mul]⟩

/-- The angle of a product. -/
theorem mul (h : IsAngleOn f a S) (h' : IsAngleOn f' b S) :
    IsAngleOn (fun x => f x * f' x) (fun x => a x + b x) S :=
  ⟨h.continuousOn.add h'.continuousOn, fun x hx =>
    isAngle_complex_mul (h.isAngle x hx) (h'.isAngle x hx)⟩

/-- An integer may be added to a continuous angle. -/
theorem add_int (h : IsAngleOn f a S) (n : ℤ) : IsAngleOn f (fun x => a x + n) S :=
  ⟨h.continuousOn.add continuousOn_const, fun x hx => isAngle_add_int (h.isAngle x hx) n⟩

/-- **Two continuous angles of one function on a connected set differ by an integer.** -/
theorem exists_int (h : IsAngleOn f a S) (h' : IsAngleOn f b S) (hS : IsPreconnected S) :
    ∃ n : ℤ, ∀ x ∈ S, b x = a x + n := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  choose! n hn using fun x (hx : x ∈ S) => exists_int_of_isAngle (h.isAngle x hx) (h'.isAngle x hx)
  have hc : ContinuousOn n S := by
    have h1 : ContinuousOn (fun x => (n x : ℝ)) S :=
      (h'.continuousOn.sub h.continuousOn).congr fun x hx => by
        show (n x : ℝ) = b x - a x
        rw [hn x hx, add_sub_cancel_left]
    exact Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2 h1
  exact ⟨n x₀, fun x hx => by rw [hn x hx, hS.constant hc hx hx₀]⟩

end IsAngleOn

/-- The argument is a continuous angle of a function which avoids the negative axis. -/
theorem isAngleOn_arg (hf : ContinuousOn f S) (h : ∀ x ∈ S, f x ∈ Complex.slitPlane) :
    IsAngleOn f (fun x => (f x).arg / (2 * π)) S :=
  ⟨ContinuousOn.div_const (fun x hx => ((Complex.continuousAt_arg (h x hx)).comp_continuousWithinAt
    (hf x hx))) _, fun x hx => isAngle_arg_div (Complex.slitPlane_ne_zero (h x hx))⟩

/-- **A function without zeros on a simply connected open set has a continuous angle.** -/
theorem exists_isAngleOn [LocallyPathConnectedSpace X] (hS : IsSimplyConnected S) (hSo : IsOpen S)
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) : ∃ a, IsAngleOn f a S := by
  obtain ⟨g, hg, hgf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hS hSo hf fun ⟨x, hx, e⟩ =>
    h0 x hx e
  refine ⟨fun x => (g x).im / (2 * π), (Complex.continuous_im.comp_continuousOn hg).div_const _,
    fun x hx => isAngle_iff.2 ⟨Real.exp (g x).re, Real.exp_pos _, ?_⟩⟩
  rw [← hgf hx, Function.comp_apply, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0),
    Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

end

/-- A set which is star-shaped is simply connected. -/
theorem isSimplyConnected_of_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} {x : E}
    (h : StarConvex ℝ x S) (hne : S.Nonempty) : IsSimplyConnected S := by
  have := h.contractibleSpace hne
  exact (inferInstance : SimplyConnectedSpace S)

end FurtherProofs.KuperbergFramed
