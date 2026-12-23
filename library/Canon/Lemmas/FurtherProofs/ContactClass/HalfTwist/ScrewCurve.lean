/-
Curves that follow a screw and the rotation about its two strands.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Sign

/-!
# Screw curves

The page of a half-twisted book is a screw between two strands of the binding: in coordinates
`(τ, z)` the angle of the book is that of `e ^ (i τ) (z ^ 2 - 1)`.  The angle grows at unit speed
along the screw field `∂ / ∂τ` and along the rotation about a strand, `z = 1` or `z = -1`, in the
tube `screwCoord`.  A curve that follows a mean of the two fields, and the screw field alone at a
distance from the strands, keeps its latitude, which measures the distances from the strands, and
its height in the tube grows, at most at unit speed.

## Main definitions

* `FurtherProofs.ContactClass.strandRotation`: the rotation about the nearer strand.
* `FurtherProofs.ContactClass.latitude`: the quantity that both fields keep.
* `FurtherProofs.ContactClass.strandHeight`: the height in the tubes of the strands.
* `FurtherProofs.ContactClass.IsScrewCurve`: a curve that follows a mean of the two fields.
* `FurtherProofs.ContactClass.screwCoord`: the tubes of the strands.

## Main results

* `FurtherProofs.ContactClass.IsScrewCurve.latitude_eq`: the latitude is constant.
* `FurtherProofs.ContactClass.IsScrewCurve.strandHeight_sub_mem`: the height grows.
* `FurtherProofs.ContactClass.hasDerivAt_screwCoord`: the rotation of a tube is the rotation
  about the strand.
-/

open Set Function Filter
open scoped Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The rotation about the nearer of the two strands `± 1`, in the coordinates of a screw. -/
def strandRotation (z : ℂ) : ℝ × ℂ :=
  (1 - |z.re|, (Real.sign z.re : ℂ) * (Complex.I * (z ^ 2 - 1) / 2))

/-- The height of the stereographic image of `z` on the sphere: it is `± 1` at `± 1`. -/
def latitude (z : ℂ) : ℝ := 2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1)

/-- On `S` the curve `q` follows a mean of the screw field and the rotation about the strands, and
the screw field alone at the latitudes between `-k` and `k`. -/
def IsScrewCurve (k : ℝ) (q : ℝ → ℝ × ℂ) (S : Set ℝ) : Prop :=
  ∀ u ∈ S, ∃ c ∈ Icc (0 : ℝ) 1, HasDerivAt q ((c, 0) + (1 - c) • strandRotation (q u).2) u ∧
    (|latitude (q u).2| ≤ k → c = 1)

/-- The height of a point of a screw, measured near a strand by the rotation about it. -/
def strandHeight (k : ℝ) (q : ℝ × ℂ) : ℝ :=
  if k < latitude q.2 then q.1 + 2 * (1 + q.2).arg
  else if latitude q.2 < -k then q.1 + 2 * (1 - q.2).arg else q.1

/-- The rotation is symmetric. -/
theorem strandRotation_neg (z : ℂ) :
    strandRotation (-z) = ((strandRotation z).1, -(strandRotation z).2) := by
  simp [strandRotation, Real.sign_neg]

/-- The latitude is antisymmetric. -/
theorem latitude_neg (z : ℂ) : latitude (-z) = -latitude z := by
  simp [latitude, neg_div]

theorem latitude_pos_iff {z : ℂ} : 0 < latitude z ↔ 0 < z.re := by
  rw [latitude, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro h <;> linarith

variable {q : ℝ → ℝ × ℂ} {s t k : ℝ}

/-- Along a screw curve the latitude is constant. -/
theorem IsScrewCurve.latitude_eq (h : IsScrewCurve k q (Icc s t)) {u : ℝ} (hu : u ∈ Icc s t) :
    latitude (q u).2 = latitude (q s).2 := by
  have hd : ∀ u ∈ Icc s t, HasDerivAt (fun u => latitude (q u).2) 0 u := by
    intro u hu
    obtain ⟨c, -, hq, -⟩ := h u hu
    set σ := Real.sign (q u).2.re
    have h1 : HasDerivAt (fun u => (q u).2.re)
        (-((1 - c) * σ * ((q u).2.re * (q u).2.im))) u := by
      refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hq.snd).congr_deriv ?_
      simp [strandRotation, sq, σ]
      ring
    have h2 : HasDerivAt (fun u => (q u).2.im)
        ((1 - c) * σ * (((q u).2.re ^ 2 - (q u).2.im ^ 2 - 1) / 2)) u := by
      refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hq.snd).congr_deriv ?_
      simp [strandRotation, sq, σ]
      ring
    have h3 : (q u).2.re ^ 2 + (q u).2.im ^ 2 + 1 ≠ 0 := by positivity
    refine ((h1.const_mul 2).fun_div (((h1.fun_pow 2).fun_add (h2.fun_pow 2)).add_const 1)
      h3).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    push_cast
    ring
  exact constant_of_has_deriv_right_zero
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (Ico_subset_Icc_self hv)).hasDerivWithinAt) u hu

/-- A function whose slope is between `0` and `1` grows, at most at unit speed. -/
theorem sub_mem_Icc_of_hasDerivAt {f : ℝ → ℝ}
    (h : ∀ u ∈ Icc s t, ∃ c ∈ Icc (0 : ℝ) 1, HasDerivAt f c u) {u v : ℝ} (hu : u ∈ Icc s t)
    (hv : v ∈ Icc s t) (huv : u ≤ v) : f v - f u ∈ Icc 0 (v - u) := by
  choose! c hc hf using h
  have hint : ∀ {u}, u ∈ interior (Icc s t) → u ∈ Icc s t := fun h => interior_subset h
  have h1 : MonotoneOn f (Icc s t) := monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (hint hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by rw [(hf u (hint hu)).deriv]; exact (hc u (hint hu)).1
  have h2 : ∀ u ∈ Icc s t, HasDerivAt (fun u => u - f u) (1 - c u) u := fun u hu =>
    (hasDerivAt_id u).sub (hf u hu)
  have h3 : MonotoneOn (fun u => u - f u) (Icc s t) := monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun u hu => (h2 u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h2 u (hint hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by rw [(h2 u (hint hu)).deriv]; linarith [(hc u (hint hu)).2]
  have h4 := h1 hu hv huv
  have h5 := h3 hu hv huv
  simp only at h5
  exact ⟨by linarith, by linarith⟩

/-- Along a screw curve the height near the strand `1` grows. -/
theorem IsScrewCurve.exists_hasDerivAt {S : Set ℝ} (h : IsScrewCurve k q S) {u : ℝ} (hu : u ∈ S)
    (hx : 0 < (q u).2.re) :
    ∃ c ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => (q u).1 + 2 * (1 + (q u).2).arg) c u := by
  obtain ⟨c, hc, hq, -⟩ := h u hu
  refine ⟨c, hc, ?_⟩
  have h1 : HasDerivAt (fun u => (q u).1) (c + (1 - c) * (1 - (q u).2.re)) u := by
    refine HasDerivAt.congr_deriv hq.fst ?_
    simp [strandRotation, abs_of_pos hx]
  have h2 : HasDerivAt (fun u => 1 + (q u).2)
      (((1 - c : ℝ) : ℂ) * (Complex.I * ((q u).2 ^ 2 - 1) / 2)) u := by
    refine HasDerivAt.congr_deriv (hq.snd.const_add 1) ?_
    simp [strandRotation, Real.sign_of_pos hx]
  have hs : 1 + (q u).2 ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.add_re, Complex.one_re]
    linarith)
  have h3 : HasDerivAt (fun u => (1 + (q u).2).arg) ((1 - c) * (((q u).2.re - 1) / 2)) u := by
    rw [show (fun u => (1 + (q u).2).arg) = Complex.imCLM ∘ fun u => Complex.log (1 + (q u).2) from
      funext fun u => (Complex.log_im _).symm]
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (h2.clog_real hs)).congr_deriv ?_
    have h4 : ((1 - c : ℝ) : ℂ) * (Complex.I * ((q u).2 ^ 2 - 1) / 2) / (1 + (q u).2) =
        ((1 - c : ℝ) : ℂ) * (Complex.I * ((q u).2 - 1) / 2) := by
      rw [div_eq_iff (Complex.slitPlane_ne_zero hs)]
      ring
    rw [Complex.imCLM_apply, h4, Complex.im_ofReal_mul]
    simp
  refine (h1.fun_add (h3.const_mul 2)).congr_deriv ?_
  ring

/-- The mirror image of a screw curve is a screw curve. -/
theorem IsScrewCurve.neg {S : Set ℝ} (h : IsScrewCurve k q S) :
    IsScrewCurve k (fun u => ((q u).1, -(q u).2)) S := by
  intro u hu
  obtain ⟨c, hc, hq, hc1⟩ := h u hu
  refine ⟨c, hc, ?_, by simpa only [latitude_neg, abs_neg] using hc1⟩
  set ξ := (c, 0) + (1 - c) • strandRotation (q u).2 with hξ
  have h1 : HasDerivAt (fun u => (q u).1) ξ.1 u := HasDerivAt.congr_deriv hq.fst (by simp)
  have h2 : HasDerivAt (fun u => (q u).2) ξ.2 u := HasDerivAt.congr_deriv hq.snd (by simp)
  have h3 : HasDerivAt (fun u => ((q u).1, -(q u).2)) (ξ.1, -ξ.2) u := h1.prodMk h2.fun_neg
  refine h3.congr_deriv ?_
  rw [hξ]
  simp [strandRotation_neg]

/-- **A screw curve climbs**, at most at unit speed. -/
theorem IsScrewCurve.strandHeight_sub_mem (hk : 0 ≤ k) (h : IsScrewCurve k q (Icc s t)) {u v : ℝ}
    (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) (huv : u ≤ v) :
    strandHeight k (q v) - strandHeight k (q u) ∈ Icc 0 (v - u) := by
  have hlat := fun u hu => h.latitude_eq (u := u) hu
  unfold strandHeight
  rw [hlat u hu, hlat v hv]
  split_ifs with h1 h2
  · refine sub_mem_Icc_of_hasDerivAt (f := fun u => (q u).1 + 2 * (1 + (q u).2).arg)
      (fun u hu => h.exists_hasDerivAt hu ?_) hu hv huv
    rw [← latitude_pos_iff, hlat u hu]
    exact hk.trans_lt h1
  · refine sub_mem_Icc_of_hasDerivAt (f := fun u => (q u).1 + 2 * (1 - (q u).2).arg)
      (fun u hu => ?_) hu hv huv
    have := h.neg.exists_hasDerivAt hu (by
      rw [← latitude_pos_iff, latitude_neg, hlat u hu]
      linarith)
    simpa only [← sub_eq_add_neg] using this
  · refine sub_mem_Icc_of_hasDerivAt (f := fun u => (q u).1) (fun u hu => ?_) hu hv huv
    obtain ⟨c, hc, hq, hc1⟩ := h u hu
    have : c = 1 := hc1 (by
      rw [hlat u hu, abs_le]
      exact ⟨not_lt.1 h2, not_lt.1 h1⟩)
    refine ⟨c, hc, HasDerivAt.congr_deriv hq.fst ?_⟩
    simp [this]

/-- At the latitudes of the screw field a screw curve climbs at unit speed. -/
theorem IsScrewCurve.eq_add_of_abs_latitude_le (h : IsScrewCurve k q (Icc s t))
    (hk : |latitude (q s).2| ≤ k) {u : ℝ} (hu : u ∈ Icc s t) :
    q u = ((q s).1 + (u - s), (q s).2) := by
  have hd : ∀ u ∈ Icc s t, HasDerivAt (fun u => q u - (u, 0)) 0 u := by
    intro u hu
    obtain ⟨c, hc, hq, hc1⟩ := h u hu
    have : c = 1 := hc1 (by rwa [h.latitude_eq hu])
    have h1 : HasDerivAt (fun u : ℝ => (u, (0 : ℂ))) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u 0)
    refine (hq.fun_sub h1).congr_deriv ?_
    simp [this]
  have hc := constant_of_has_deriv_right_zero
    (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (Ico_subset_Icc_self hv)).hasDerivWithinAt) u hu
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  refine Prod.ext ?_ ?_
  · simp
    ring
  · simp

/-- Near a strand the argument is small. -/
theorem abs_arg_le_of_lt_latitude (hk : 0 ≤ k) {z : ℂ} (h : k < latitude z) :
    |(1 + z).arg| ≤ π / 2 * √(1 - k) := by
  have hz : 0 < z.re := latitude_pos_iff.1 (hk.trans_lt h)
  have hw : 0 < (1 + z).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have hw0 : 0 < ‖1 + z‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hw
  have hp := Real.pi_pos
  -- the sine of the argument
  have h1 : (1 + z).im / ‖1 + z‖ = Real.sin (1 + z).arg := by
    rw [Complex.arg_of_re_nonneg hw.le]
    have := Complex.abs_im_div_norm_le_one (1 + z)
    rw [Real.sin_arcsin (abs_le.1 this).1 (abs_le.1 this).2]
  have h2 := Real.mul_abs_le_abs_sin (Complex.abs_arg_le_pi_div_two_iff.2 hw.le)
  rw [← h1] at h2
  have h3 : |(1 + z).im / ‖1 + z‖| ≤ √(1 - k) := by
    refine Real.abs_le_sqrt ?_
    rw [div_pow, div_le_iff₀ (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h4 : k * (z.re ^ 2 + z.im ^ 2 + 1) < 2 * z.re := by
      rwa [latitude, lt_div_iff₀ (by positivity)] at h
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith [sq_nonneg (z.re - 1), sq_nonneg z.im]
  calc |(1 + z).arg| = π / 2 * (2 / π * |(1 + z).arg|) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)

/-- The height of a point near a strand is nearly the time. -/
theorem abs_strandHeight_sub_le (hk : 0 ≤ k) (q : ℝ × ℂ) :
    |strandHeight k q - q.1| ≤ π * √(1 - k) := by
  have hp := Real.pi_pos
  unfold strandHeight
  split_ifs with h1 h2
  · rw [add_sub_cancel_left, abs_mul, abs_two]
    linarith [abs_arg_le_of_lt_latitude hk h1]
  · rw [add_sub_cancel_left, abs_mul, abs_two, sub_eq_add_neg]
    linarith [abs_arg_le_of_lt_latitude hk (z := -q.2) (by rw [latitude_neg]; linarith)]
  · rw [sub_self, abs_zero]
    positivity

/-- Points of high latitude are near the strands. -/
theorem norm_sq_sub_one_le (hk : 15 / 17 ≤ k) {z : ℂ} (h : k ≤ |latitude z|) :
    ‖z ^ 2 - 1‖ ≤ 16 / 9 := by
  set n := z.re ^ 2 + z.im ^ 2 + 1 with hn
  have hn0 : 0 < n := by positivity
  have h1 : 15 / 17 * n ≤ 2 * |z.re| := by
    have h2 := hk.trans h
    rwa [latitude, abs_div, abs_of_pos hn0, le_div_iff₀ hn0, abs_mul, abs_two] at h2
  have h2 : (15 / 17 * n) ^ 2 ≤ 4 * z.re ^ 2 := by
    rw [← sq_abs z.re]
    nlinarith [abs_nonneg z.re]
  have h3 : n ≤ 34 / 9 := by
    by_contra! h3
    nlinarith [sq_nonneg z.im, mul_pos (sub_pos.2 h3) (sub_pos.2 h3)]
  have h4 : ‖z ^ 2 - 1‖ ^ 2 = n ^ 2 - 4 * z.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hn]
    simp only [sq, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.sub_im, Complex.mul_im,
      Complex.one_im]
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  rw [h4]
  nlinarith

/-- A screw curve does not leave the neighbourhood of the segment between the strands. -/
theorem IsScrewCurve.norm_sq_sub_one_le (hk : 15 / 17 ≤ k) (h : IsScrewCurve k q (Icc s t))
    {u v : ℝ} (hu : u ∈ Icc s t) (hv : v ∈ Icc s t) :
    ‖(q u).2 ^ 2 - 1‖ ≤ max ‖(q v).2 ^ 2 - 1‖ (16 / 9) := by
  rcases le_total |latitude (q s).2| k with h1 | h1
  · rw [h.eq_add_of_abs_latitude_le h1 hu, h.eq_add_of_abs_latitude_le h1 hv]
    exact le_max_left _ _
  · rw [← h.latitude_eq hu] at h1
    exact (FurtherProofs.ContactClass.norm_sq_sub_one_le hk h1).trans (le_max_right _ _)

/-- The point of the plane of a screw with the coordinate `ξ` at the strand `1`. -/
def strandPoint (ξ : ℂ) : ℂ := (1 + ξ) / (1 - ξ)

/-- The point of a screw with the height `v` and the disc coordinate `w` at the strand `e = ± 1`. -/
def screwCoord (e : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + 2 * (1 - Complex.exp (-(p.1 * Complex.I)) * p.2).arg,
    e * strandPoint (Complex.exp (-(p.1 * Complex.I)) * p.2))

/-- The real part of a point of the plane of a screw. -/
theorem re_strandPoint (ξ : ℂ) : (strandPoint ξ).re = (1 - ‖ξ‖ ^ 2) / ‖1 - ξ‖ ^ 2 := by
  rw [strandPoint, Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq ξ, Complex.normSq_apply]
  congr 1
  simp
  ring

/-- The latitude depends on the distance from the strand. -/
theorem latitude_strandPoint {ξ : ℂ} (h : ξ ≠ 1) :
    latitude (strandPoint ξ) = (1 - ‖ξ‖ ^ 2) / (1 + ‖ξ‖ ^ 2) := by
  have h1 : ‖1 - ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 h.symm))
  have h2 : (strandPoint ξ).re ^ 2 + (strandPoint ξ).im ^ 2 = ‖1 + ξ‖ ^ 2 / ‖1 - ξ‖ ^ 2 := by
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, strandPoint, norm_div, div_pow]
  have h3 : ‖1 + ξ‖ ^ 2 + ‖1 - ξ‖ ^ 2 = 2 * (1 + ‖ξ‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  rw [latitude, h2, re_strandPoint, div_add_one h1, h3, ← mul_div_assoc,
    div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ two_ne_zero]

/-- A point next to the strand is on its side. -/
theorem re_strandPoint_pos {ξ : ℂ} (h : ‖ξ‖ < 1) : 0 < (strandPoint ξ).re := by
  rw [re_strandPoint]
  refine div_pos (by nlinarith [norm_nonneg ξ]) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2)
  rintro rfl
  simp at h

/-- **The rotation of a tube** of a strand is the rotation about the strand. -/
theorem hasDerivAt_screwCoord {e : ℝ} (he : e = 1 ∨ e = -1) (v : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun u : ℝ => screwCoord e (v, Complex.exp (u * Complex.I) * w))
      (strandRotation (screwCoord e (v, w)).2) 0 := by
  set ξ := Complex.exp (-(v * Complex.I)) * w with hξ
  have hn : ‖ξ‖ < 1 := by
    rwa [hξ, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs : 1 - ξ ∈ Complex.slitPlane := Or.inl (by
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.1 (Complex.abs_re_le_norm ξ)).2])
  have h0 : 1 - ξ ≠ 0 := Complex.slitPlane_ne_zero hs
  have he1 : ∀ u : ℝ, Complex.exp (-(v * Complex.I)) * (Complex.exp (u * Complex.I) * w) =
      Complex.exp (u * Complex.I) * ξ := fun u => by rw [hξ]; ring
  have h1 : HasDerivAt (fun u : ℝ => Complex.exp (u * Complex.I) * ξ) (Complex.I * ξ) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.mul_const ξ
    simpa using this
  have h2 : HasDerivAt (fun u : ℝ => 1 - Complex.exp (u * Complex.I) * ξ) (-(Complex.I * ξ)) 0 :=
    h1.const_sub 1
  have hz : strandPoint ξ - 1 = 2 * ξ / (1 - ξ) := by
    rw [strandPoint]
    field_simp
    ring
  have hx := re_strandPoint_pos hn
  have h3 : HasDerivAt (fun u : ℝ => v + 2 * (1 - Complex.exp (u * Complex.I) * ξ).arg)
      (1 - (strandPoint ξ).re) 0 := by
    have h4 := (h2.clog_real (by simpa using hs))
    rw [show (fun u : ℝ => v + 2 * (1 - Complex.exp (u * Complex.I) * ξ).arg) = fun u : ℝ =>
      v + 2 * Complex.imCLM (Complex.log (1 - Complex.exp (u * Complex.I) * ξ)) from
        funext fun u => by rw [Complex.imCLM_apply, Complex.log_im]]
    refine (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h4).const_mul 2).const_add
      v).congr_deriv ?_
    have h5 : -(Complex.I * ξ) / (1 - Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * ξ) =
        -(Complex.I * (strandPoint ξ - 1) / 2) := by
      rw [hz]
      simp
      field_simp
    rw [h5]
    simp
    ring
  have h6 : HasDerivAt (fun u : ℝ => strandPoint (Complex.exp (u * Complex.I) * ξ))
      (Complex.I * (strandPoint ξ ^ 2 - 1) / 2) 0 := by
    refine ((h1.const_add 1).fun_div h2 (by simpa using h0)).congr_deriv ?_
    simp only [strandPoint, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    field_simp
    ring
  have h7 : HasDerivAt (fun u : ℝ => screwCoord e (v, Complex.exp (u * Complex.I) * w))
      (1 - (strandPoint ξ).re, e * (Complex.I * (strandPoint ξ ^ 2 - 1) / 2)) 0 := by
    simp only [screwCoord, he1]
    exact h3.prodMk (h6.const_mul (e : ℂ))
  refine h7.congr_deriv ?_
  have he2 : (screwCoord e (v, w)).2 = e * strandPoint ξ := rfl
  rw [he2, strandRotation, Complex.re_ofReal_mul]
  rcases he with rfl | rfl
  · simp [abs_of_pos hx, Real.sign_of_pos hx]
  · simp [abs_of_pos hx, Real.sign_of_pos hx, Real.sign_neg]

/-- The latitude of a point near a strand in terms of its disc coordinate. -/
theorem latitude_screwCoord {e : ℝ} (he : e = 1 ∨ e = -1) (v : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    latitude (screwCoord e (v, w)).2 = e * ((1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) := by
  have hn : ‖Complex.exp (-(v * Complex.I)) * w‖ = ‖w‖ := by
    rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : Complex.exp (-(v * Complex.I)) * w ≠ 1 := fun h => by
    rw [h, norm_one] at hn
    exact hw.ne hn.symm
  have h2 := latitude_strandPoint h1
  rw [hn] at h2
  rw [← h2]
  rcases he with rfl | rfl
  · simp [screwCoord]
  · simp [screwCoord, latitude_neg]

/-- The height of a point near a strand is its height in the tube. -/
theorem strandHeight_screwCoord {e : ℝ} (he : e = 1 ∨ e = -1) (hk : 0 ≤ k) (v : ℝ) {w : ℂ}
    (hw : ‖w‖ < 1) (h : k < (1 - ‖w‖ ^ 2) / (1 + ‖w‖ ^ 2)) :
    strandHeight k (screwCoord e (v, w)) = v := by
  have hlat := latitude_screwCoord he v hw
  set ξ := Complex.exp (-(v * Complex.I)) * w with hξ
  have hn : ‖ξ‖ < 1 := by
    rwa [hξ, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hre : 0 < (1 - ξ).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [(abs_le.1 (Complex.abs_re_le_norm ξ)).2]
  have h0 : 1 - ξ ≠ 0 := fun h0 => by simp [h0] at hre
  have harg : (1 + strandPoint ξ).arg = -(1 - ξ).arg := by
    have h1 : 1 + strandPoint ξ = (2 : ℝ) * (1 - ξ)⁻¹ := by
      rw [strandPoint]
      push_cast
      field_simp
      ring
    rw [h1, Complex.arg_real_mul _ two_pos, Complex.arg_inv, if_neg]
    intro h2
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    rw [h2, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  have he2 : screwCoord e (v, w) = (v + 2 * (1 - ξ).arg, e * strandPoint ξ) := rfl
  rcases he with rfl | rfl
  · rw [one_mul] at hlat
    rw [strandHeight, if_pos (hlat ▸ h), he2]
    simp [harg]
  · rw [strandHeight, if_neg, if_pos, he2]
    · simp [harg]
    · rw [hlat]
      linarith
    · rw [hlat]
      linarith

end FurtherProofs.ContactClass
