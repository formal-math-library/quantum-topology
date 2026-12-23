/-
The Maslov index of a pair of caps in the symmetric square of the plane.
-/
import Canon.Lemmas.HeegaardFloer.VietaCap

/-!
# Two caps in the symmetric square of the plane

In `ℂ²`, the symmetric square of the plane by the sum and the product of a pair, take the lines
`Im w = 1 / 2` and `Im w = 11 / 2` as the first family of curves, and the unit circle without
the point `-i` and its translate by `10 + 5i` as the second.  Each line cuts a cap off its
circle, with the corner angles `π / 3` on the left and `2π / 3` on the right.  The two tori
meet in the four unordered pairs of a corner of the first cap and a corner of the second.

At such a pair the corner angle is the sum of the angles at its two points, so that it takes
the values `2π / 3`, `π` and `4π / 3`: in the Maslov index of a disk between two of these pairs
the corner angles do not cancel, and both points contribute to them.  A disk whose two points
sweep the two caps at the same time has Maslov index two; a disk that moves one point only has
Maslov index one.

## Main results

* `HeegaardFloer.DoubleCap.isTorusAngle_capCircles`: an angle function of the torus of the two
  circles.
* `HeegaardFloer.DoubleCap.isCornerAngle_iff`: the corner angle at a pair of corners is the sum
  of the two angles.
* `HeegaardFloer.DoubleCap.hasMaslovIndex_iff_of_isWhitneyDisk`: the Maslov index of every
  Whitney disk between two pairs of corners.
* `HeegaardFloer.DoubleCap.hasMaslovIndex_iff_two_of_isWhitneyDisk`: from the two left corners
  to the two right corners it is two.
* `HeegaardFloer.DoubleCap.isWhitneyDisk_doubleCapDisk`: a disk that sweeps both caps.
-/

noncomputable section

namespace HeegaardFloer
namespace DoubleCap

open scoped Real
open Complex Metric PlaneModel VietaModel

/-- The centre `10 + 5i` of the second circle. -/
def centre : ℂ :=
  10 + 5 * I

/-- The centre `centre` of the second circle has real part `10`. -/
theorem re_centre : centre.re = 10 := by
  simp [centre]

/-- The centre `centre` of the second circle has imaginary part `5`. -/
theorem im_centre : centre.im = 5 := by
  simp [centre]

/-- The lines `Im w = 1 / 2` and `Im w = 11 / 2`. -/
abbrev capLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 1 / 2}, {w : ℂ | w.im = 11 / 2}]

/-- The unit circle without the point `-i` and its translate by `10 + 5i`. -/
abbrev capCircles : Fin 2 → Set ℂ :=
  ![{w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}, {w : ℂ | ‖w - centre‖ = 1 ∧ w - centre ≠ -I}]

/-- A pair of points on the two lines. -/
theorem forall_mem_capLines_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ capLines k) ↔ (P 0).im = 1 / 2 ∧ (P 1).im = 11 / 2 := by
  simp [Fin.forall_fin_two]

/-- A pair of points on the two circles. -/
theorem forall_mem_capCircles_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ capCircles k) ↔ P 0 ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} ∧
      P 1 - centre ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  simp [Fin.forall_fin_two]

/-! ### The torus of the two circles -/

/-- The tangent vectors of the translate of the punctured unit circle at its point `p` are the
real multiples of `i (p - centre)`. -/
theorem isTangentVector_translate_iff {p : ℂ} (hp : p - centre ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I})
    {τ : ℂ} :
    IsTangentVector {w : ℂ | ‖w - centre‖ = 1 ∧ w - centre ≠ -I} p τ ↔
      ∃ r : ℝ, τ = r * (I * (p - centre)) := by
  rw [← isTangentVector_puncturedCircle_iff hp τ, isTangentVector_plane_iff,
    isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, h0, hγ, hc, hd⟩
    exact ⟨fun t => γ t - centre, by simp only [h0], fun t => hγ t,
      hc.sub continuousAt_const, hd.sub_const centre⟩
  · rintro ⟨γ, h0, hγ, hc, hd⟩
    refine ⟨fun t => γ t + centre, by simp only [h0, sub_add_cancel], fun t => ?_,
      hc.add continuousAt_const, hd.add_const centre⟩
    have h := hγ t
    change ‖γ t + centre - centre‖ = 1 ∧ γ t + centre - centre ≠ -I
    rw [add_sub_cancel_right]
    exact h

/-- The point on the second circle lies to the right of the point on the first. -/
theorem re_sub_pos {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ capCircles k) : 0 < (P 1 - P 0).re := by
  obtain ⟨⟨h0, -⟩, h1, -⟩ := forall_mem_capCircles_iff.1 hP
  have h2 : (P 0).re ≤ 1 := (Complex.re_le_norm _).trans h0.le
  have h3 : |(P 1 - centre).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h1.le
  have h4 := (abs_le.1 h3).1
  rw [sub_re, re_centre] at h4
  rw [sub_re]
  linarith

/-- On the torus of the two circles the discriminant is off the negative real axis. -/
theorem disc_mem_slitPlane {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ capCircles k) :
    disc (vieta P) ∈ slitPlane := by
  rw [disc_vieta, show (P 0 - P 1) ^ 2 = (P 1 - P 0) ^ 2 by ring]
  exact sq_mem_slitPlane (re_sub_pos hP)

/-- On the torus of the two circles the root is the point on the first circle. -/
theorem root_vieta_capCircles {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ capCircles k) :
    root (vieta P) = P 0 := by
  have h : vieta P = vieta ![P 1, P 0] := by
    funext k
    fin_cases k
    · exact add_comm (P 0) (P 1)
    · exact mul_comm (P 0) (P 1)
  rw [h]
  exact root_vieta (P := ![P 1, P 0]) (re_sub_pos hP)

/-- The argument of the square of `τ₀ τ₁ (P₀ - P₁)` along the torus of the two circles, as a
function of the point of the symmetric square. -/
def angleC (x : Fin 2 → ℂ) : ℝ :=
  (2 * arg (-I * root x) + π) + (2 * arg (-I * (x 0 - root x - centre)) + π) + arg (disc x)

/-- The angle function of the two circles is continuous at the points of their torus. -/
theorem continuousAt_angleC {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ capCircles k) :
    ContinuousAt angleC (vieta P) := by
  unfold angleC
  obtain ⟨h0, h1⟩ := forall_mem_capCircles_iff.1 hP
  have hr : ContinuousAt root (vieta P) := continuousAt_root (disc_mem_slitPlane hP)
  have hroot := root_vieta_capCircles hP
  have c1 : ContinuousAt (fun x => arg (-I * root x)) (vieta P) := by
    refine ContinuousAt.comp (f := fun x => -I * root x) (g := arg) (continuousAt_arg ?_)
      (continuousAt_const.mul hr)
    rw [hroot]
    exact neg_I_mul_mem_slitPlane h0
  have c2 : ContinuousAt (fun x : Fin 2 → ℂ => arg (-I * (x 0 - root x - centre)))
      (vieta P) := by
    refine ContinuousAt.comp (f := fun x : Fin 2 → ℂ => -I * (x 0 - root x - centre)) (g := arg)
      (continuousAt_arg ?_)
      (continuousAt_const.mul (((continuous_apply 0).continuousAt.sub hr).sub continuousAt_const))
    rw [hroot, vieta_zero, add_sub_cancel_left]
    exact neg_I_mul_mem_slitPlane h1
  have c3 : ContinuousAt (fun x => arg (disc x)) (vieta P) :=
    ContinuousAt.comp (f := disc) (g := arg) (continuousAt_arg (disc_mem_slitPlane hP))
      continuous_disc.continuousAt
  exact (((continuousAt_const.mul c1).add continuousAt_const).add
    ((continuousAt_const.mul c2).add continuousAt_const)).add c3

/-- Along the torus of the two circles, the square of `τ₀ τ₁ (P₀ - P₁)` is a non-negative
multiple of `exp (i angleC)`. -/
theorem sq_eq_angleC {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ capCircles k) (r₀ r₁ : ℝ) :
    ((r₀ : ℂ) * (I * P 0) * (r₁ * (I * (P 1 - centre))) * (P 0 - P 1)) ^ 2 =
      (((r₀ * r₁) ^ 2 * ‖disc (vieta P)‖ : ℝ) : ℂ) *
        Complex.exp ((angleC (vieta P) : ℝ) * I) := by
  obtain ⟨h0, h1⟩ := forall_mem_capCircles_iff.1 hP
  have e0 := eq_exp_arg_neg_I_mul h0.1
  have e1 := eq_exp_arg_neg_I_mul h1.1
  have e2 := Complex.norm_mul_exp_arg_mul_I (disc (vieta P))
  have h3 : Complex.exp ((angleC (vieta P) : ℝ) * I) =
      Complex.exp ((arg (-I * P 0) + π / 2 : ℝ) * I) ^ 2 *
        Complex.exp ((arg (-I * (P 1 - centre)) + π / 2 : ℝ) * I) ^ 2 *
          Complex.exp (arg (disc (vieta P)) * I) := by
    rw [angleC, root_vieta_capCircles hP, vieta_zero, add_sub_cancel_left, sq, sq,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h3, ← e0, ← e1]
  push_cast
  have h4 : ((r₀ : ℂ) * r₁) ^ 2 * (‖disc (vieta P)‖ : ℂ) *
      (P 0 ^ 2 * (P 1 - centre) ^ 2 * Complex.exp (arg (disc (vieta P)) * I)) =
        ((r₀ : ℂ) * r₁) ^ 2 * P 0 ^ 2 * (P 1 - centre) ^ 2 *
          ((‖disc (vieta P)‖ : ℂ) * Complex.exp (arg (disc (vieta P)) * I)) := by
    ring
  rw [h4, e2, disc_vieta]
  linear_combination
    (((r₀ : ℂ) * r₁) ^ 2 * P 0 ^ 2 * (P 1 - centre) ^ 2 * (P 0 - P 1) ^ 2 * (I ^ 2 - 1)) * I_sq

/-- The function `angleC` is an angle function of the torus of the two circles. -/
theorem isTorusAngle_capCircles : IsTorusAngle capCircles angleC := by
  intro P hP
  obtain ⟨h0, h1⟩ := forall_mem_capCircles_iff.1 hP
  refine ⟨continuousAt_angleC hP, fun τ hτ => ?_, ![I * P 0, I * (P 1 - centre)],
    Fin.forall_fin_two.2 ⟨?_, ?_⟩, ‖disc (vieta P)‖, ?_, ?_⟩
  · obtain ⟨r₀, hr₀⟩ := (isTangentVector_puncturedCircle_iff h0 _).1 (hτ 0)
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_translate_iff h1).1 (hτ 1)
    refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
    rw [hr₀, hr₁]
    exact sq_eq_angleC hP r₀ r₁
  · exact (isTangentVector_puncturedCircle_iff h0 _).2 ⟨1, by simp⟩
  · exact (isTangentVector_translate_iff h1).2 ⟨1, by simp⟩
  · exact norm_pos_iff.2 (slitPlane_ne_zero (disc_mem_slitPlane hP))
  · have := sq_eq_angleC hP 1 1
    simpa using this

/-! ### The corners -/

/-- A point of the unit circle is away from the second circle. -/
theorem notMem_closure_translate {e : ℂ} (he : ‖e‖ = 1) :
    e ∉ closure {w : ℂ | ‖w - centre‖ = 1 ∧ w - centre ≠ -I} := by
  have hc : IsClosed {w : ℂ | ‖w - centre‖ = 1} :=
    isClosed_eq (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  intro h
  have h1 : ‖e - centre‖ = 1 := closure_minimal (fun w hw => hw.1) hc h
  have h2 : |(e - centre).re| ≤ 1 := (Complex.abs_re_le_norm _).trans h1.le
  have h3 : e.re ≤ 1 := (Complex.re_le_norm _).trans he.le
  have h4 := (abs_le.1 h2).1
  rw [sub_re, re_centre] at h4
  linarith

/-- A point of the second circle is away from the unit circle. -/
theorem notMem_closure_puncturedCircle {p : ℂ} (hp : ‖p - centre‖ = 1) :
    p ∉ closure {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  have hc : IsClosed {w : ℂ | ‖w‖ = 1} := isClosed_eq continuous_norm continuous_const
  intro h
  have h1 : ‖p‖ = 1 := closure_minimal (fun w hw => hw.1) hc h
  have h2 : |(p - centre).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hp.le
  have h3 : p.re ≤ 1 := (Complex.re_le_norm _).trans h1.le
  have h4 := (abs_le.1 h2).1
  rw [sub_re, re_centre] at h4
  linarith

/-- At a pair of a corner of the first cap and a corner of the second the corner angle is the
sum of the angles from the line to the circle at the two corners. -/
theorem isCornerAngle_iff {e₀ e₁ : ℂ} (he₀ : e₀ = capLeft ∨ e₀ = capRight)
    (he₁ : e₁ = capLeft ∨ e₁ = capRight) {Θ : ℝ} :
    IsCornerAngle vieta capLines capCircles (vieta ![e₀, centre + e₁]) Θ ↔
      Θ = lineAngle 1 (I * e₀) + lineAngle 1 (I * e₁) := by
  have hmem₁ : centre + e₁ - centre ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
    rw [add_sub_cancel_left]
    exact cap_mem he₁
  have him₁ : (centre + e₁).im = 11 / 2 := by
    rw [add_im, im_centre, im_cap he₁]
    norm_num
  have hp : ∀ k, (![e₀, centre + e₁] : Fin 2 → ℂ) k ∈ capLines k := fun k => by
    fin_cases k
    · exact im_cap he₀
    · exact him₁
  rw [isCornerAngle_vieta_iff_of (va := ![1, 1]) (vb := ![I * e₀, I * e₁]) hp
    (fun p' hp' hv => eq_of_vieta_eq_of_mem_horizontal (by norm_num) hp hp' hv)
    (fun k τ => ?_) (fun k τ => ?_) (fun k => ?_), Fin.sum_univ_two]
  · rfl
  · fin_cases k
    · simpa using isTangentVector_horizontal_iff_exists (c := 1 / 2) (τ := τ) (im_cap he₀)
    · simpa using isTangentVector_horizontal_iff_exists (c := 11 / 2) (τ := τ) him₁
  · fin_cases k
    · exact (isTangentVector_iUnion_iff_zero (b := capCircles) (cap_mem he₀)
        (notMem_closure_translate (cap_mem he₀).1)).trans
          (isTangentVector_puncturedCircle_iff (cap_mem he₀) τ)
    · refine (isTangentVector_iUnion_iff_one (b := capCircles) (p := centre + e₁) hmem₁
        (notMem_closure_puncturedCircle hmem₁.1)).trans ?_
      have h := isTangentVector_translate_iff hmem₁ (τ := τ)
      rwa [add_sub_cancel_left] at h
  · fin_cases k
    · change (I * e₀ / 1).im ≠ 0
      simpa using re_cap_ne_zero he₀
    · change (I * e₁ / 1).im ≠ 0
      simpa using re_cap_ne_zero he₁

/-- At a pair of corners the two angle functions differ by twice the arguments of `-i e₀` and
`-i e₁`, up to a full turn. -/
theorem angleC_sub_angleα {e₀ e₁ : ℂ} (he₀ : e₀ = capLeft ∨ e₀ = capRight)
    (he₁ : e₁ = capLeft ∨ e₁ = capRight) :
    angleC (vieta ![e₀, centre + e₁]) - angleα (vieta ![e₀, centre + e₁]) =
      2 * arg (-I * e₀) + 2 * arg (-I * e₁) + 2 * π := by
  have him₀ := im_cap he₀
  have him₁ := im_cap he₁
  have hmem₀ := cap_mem he₀
  have hmem₁ := cap_mem he₁
  have hP : ∀ k, ![e₀, centre + e₁] k ∈ capCircles k :=
    forall_mem_capCircles_iff.2 ⟨hmem₀, by
      change centre + e₁ - centre ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}
      rw [add_sub_cancel_left]
      exact hmem₁⟩
  have hroot : root (vieta ![e₀, centre + e₁]) = e₀ := root_vieta_capCircles hP
  have h0 : vieta ![e₀, centre + e₁] 0 - e₀ - centre = e₁ := by
    rw [vieta_zero]
    change e₀ + (centre + e₁) - e₀ - centre = e₁
    ring
  have hdisc : disc (vieta ![e₀, centre + e₁]) = (e₀ - (centre + e₁)) ^ 2 := disc_vieta _
  have hre₀ : |e₀.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hmem₀.1.le
  have hre₁ : |e₁.re| ≤ 1 := (Complex.abs_re_le_norm _).trans hmem₁.1.le
  have him : 0 < (disc (vieta ![e₀, centre + e₁])).im := by
    rw [hdisc, sq, mul_im, sub_re, sub_im, add_re, add_im, re_centre, im_centre, him₀, him₁]
    nlinarith [(abs_le.1 hre₀).2, (abs_le.1 hre₁).1]
  rw [angleC, angleα, hroot, h0, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
  ring

/-! ### The Maslov index -/

/-- Along the boundary of a Whitney disk between the two tori, from a pair of corners to a pair
of corners, the disk has Maslov index `μ` exactly when `2π μ` is twice the decrease of the
arguments of `-i e` at the two points plus twice the increase of the corner angles, whatever
the trivialisation. -/
theorem hasMaslovIndex_iff_of_isWhitneyDisk {e₀ e₁ f₀ f₁ : ℂ}
    (he₀ : e₀ = capLeft ∨ e₀ = capRight) (he₁ : e₁ = capLeft ∨ e₁ = capRight)
    (hf₀ : f₀ = capLeft ∨ f₀ = capRight) (hf₁ : f₁ = capLeft ∨ f₁ = capRight)
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![e₀, centre + e₁]) (vieta ![f₀, centre + f₁]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLines capCircles (vieta ![e₀, centre + e₁])
        (vieta ![f₀, centre + f₁]) U μ ↔
      2 * π * μ = 2 * (arg (-I * e₀) + arg (-I * e₁) - arg (-I * f₀) - arg (-I * f₁)) +
        2 * (lineAngle 1 (I * f₀) + lineAngle 1 (I * f₁) -
          (lineAngle 1 (I * e₀) + lineAngle 1 (I * e₁))) := by
  rw [hasMaslovIndex_iff_of_isTorusAngle (isTorusAngle_horizontal (by norm_num))
    isTorusAngle_capCircles
    (fun Θ => isCornerAngle_iff he₀ he₁) (fun Θ => isCornerAngle_iff hf₀ hf₁) hU]
  have h1 := angleC_sub_angleα he₀ he₁
  have h2 := angleC_sub_angleα hf₀ hf₁
  constructor <;> intro h <;> linarith

/-- Every Whitney disk from the pair of the two left corners to the pair of the two right
corners has Maslov index two, and no other Maslov index. -/
theorem hasMaslovIndex_iff_two_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capLeft, centre + capLeft]) (vieta ![capRight, centre + capRight]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLines capCircles (vieta ![capLeft, centre + capLeft])
      (vieta ![capRight, centre + capRight]) U μ ↔ μ = 2 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hU,
    arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight, lineAngle_one_I_mul_capLeft,
    lineAngle_one_I_mul_capRight]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : (2 * π) * ((μ : ℝ) - 2) = 0 := by linarith
    have h3 : (μ : ℝ) = 2 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · linarith
    exact_mod_cast h3
  · rintro rfl
    push_cast
    ring

/-- Every Whitney disk from the pair of the two right corners to the pair of the two left
corners has Maslov index minus two, and no other Maslov index. -/
theorem hasMaslovIndex_iff_neg_two_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capRight, centre + capRight]) (vieta ![capLeft, centre + capLeft]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLines capCircles (vieta ![capRight, centre + capRight])
      (vieta ![capLeft, centre + capLeft]) U μ ↔ μ = -2 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hU,
    arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight, lineAngle_one_I_mul_capLeft,
    lineAngle_one_I_mul_capRight]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : (2 * π) * ((μ : ℝ) + 2) = 0 := by linarith
    have h3 : (μ : ℝ) = -2 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · linarith
    exact_mod_cast h3
  · rintro rfl
    push_cast
    ring

/-- Every Whitney disk that moves the first point from the left corner of its cap to the right
one, and takes the second point from the left corner of its cap back to it, has Maslov index
one, and no other Maslov index. -/
theorem hasMaslovIndex_iff_one_of_isWhitneyDisk_first
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capLeft, centre + capLeft]) (vieta ![capRight, centre + capLeft]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLines capCircles (vieta ![capLeft, centre + capLeft])
      (vieta ![capRight, centre + capLeft]) U μ ↔ μ = 1 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hU,
    arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight, lineAngle_one_I_mul_capLeft,
    lineAngle_one_I_mul_capRight]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : (2 * π) * ((μ : ℝ) - 1) = 0 := by linarith
    have h3 : (μ : ℝ) = 1 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · linarith
    exact_mod_cast h3
  · rintro rfl
    push_cast
    ring

/-- Every Whitney disk that moves the second point from the left corner of its cap to the right
one, and takes the first point from the left corner of its cap back to it, has Maslov index
one, and no other Maslov index. -/
theorem hasMaslovIndex_iff_one_of_isWhitneyDisk_second
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capLeft, centre + capLeft]) (vieta ![capLeft, centre + capRight]) U) {μ : ℤ} :
    HasMaslovIndex vieta capLines capCircles (vieta ![capLeft, centre + capLeft])
      (vieta ![capLeft, centre + capRight]) U μ ↔ μ = 1 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) hU,
    arg_neg_I_mul_capLeft, arg_neg_I_mul_capRight, lineAngle_one_I_mul_capLeft,
    lineAngle_one_I_mul_capRight]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : (2 * π) * ((μ : ℝ) - 1) = 0 := by linarith
    have h3 : (μ : ℝ) = 1 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · linarith
    exact_mod_cast h3
  · rintro rfl
    push_cast
    ring

/-! ### Disks that sweep the caps -/

/-- The disk of the symmetric square whose two points are given by two disks of the plane, the
second one translated by `10 + 5i`. -/
def translatePairDisk (u v : C(closedBall (0 : ℂ) 1, ℂ)) : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ) :=
  ⟨fun z => vieta ![u z, centre + v z], continuous_pi fun k => by
    fin_cases k
    · exact u.continuous.add (continuous_const.add v.continuous)
    · exact u.continuous.mul (continuous_const.add v.continuous)⟩

/-- The value of the disk at `z` is the unordered pair `{u z, 10 + 5i + v z}`. -/
theorem translatePairDisk_apply (u v : C(closedBall (0 : ℂ) 1, ℂ)) (z : closedBall (0 : ℂ) 1) :
    translatePairDisk u v z = vieta ![u z, centre + v z] :=
  rfl

/-- Two Whitney disks of the plane between the line `Im w = 1 / 2` and the punctured unit circle
make a Whitney disk of the symmetric square between the two tori. -/
theorem isWhitneyDisk_translatePairDisk {e₀ e₁ f₀ f₁ : ℂ} {u v : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} e₀ f₀ u)
    (hv : IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} e₁ f₁ v) :
    IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles) (vieta ![e₀, centre + e₁])
      (vieta ![f₀, centre + f₁]) (translatePairDisk u v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  obtain ⟨k1, k2, k3, k4⟩ := hv
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
  · rw [translatePairDisk_apply, h1 z hz, k1 z hz]
  · rw [translatePairDisk_apply, h2 z hz, k2 z hz]
  · refine ⟨![u z, centre + v z], forall_mem_capLines_iff.2 ⟨h3 z hn hre, ?_⟩, rfl⟩
    have h5 : (v z).im = 1 / 2 := k3 z hn hre
    change (centre + v z).im = 11 / 2
    rw [add_im, im_centre, h5]
    norm_num
  · refine ⟨![u z, centre + v z], forall_mem_capCircles_iff.2 ⟨h4 z hn hre, ?_⟩, rfl⟩
    change centre + v z - centre ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}
    rw [add_sub_cancel_left]
    exact k4 z hn hre

/-- The disk whose two points sweep the two caps at the same time is a Whitney disk from the
pair of the two left corners to the pair of the two right corners. -/
theorem isWhitneyDisk_doubleCapDisk :
    IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capLeft, centre + capLeft]) (vieta ![capRight, centre + capRight])
      (translatePairDisk capDisk capDisk) :=
  isWhitneyDisk_translatePairDisk isWhitneyDisk_capDisk isWhitneyDisk_capDisk

/-- The constant map at the left corner of the cap is a Whitney disk from it to itself. -/
theorem isWhitneyDisk_const_capLeft :
    IsWhitneyDisk {w : ℂ | w.im = 1 / 2} {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} capLeft capLeft
      (ContinuousMap.const _ capLeft) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => im_capLeft, fun _ _ _ => capLeft_mem⟩

/-- The disk whose first point sweeps its cap while the second stays at the left corner of its
cap is a Whitney disk. -/
theorem isWhitneyDisk_firstCapDisk :
    IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capLeft, centre + capLeft]) (vieta ![capRight, centre + capLeft])
      (translatePairDisk capDisk (ContinuousMap.const _ capLeft)) :=
  isWhitneyDisk_translatePairDisk isWhitneyDisk_capDisk isWhitneyDisk_const_capLeft

/-- The disk whose second point sweeps its cap while the first stays at the left corner of its
cap is a Whitney disk. -/
theorem isWhitneyDisk_secondCapDisk :
    IsWhitneyDisk (torus.model vieta capLines) (torus.model vieta capCircles)
      (vieta ![capLeft, centre + capLeft]) (vieta ![capLeft, centre + capRight])
      (translatePairDisk (ContinuousMap.const _ capLeft) capDisk) :=
  isWhitneyDisk_translatePairDisk isWhitneyDisk_const_capLeft isWhitneyDisk_capDisk

end DoubleCap

end HeegaardFloer
