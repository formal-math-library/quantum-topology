/-
Twists of the thickened annulus along a meridian.
-/
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Twists of the thickened annulus

A point of space off the vertical axis has a point of the square and a height modulo one above it
under the gluing map.  Turning the square by a phase of the height that gains `N` in one period,
and shrinking it, is a map of the thickened annulus that keeps immersions, so it carries links to
links and annular isotopies to annular isotopies.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.cylPoint`: the coordinates above a point.
* `FloerLinks.GrigsbyNi.Twisting.annularTwist`: the twist.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.exists_annularTwist`: the image of a link.
* `FloerLinks.GrigsbyNi.Twisting.annularIsotopic_twistFamily`: images of families.
* `FloerLinks.GrigsbyNi.Twisting.annularIsotopic_twist`: the twist respects annular isotopy.
-/

open Knot Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

/-- A point of the plane times a height above a point of space off the axis. -/
def cylPoint (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (⟨2 * √(p 0 ^ 2 + p 1 ^ 2) - 3, 1 - 2 * p 2⟩, Complex.arg ⟨p 0, p 1⟩ / (2 * π))

/-- The gluing map returns the point. -/
theorem closureMap_cylPoint (p : EuclideanSpace ℝ (Fin 3)) :
    closureMap (cylPoint p) = p := by
  have hn : ‖(⟨p 0, p 1⟩ : ℂ)‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
  have ha : 2 * π * (Complex.arg ⟨p 0, p 1⟩ / (2 * π)) = Complex.arg ⟨p 0, p 1⟩ := by field_simp
  ext i
  fin_cases i <;> simp [closureMap, cylPoint]
  · rw [ha, show 3 / 2 + (2 * √(p 0 ^ 2 + p 1 ^ 2) - 3) / 2 = ‖(⟨p 0, p 1⟩ : ℂ)‖ by
      rw [hn]; ring, Complex.norm_mul_cos_arg]
  · rw [ha, show 3 / 2 + (2 * √(p 0 ^ 2 + p 1 ^ 2) - 3) / 2 = ‖(⟨p 0, p 1⟩ : ℂ)‖ by
      rw [hn]; ring, Complex.norm_mul_sin_arg]
  · ring

/-- Points of positive radius have one image exactly when they differ by a whole height. -/
theorem closureMap_eq_iff_of_re {p q : ℂ × ℝ} (hp : -3 < p.1.re) (hq : -3 < q.1.re) :
    closureMap p = closureMap q ↔ p.1 = q.1 ∧ ∃ k : ℤ, p.2 = q.2 + k := by
  refine ⟨fun h => ?_, fun ⟨h1, k, hk⟩ => ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hrp : 0 < 3 / 2 + p.1.re / 2 := by linarith
    have hrq : 0 < 3 / 2 + q.1.re / 2 := by linarith
    have hr : 3 / 2 + p.1.re / 2 = 3 / 2 + q.1.re / 2 := by
      refine (sq_eq_sq₀ hrp.le hrq.le).1 ?_
      have a := congrArg (· ^ 2) h0
      have b := congrArg (· ^ 2) h1
      simp only [mul_pow] at a b
      linear_combination a + b -
        (3 / 2 + p.1.re / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * p.2) +
        (3 / 2 + q.1.re / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * q.2)
    rw [← hr] at h0 h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hrp.ne' h0) (mul_left_cancel₀ hrp.ne' h1))
    refine ⟨Complex.ext (by linarith) (by linarith), k, ?_⟩
    have : 2 * π * (p.2 - q.2 - k) = 0 := by linear_combination hk
    linarith [(mul_eq_zero.1 this).resolve_left two_pi_pos.ne']
  · rw [show p = (q.1, q.2 + k) from Prod.ext h1 hk, closureMap_add_int]

/-- The radius above a point off the axis is positive. -/
theorem cylPoint_re {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 0 ^ 2 + p 1 ^ 2) :
    -3 < (cylPoint p).1.re := by
  show -3 < 2 * √(p 0 ^ 2 + p 1 ^ 2) - 3
  linarith [sqrt_pos.2 hp]

/-- The image of a point of positive radius is off the axis. -/
theorem off_axis_closureMap {q : ℂ × ℝ} (hq : -3 < q.1.re) :
    0 < closureMap q 0 ^ 2 + closureMap q 1 ^ 2 := by
  simp only [closureMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have : 0 < 3 / 2 + q.1.re / 2 := by linarith
  positivity

/-- The coordinates of an image. -/
theorem cylPoint_closureMap {q : ℂ × ℝ} (hq : -3 < q.1.re) :
    (cylPoint (closureMap q)).1 = q.1 ∧ ∃ k : ℤ, (cylPoint (closureMap q)).2 = q.2 + k :=
  (closureMap_eq_iff_of_re (cylPoint_re (off_axis_closureMap hq)) hq).1
    (closureMap_cylPoint _)

/-- The radial chart coordinate is positive only off the axis. -/
theorem off_axis_of_chartX {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < chartX a v) :
    0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  simp [chartX, h0, h1] at hv

/-- The chart gives a point above. -/
theorem closureMap_closureChart {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < chartX a v) :
    closureMap (closureChart a v) = v := by
  have hv' := off_axis_of_chartX hv
  have hsq : chartX a v ^ 2 + chartY a v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simp only [chartX, chartY]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * sin_sq_add_cos_sq (2 * π * a)
  have hquot := arctan_lt_pi_div_two (chartY a v / chartX a v)
  have hcos : cos (arctan (chartY a v / chartX a v)) =
      chartX a v / √(v 0 ^ 2 + v 1 ^ 2) := by
    rw [cos_arctan, div_pow, ← hsq]
    field_simp
    rw [sqrt_div' _ (sq_nonneg _), sqrt_sq hv.le]
    field_simp
  have hsin : sin (arctan (chartY a v / chartX a v)) =
      chartY a v / √(v 0 ^ 2 + v 1 ^ 2) := by
    rw [sin_arctan, div_pow, ← hsq,
      show 1 + chartY a v ^ 2 / chartX a v ^ 2 = (chartX a v ^ 2 + chartY a v ^ 2) /
        chartX a v ^ 2 by field_simp, sqrt_div' _ (sq_nonneg _), sqrt_sq hv.le]
    field_simp
  have hr : √(v 0 ^ 2 + v 1 ^ 2) ≠ 0 := (sqrt_pos.2 hv').ne'
  have hang : 2 * π * (a + arctan (chartY a v / chartX a v) / (2 * π)) =
      2 * π * a + arctan (chartY a v / chartX a v) := by field_simp
  ext i
  fin_cases i <;> simp [closureChart, closureMap, hsq, hang, cos_add, sin_add, hcos, hsin]
  · field_simp
    simp only [chartX, chartY]
    linear_combination (v 0) * sin_sq_add_cos_sq (2 * π * a)
  · field_simp
    simp only [chartX, chartY]
    linear_combination (v 1) * sin_sq_add_cos_sq (2 * π * a)
  · ring

/-- The chart gives positive radii. -/
theorem closureChart_re {a : ℝ} {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < chartX a v) :
    -3 < (closureChart a v).1.re := by
  have h := sqrt_pos.2 (show 0 < chartX a v ^ 2 + chartY a v ^ 2 by positivity)
  simp [closureChart]
  linarith

/-- A curve of positive radii keeps a nonzero velocity under the gluing map. -/
theorem deriv_closureMap_comp_ne_zero_of_re {e : ℝ → ℂ × ℝ} {s : ℝ}
    (hd : DifferentiableAt ℝ e s) (he : -3 < (e s).1.re) (hne : deriv e s ≠ 0) :
    deriv (fun x => closureMap (e x)) s ≠ 0 := by
  intro h0
  apply hne
  set a := (e s).2 with ha
  have hXq : ∀ q : ℂ × ℝ, -3 < q.1.re → |q.2 - a| < 1 / 4 → 0 < chartX a (closureMap q) := by
    intro q hq hq'
    rw [chartX_closureMap]
    obtain ⟨h1, h2⟩ := abs_lt.1 hq'
    refine mul_pos (by linarith) (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> nlinarith [pi_pos]
  have hleft : ∀ q : ℂ × ℝ, -3 < q.1.re → |q.2 - a| < 1 / 4 →
      closureChart a (closureMap q) = q := by
    intro q hq hq'
    have hv := hXq q hq hq'
    obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff_of_re (closureChart_re hv) hq).1
      (closureMap_closureChart hv)
    have hb : |(closureChart a (closureMap q)).2 - a| < 1 / 4 := by
      simp only [closureChart, add_sub_cancel_left, abs_div, abs_of_pos two_pi_pos]
      rw [div_lt_iff₀ two_pi_pos]
      linarith [abs_lt.2 ⟨neg_pi_div_two_lt_arctan (chartY a (closureMap q) /
        chartX a (closureMap q)), arctan_lt_pi_div_two (chartY a (closureMap q) /
        chartX a (closureMap q))⟩]
    rw [hk] at hb
    have : |(k : ℝ)| < 1 := by
      rw [abs_lt] at hb hq' ⊢
      constructor <;> linarith [hb.1, hb.2, hq'.1, hq'.2]
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    exact Prod.ext h1 (by rw [hk, hk0, Int.cast_zero, add_zero])
  have h2 : ∀ᶠ q : ℂ × ℝ in nhds (e s), -3 < q.1.re ∧ |q.2 - a| < 1 / 4 :=
    (Filter.Eventually.and ((isOpen_lt continuous_const
      (Complex.continuous_re.comp continuous_fst)).mem_nhds he)
      ((isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).mem_nhds
        (by simp)))
  have heq : (fun x => closureChart a (closureMap (e x))) =ᶠ[nhds s] e :=
    (hd.continuousAt.eventually h2).mono fun x hx => hleft _ hx.1 hx.2
  have hχ : DifferentiableAt ℝ (closureChart a) (closureMap (e s)) :=
    (contDiffAt_closureChart (hXq _ he (by simp [ha]))).differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun x => closureMap (e x)) s :=
    (contDiff_closureMap.differentiable (by simp) _).comp s hd
  rw [← heq.deriv_eq]
  have := hχ.hasFDerivAt.comp_hasDerivAt s hcomp.hasDerivAt
  rw [h0, map_zero] at this
  exact this.deriv

/-- Points of `A × I` are off the axis. -/
theorem off_axis_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickenedAnnulus) :
    0 < p 0 ^ 2 + p 1 ^ 2 := one_pos.trans hp.1.1

/-- The coordinates of a point of `A × I` lie in the open square. -/
theorem abs_cylPoint_lt {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickenedAnnulus) :
    |(cylPoint p).1.re| < 1 ∧ |(cylPoint p).1.im| < 1 := by
  obtain ⟨⟨h1, h4⟩, h0, h1'⟩ := hp
  have a : 1 < √(p 0 ^ 2 + p 1 ^ 2) := lt_sqrt_of_sq_lt (by simpa using h1)
  have b : √(p 0 ^ 2 + p 1 ^ 2) < 2 := (sqrt_lt' two_pos).2 (by linarith)
  constructor <;> simp only [cylPoint] <;> rw [abs_lt] <;> constructor <;> linarith

/-- A point over the open square goes into `A × I`. -/
theorem closureMap_mem_of_square {q : ℂ × ℝ} (hre : |q.1.re| < 1) (him : |q.1.im| < 1) :
    closureMap q ∈ thickenedAnnulus := by
  obtain ⟨a, b⟩ := abs_lt.1 hre
  obtain ⟨c, d⟩ := abs_lt.1 him
  have hsq : ((3 / 2 + q.1.re / 2) * Real.cos (2 * π * q.2)) ^ 2 +
      ((3 / 2 + q.1.re / 2) * Real.sin (2 * π * q.2)) ^ 2 = (3 / 2 + q.1.re / 2) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  simp only [thickenedAnnulus, closureMap, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hsq]
  exact ⟨⟨by nlinarith, by nlinarith⟩, by linarith, by linarith⟩

/-- A phase gains `N` in one period of the height. -/
structure IsPhase (N : ℤ) (g : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- It gains `N` in one period. -/
  add_one : ∀ h, g (h + 1) = g h + N

/-- Over whole raises a phase gains whole numbers. -/
theorem IsPhase.add_int {N : ℤ} {g : ℝ → ℝ} (hg : IsPhase N g) (h : ℝ) (k : ℤ) :
    g (h + k) = g h + N * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, hg.add_one, show h + (k : ℝ) = h + ((k : ℤ) : ℝ) by push_cast; rfl, ih]
    push_cast
    ring
  | pred k ih =>
    have h1 := hg.add_one (h + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show h + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = h + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, ih]
      at h1
    push_cast at h1 ⊢
    linarith

/-- The square turned by `g` turns and shrunk by `c`, at the same height. -/
def turnBy (g : ℝ → ℝ) (c : ℝ) (q : ℂ × ℝ) : ℂ × ℝ :=
  ((c : ℂ) * Complex.exp (((2 * π * g q.2 : ℝ) : ℂ) * Complex.I) * q.1, q.2)

/-- The twist of the thickened annulus. -/
def annularTwist (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  closureMap (turnBy g c (cylPoint p))

variable {N : ℤ} {g : ℝ → ℝ} {c : ℝ}

/-- The turned square only depends on the height modulo one. -/
theorem closureMap_turnBy_add_int (hg : IsPhase N g) (c : ℝ) (q : ℂ × ℝ) (k : ℤ) :
    closureMap (turnBy g c (q.1, q.2 + k)) = closureMap (turnBy g c q) := by
  have h : Complex.exp (((2 * π * g (q.2 + k) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * g q.2 : ℝ) : ℂ) * Complex.I) := by
    rw [hg.add_int, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨N * k, by push_cast; ring⟩
  simp only [turnBy, h]
  exact closureMap_add_int ((c : ℂ) * Complex.exp (((2 * π * g q.2 : ℝ) : ℂ) * Complex.I) * q.1,
    q.2) k

/-- **The twist of an image is the image of the turned point.** -/
theorem annularTwist_closureMap (hg : IsPhase N g) (c : ℝ) {q : ℂ × ℝ} (hq : -3 < q.1.re) :
    annularTwist g c (closureMap q) = closureMap (turnBy g c q) := by
  obtain ⟨h1, k, hk⟩ := cylPoint_closureMap hq
  rw [annularTwist, show cylPoint (closureMap q) = (q.1, q.2 + k) from Prod.ext h1 hk,
    closureMap_turnBy_add_int hg c q k]

/-- The turned square is smooth in parameters. -/
theorem contDiff_turnBy {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 x.2)
    {C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ fun x : ℝ × ℂ × ℝ => turnBy (G x.1) (C x.1) x.2 :=
  (((Complex.ofRealCLM.contDiff.comp (hC.comp contDiff_fst)).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (hG.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))).mul
        contDiff_const).cexp).mul (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)

/-- The twist is smooth in parameters off the axis. -/
theorem contDiffAt_annularTwist {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 x.2)
    (hN : ∀ u, IsPhase N (G u)) {C : ℝ → ℝ} (hC : ContDiff ℝ ∞ C)
    {x : ℝ × EuclideanSpace ℝ (Fin 3)} (hx : 0 < x.2 0 ^ 2 + x.2 1 ^ 2) :
    ContDiffAt ℝ ∞ (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => annularTwist (G v.1) (C v.1) v.2)
      x := by
  set a := (cylPoint x.2).2 with ha
  have hX : 0 < chartX a x.2 := by
    have h := cylPoint_re hx
    nth_rw 1 [← closureMap_cylPoint x.2]
    rw [chartX_closureMap, ha, sub_self, mul_zero, cos_zero, mul_one]
    linarith
  have hev : (fun v : ℝ × EuclideanSpace ℝ (Fin 3) => annularTwist (G v.1) (C v.1) v.2) =ᶠ[nhds x]
      fun v => closureMap (turnBy (G v.1) (C v.1) (closureChart a v.2)) := by
    have hopen : ∀ᶠ v in nhds x, 0 < chartX a v.2 :=
      (isOpen_lt continuous_const (by unfold chartX; fun_prop)).mem_nhds hX
    filter_upwards [hopen] with v hv
    conv_lhs => rw [← closureMap_closureChart hv]
    exact annularTwist_closureMap (hN v.1) _ (closureChart_re hv)
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact contDiff_closureMap.contDiffAt.comp x ((contDiff_turnBy hG hC).contDiffAt.comp x
    (contDiffAt_fst.prodMk ((contDiffAt_closureChart hX).comp x contDiffAt_snd)))

/-- The opposite twist undoes the twist. -/
theorem annularTwist_neg (hg : IsPhase N g) (hc : c ≠ 0) {p : EuclideanSpace ℝ (Fin 3)}
    (h : -3 < (turnBy g c (cylPoint p)).1.re) :
    annularTwist (fun x => -g x) c⁻¹ (annularTwist g c p) = p := by
  have hg' : IsPhase (-N) fun x => -g x :=
    ⟨hg.contDiff.neg, fun x => by rw [hg.add_one]; push_cast; ring⟩
  rw [annularTwist, annularTwist, ← closureMap_cylPoint p]
  rw [show turnBy g c (cylPoint (closureMap (cylPoint p))) = turnBy g c (cylPoint p) by
    rw [closureMap_cylPoint p]]
  rw [← annularTwist, annularTwist_closureMap hg' _ h]
  congr 1
  refine Prod.ext ?_ rfl
  simp only [turnBy]
  rw [show (((2 * π * -g (cylPoint p).2 : ℝ)) : ℂ) * Complex.I =
      -((((2 * π * g (cylPoint p).2 : ℝ)) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_neg]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

/-- The point goes back into the open square after the turn. -/
def InSquare (g : ℝ → ℝ) (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  |(turnBy g c (cylPoint p)).1.re| < 1 ∧ |(turnBy g c (cylPoint p)).1.im| < 1

/-- A twist into the square goes into `A × I`. -/
theorem InSquare.mem {p : EuclideanSpace ℝ (Fin 3)} (h : InSquare g c p) :
    annularTwist g c p ∈ thickenedAnnulus := closureMap_mem_of_square h.1 h.2

/-- A twist that shrinks to a half keeps the square. -/
theorem inSquare_of_le_half {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickenedAnnulus)
    (g : ℝ → ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) : InSquare g c p := by
  obtain ⟨hre, him⟩ := abs_cylPoint_lt hp
  have h : ‖(turnBy g c (cylPoint p)).1‖ < 1 := by
    simp only [turnBy, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc, mul_one]
    have := (cylPoint p).1.norm_le_abs_re_add_abs_im
    nlinarith [norm_nonneg (cylPoint p).1]
  exact ⟨(Complex.abs_re_le_norm _).trans_lt h, (Complex.abs_im_le_norm _).trans_lt h⟩

/-- Shrinking without turning keeps the square. -/
theorem inSquare_of_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ thickenedAnnulus)
    (hc : 0 ≤ c) (hc' : c ≤ 1) : InSquare (fun _ => 0) c p := by
  obtain ⟨hre, him⟩ := abs_cylPoint_lt hp
  constructor <;> simp [turnBy, abs_mul, abs_of_nonneg hc] <;>
    nlinarith [abs_nonneg (cylPoint p).1.re, abs_nonneg (cylPoint p).1.im]

variable {m : ℕ}

/-- **The image of an annular link.** -/
theorem exists_annularTwist (hg : IsPhase N g) (hc : c ≠ 0)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (hL : L.IsAnnular)
    (hsq : ∀ i t, InSquare g c (L i t)) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i t, K i t = annularTwist g c (L i t)) ∧ K.IsAnnular := by
  have hg' : IsPhase (-N) fun x => -g x :=
    ⟨hg.contDiff.neg, fun x => by rw [hg.add_one]; push_cast; ring⟩
  have hG : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x : ℝ × ℝ => f x.2 :=
    fun hf => hf.comp contDiff_snd
  have hmem : ∀ i t, annularTwist g c (L i t) ∈ thickenedAnnulus := fun i t => (hsq i t).mem
  have hre : ∀ i t, -3 < (turnBy g c (cylPoint (L i t))).1.re := fun i t => by
    linarith [(abs_lt.1 (hsq i t).1).1]
  have hinv : ∀ i t, annularTwist (fun x => -g x) c⁻¹ (annularTwist g c (L i t)) = L i t :=
    fun i t => annularTwist_neg hg hc (hre i t)
  have hsm : ∀ i, ContDiff ℝ ∞ fun t => annularTwist g c (L i t) := fun i =>
    contDiff_iff_contDiffAt.2 fun t =>
      ContDiffAt.comp (g := fun v : ℝ × EuclideanSpace ℝ (Fin 3) => annularTwist g c v.2)
        (f := fun s => ((0 : ℝ), L i s)) t
        (contDiffAt_annularTwist (G := fun _ => g) (C := fun _ => c) (hG hg.contDiff) (fun _ => hg)
          contDiff_const (off_axis_of_mem (hL i t)))
        (contDiffAt_const.prodMk (L.contDiff i).contDiffAt)
  refine ⟨Link.ofContDiff (fun i t => annularTwist g c (L i t)) hsm
    (fun i t => congrArg (annularTwist g c) (L.periodic i t)) (fun i t h0 => ?_)
    (fun i j s t h => L.injective (by
      simpa [hinv] using congrArg (annularTwist (fun x => -g x) c⁻¹) h)),
    fun _ _ => rfl, hmem⟩
  refine L.deriv_ne_zero i t ?_
  have hd : HasDerivAt (fun s => annularTwist g c (L i s)) 0 t :=
    h0 ▸ ((hsm i).differentiable (by simp) t).hasDerivAt
  have hback : DifferentiableAt ℝ (annularTwist (fun x => -g x) c⁻¹) (annularTwist g c (L i t)) :=
    (ContDiffAt.comp (g := fun v : ℝ × EuclideanSpace ℝ (Fin 3) =>
      annularTwist (fun x => -g x) c⁻¹ v.2) (f := fun p => ((0 : ℝ), p)) _
      (contDiffAt_annularTwist (G := fun _ x => -g x) (C := fun _ => c⁻¹) (hG hg.contDiff.neg)
        (fun _ => hg') contDiff_const (x := ((0 : ℝ), annularTwist g c (L i t)))
        (off_axis_of_mem (hmem i t)))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have := hback.hasFDerivAt.comp_hasDerivAt t hd
  rw [map_zero, show annularTwist (fun x => -g x) c⁻¹ ∘ (fun s => annularTwist g c (L i s)) = L i
    from funext fun s => hinv i s] at this
  exact this.deriv

/-- **Images of a family of annular links are annularly isotopic.** -/
theorem annularIsotopic_twistFamily {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.1 i p.2)
    (hA : ∀ u, (F u).IsAnnular) {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ fun x : ℝ × ℝ => G x.1 x.2) (hN : ∀ u, IsPhase N (G u)) {C : ℝ → ℝ}
    (hC : ContDiff ℝ ∞ C) (hC0 : ∀ u ∈ Icc (0 : ℝ) 1, C u ≠ 0)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, InSquare (G u) (C u) (F u i t))
    {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hK : ∀ i t, K i t = annularTwist (G 0) (C 0) (F 0 i t))
    (hK' : ∀ i t, K' i t = annularTwist (G 1) (C 1) (F 1 i t)) : K.AnnularIsotopic K' := by
  have hφ : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  choose H hH hHA using fun u : ℝ =>
    exists_annularTwist (hN (smoothTransition u)) (hC0 _ (hφ u)) (F (smoothTransition u)) (hA _)
      (hmem _ (hφ u))
  refine ⟨Equiv.refl _, H, fun i => Link.contMDiff_prod_iff_contDiff.2 ?_, ?_, ?_, hHA⟩
  · rw [show (fun p : ℝ × ℝ => H p.1 i p.2) = fun p => annularTwist (G (smoothTransition p.1))
      (C (smoothTransition p.1)) (F (smoothTransition p.1) i p.2) from funext fun p => hH _ i p.2]
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_iff_contDiffAt.2 fun p =>
      ContDiffAt.comp
        (g := fun v : ℝ × EuclideanSpace ℝ (Fin 3) => annularTwist (G v.1) (C v.1) v.2)
        (f := fun p : ℝ × ℝ => (smoothTransition p.1, F (smoothTransition p.1) i p.2)) p
        (contDiffAt_annularTwist hG hN hC (off_axis_of_mem (hA _ i p.2)))
        (hs.prodMk ((Link.contMDiff_prod_iff_contDiff.1 (hF i)).comp
          (hs.prodMk contDiff_snd))).contDiffAt
  · ext i t
    simp [Link.reindex, Link.sublink, hH, hK]
  · ext i t
    simp [hH, hK']

/-- **Twists carry annularly isotopic links to annularly isotopic links.** -/
theorem annularIsotopic_twist {L L' K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.AnnularIsotopic L') (hg : IsPhase N g) (hc : 0 < c) (hc' : c ≤ 1 / 2)
    (hK : ∀ i t, K i t = annularTwist g c (L i t))
    (hK' : ∀ i t, K' i t = annularTwist g c (L' i t)) : K.AnnularIsotopic K' := by
  obtain ⟨σ, F, hF, h0, h1, hA⟩ := h
  obtain ⟨τ, H, hH, hH0, hH1, hHA⟩ := annularIsotopic_twistFamily hF hA (G := fun _ => g)
    (hg.contDiff.comp contDiff_snd) (fun _ => hg) (C := fun _ => c) contDiff_const
    (fun _ _ => hc.ne') (fun u _ i t => inSquare_of_le_half (hA u i t) g hc.le hc')
    (K := K.reindex σ) (K' := K')
    (fun i t => by rw [h0]; exact hK (σ i) t) (fun i t => by rw [h1]; exact hK' i t)
  refine ⟨σ * τ, H, hH, ?_, hH1, hHA⟩
  rw [hH0, Link.reindex_reindex]

end FloerLinks.GrigsbyNi.Twisting
