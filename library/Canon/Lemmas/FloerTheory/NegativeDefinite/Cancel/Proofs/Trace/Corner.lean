/-
A corner in the band of a handle.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The handle and the cylinder in the band

In the coordinates of a handle the band of heights at most one half contains the image of the
square of two discs under `squareMap`, the part where the first coordinate is at most one half.
Below it the cylinder ends at the height `1 / 2 - drop`, where `cornerDrop` falls from one at the
bottom to the positive part of the depth under the new end at the top, smoothly but at the corner.

## Main definitions

* `FloerTheory.NegativeDefinite.Trace.squareMap`, `squareInv`: the square in the handle.
* `FloerTheory.NegativeDefinite.Trace.cornerDrop`: the fall of the cylinder.
* `FloerTheory.NegativeDefinite.Trace.depthProfile`: the depth over the tube.
-/

open scoped ComplexConjugate ContDiff
open Set Real
open Canon (circleDir circleDir_coe)
open Canon.RokhlinTrace (handleTube)

noncomputable section

namespace FloerTheory.NegativeDefinite.Trace

/-- The factor of the square at a first coordinate. -/
def squareFactor (u : ℂ) : ℝ := √(√(1 + 3 * ‖u‖ ^ 2) + 1)

/-- The factor is positive. -/
theorem squareFactor_pos (u : ℂ) : 0 < squareFactor u := sqrt_pos.2 (by positivity)

/-- The square of two discs in the coordinates of the handle. -/
def squareMap (p : ℂ × ℂ) : ℂ × ℂ :=
  ((√3 / (2 * squareFactor p.1)) • p.1, (squareFactor p.1 / 2) • conj p.2)

/-- The factor at the first coordinate of the image. -/
def squareInvFactor (A : ℂ) : ℝ := √(4 * ‖A‖ ^ 2 + 2)

/-- The factor at the first coordinate of the image is positive. -/
theorem squareInvFactor_pos (A : ℂ) : 0 < squareInvFactor A := sqrt_pos.2 (by positivity)

/-- The inverse of the square map. -/
def squareInv (q : ℂ × ℂ) : ℂ × ℂ :=
  ((2 * squareInvFactor q.1 / √3) • q.1, (2 / squareInvFactor q.1) • conj q.2)

/-- The square map is smooth. -/
theorem contDiff_squareMap : ContDiff ℝ ∞ squareMap := by
  have hm : ContDiff ℝ ∞ fun p : ℂ × ℂ => squareFactor p.1 :=
    contDiff_iff_contDiffAt.2 fun p => ((((contDiff_const.add
      (contDiff_const.mul (contDiff_fst.norm_sq ℝ))).contDiffAt).sqrt (by positivity)).add
        contDiffAt_const).sqrt (by positivity)
  exact ((contDiff_const.div (contDiff_const.mul hm) fun p =>
    mul_ne_zero two_ne_zero (squareFactor_pos _).ne').smul contDiff_fst).prodMk
      ((hm.div_const 2).smul (Complex.conjCLE.contDiff.comp contDiff_snd))

/-- The inverse of the square map is smooth. -/
theorem contDiff_squareInv : ContDiff ℝ ∞ squareInv := by
  have hm : ContDiff ℝ ∞ fun p : ℂ × ℂ => squareInvFactor p.1 :=
    ((contDiff_const.mul (contDiff_fst.norm_sq ℝ)).add contDiff_const).sqrt fun p => by positivity
  exact (((contDiff_const.mul hm).div_const _).smul contDiff_fst).prodMk
    ((contDiff_const.div hm fun p => (squareInvFactor_pos _).ne').smul
      (Complex.conjCLE.contDiff.comp contDiff_snd))

/-- The square of the first coordinate of the image. -/
theorem norm_sq_squareMap_fst (p : ℂ × ℂ) :
    ‖(squareMap p).1‖ ^ 2 = (√(1 + 3 * ‖p.1‖ ^ 2) - 1) / 4 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 1 + 3 * ‖p.1‖ ^ 2 by positivity)
  have hm : squareFactor p.1 ^ 2 = √(1 + 3 * ‖p.1‖ ^ 2) + 1 := sq_sqrt (by positivity)
  have h0 : (0 : ℝ) < √(1 + 3 * ‖p.1‖ ^ 2) + 1 := by positivity
  rw [squareMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    sq_sqrt (by norm_num), hm]
  field_simp
  linear_combination -4 * hs

/-- The square of the second coordinate of the image. -/
theorem norm_sq_squareMap_snd (p : ℂ × ℂ) :
    ‖(squareMap p).2‖ ^ 2 = (√(1 + 3 * ‖p.1‖ ^ 2) + 1) / 4 * ‖p.2‖ ^ 2 := by
  have hm : squareFactor p.1 ^ 2 = √(1 + 3 * ‖p.1‖ ^ 2) + 1 := sq_sqrt (by positivity)
  rw [squareMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, hm, Complex.norm_conj]
  norm_num

/-- The square map has the inverse. -/
theorem squareInv_squareMap (p : ℂ × ℂ) : squareInv (squareMap p) = p := by
  have hm : squareInvFactor (squareMap p).1 = squareFactor p.1 :=
    congrArg Real.sqrt (by rw [norm_sq_squareMap_fst]; ring)
  have h0 := (squareFactor_pos p.1).ne'
  rw [squareInv, hm]
  refine Prod.ext ?_ ?_
  · simp only [squareMap, smul_smul]
    rw [show 2 * squareFactor p.1 / √3 * (√3 / (2 * squareFactor p.1)) = 1 by field_simp, one_smul]
  · simp only [squareMap, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      ← mul_assoc, ← Complex.ofReal_mul]
    rw [show 2 / squareFactor p.1 * (squareFactor p.1 / 2) = 1 by field_simp, Complex.ofReal_one,
      one_mul]

/-- The inverse of the square map has the square map as inverse. -/
theorem squareMap_squareInv (q : ℂ × ℂ) : squareMap (squareInv q) = q := by
  have h0 := (squareInvFactor_pos q.1).ne'
  have hm : squareFactor (squareInv q).1 = squareInvFactor q.1 := by
    have hk : squareInvFactor q.1 ^ 2 = 4 * ‖q.1‖ ^ 2 + 2 := sq_sqrt (by positivity)
    have hn : ‖(squareInv q).1‖ ^ 2 = 4 * (4 * ‖q.1‖ ^ 2 + 2) / 3 * ‖q.1‖ ^ 2 := by
      rw [squareInv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow, hk,
        sq_sqrt (by norm_num)]
      norm_num
    rw [squareFactor, hn, show (1 : ℝ) + 3 * (4 * (4 * ‖q.1‖ ^ 2 + 2) / 3 * ‖q.1‖ ^ 2) =
      (4 * ‖q.1‖ ^ 2 + 1) ^ 2 by ring, sqrt_sq (by positivity), squareInvFactor, add_assoc]
    norm_num
  rw [squareMap, hm]
  refine Prod.ext ?_ ?_
  · simp only [squareInv, smul_smul]
    rw [show √3 / (2 * squareInvFactor q.1) * (2 * squareInvFactor q.1 / √3) = 1 by field_simp,
      one_smul]
  · simp only [squareInv, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.conj_conj,
      ← mul_assoc, ← Complex.ofReal_mul]
    rw [show squareInvFactor q.1 / 2 * (2 / squareInvFactor q.1) = 1 by field_simp,
      Complex.ofReal_one, one_mul]

/-- The square map is injective. -/
theorem injective_squareMap : Function.Injective squareMap :=
  Function.LeftInverse.injective squareInv_squareMap

/-- The differential of the square map is injective. -/
theorem injective_fderiv_squareMap (p : ℂ × ℂ) :
    Function.Injective (fderiv ℝ squareMap p) := by
  refine Function.LeftInverse.injective (g := fderiv ℝ squareInv (squareMap p)) fun v => ?_
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp p (contDiff_squareInv.differentiable (by simp) _)
      (contDiff_squareMap.differentiable (by simp) _),
    show squareInv ∘ squareMap = id from funext squareInv_squareMap, fderiv_id]
  rfl

/-- The height in the square. -/
theorem height_squareMap (p : ℂ × ℂ) :
    ‖(squareMap p).2‖ ^ 2 - ‖(squareMap p).1‖ ^ 2 =
      1 / 2 + (√(1 + 3 * ‖p.1‖ ^ 2) + 1) / 4 * (‖p.2‖ ^ 2 - 1) := by
  rw [norm_sq_squareMap_fst, norm_sq_squareMap_snd]
  ring

/-- The height of the square is at most one half exactly where the second disc is. -/
theorem height_squareMap_le_iff (p : ℂ × ℂ) :
    ‖(squareMap p).2‖ ^ 2 - ‖(squareMap p).1‖ ^ 2 ≤ 1 / 2 ↔ ‖p.2‖ ≤ 1 := by
  rw [height_squareMap]
  have h : (0 : ℝ) < (√(1 + 3 * ‖p.1‖ ^ 2) + 1) / 4 := by positivity
  constructor
  · intro hp
    have : ‖p.2‖ ^ 2 - 1 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) h
    nlinarith [norm_nonneg p.2]
  · intro hp
    nlinarith [mul_le_mul_of_nonneg_left
      (show ‖p.2‖ ^ 2 - 1 ≤ 0 by nlinarith [norm_nonneg p.2]) h.le]

/-- The first coordinate of the image is at most one half exactly where the first disc is. -/
theorem norm_squareMap_fst_le_iff (p : ℂ × ℂ) : ‖(squareMap p).1‖ ≤ 1 / 2 ↔ ‖p.1‖ ≤ 1 := by
  have hn := norm_sq_squareMap_fst p
  have hs := sq_sqrt (show (0 : ℝ) ≤ 1 + 3 * ‖p.1‖ ^ 2 by positivity)
  have h0 := sqrt_nonneg (1 + 3 * ‖p.1‖ ^ 2)
  have h1 := norm_nonneg (squareMap p).1
  have h2 := norm_nonneg p.1
  constructor <;> intro hp
  · have : √(1 + 3 * ‖p.1‖ ^ 2) ≤ 2 := by nlinarith
    nlinarith
  · have : √(1 + 3 * ‖p.1‖ ^ 2) ≤ 2 := by
      rw [sqrt_le_left (by norm_num)]
      nlinarith
    nlinarith

/-- The tube coordinates of a point of the square. -/
theorem handleTube_squareMap {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    (handleTube (squareMap p)).1 = (circleDir p.1, ((√3 / 4 * ‖p.1‖ : ℝ) : ℂ) * conj p.2) := by
  have h0 := squareFactor_pos p.1
  have hc : 0 < √3 / (2 * squareFactor p.1) := by positivity
  have hn : ‖(squareMap p).1‖ = √3 / (2 * squareFactor p.1) * ‖p.1‖ := by
    rw [squareMap, norm_smul, Real.norm_of_nonneg hc.le]
  refine Prod.ext (Circle.ext ?_) ?_
  · change ((circleDir (squareMap p).1 : Circle) : ℂ) = ((circleDir p.1 : Circle) : ℂ)
    refine (circleDir_coe (smul_ne_zero hc.ne' hp)).trans (Eq.trans ?_ (circleDir_coe hp).symm)
    have hn0 : ((‖p.1‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
    have hc0 : ((√3 / (2 * squareFactor p.1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    rw [show ‖(√3 / (2 * squareFactor p.1)) • p.1‖ = _ from hn, Complex.real_smul,
      Complex.ofReal_mul]
    field_simp
  · show (‖(squareMap p).1‖ : ℂ) * (squareMap p).2 = _
    rw [hn]
    simp only [squareMap, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
    ring

/-- Twice the fall is this root and the depth. -/
def cornerRoot (b a : ℝ) : ℝ := (b + √(b ^ 2 + a ^ 2 / 4)) / 2

/-- The fall of the cylinder under one half at the depth `b` and the distance `a` from its top. -/
def cornerDrop (b a : ℝ) : ℝ := a + (1 - a) * cornerRoot b a

/-- The root is at least the depth and is not negative. -/
theorem le_cornerRoot (b a : ℝ) : max b 0 ≤ cornerRoot b a := by
  have h := abs_le_sqrt (show b ^ 2 ≤ b ^ 2 + a ^ 2 / 4 by nlinarith [sq_nonneg a])
  unfold cornerRoot
  exact max_le (by linarith [le_abs_self b]) (by linarith [neg_abs_le b])

/-- The root is less than one. -/
theorem cornerRoot_lt_one {b a : ℝ} (hb : b ≤ 3 / 4) (ha : a ∈ Icc (0 : ℝ) 1) :
    cornerRoot b a < 1 := by
  have h : √(b ^ 2 + a ^ 2 / 4) < 2 - b := by
    rw [sqrt_lt' (by linarith)]
    nlinarith [mul_le_mul ha.2 ha.2 ha.1 zero_le_one]
  unfold cornerRoot
  linarith

/-- The root grows with the distance. -/
theorem cornerRoot_mono (b : ℝ) {a a' : ℝ} (ha : 0 ≤ a) (h : a ≤ a') :
    cornerRoot b a ≤ cornerRoot b a' := by
  have := sqrt_le_sqrt (show b ^ 2 + a ^ 2 / 4 ≤ b ^ 2 + a' ^ 2 / 4 by nlinarith)
  unfold cornerRoot
  linarith

/-- The fall at the top is the positive part of the depth. -/
theorem cornerDrop_zero (b : ℝ) : cornerDrop b 0 = max b 0 := by
  simp [cornerDrop, cornerRoot, sqrt_sq_eq_abs]
  rcases le_total b 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

/-- The fall at the bottom is one. -/
theorem cornerDrop_one (b : ℝ) : cornerDrop b 1 = 1 := by simp [cornerDrop]

/-- The fall is at least the positive part of the depth and at most one. -/
theorem cornerDrop_mem {b a : ℝ} (hb : b ≤ 3 / 4) (ha : a ∈ Icc (0 : ℝ) 1) :
    cornerDrop b a ∈ Icc (max b 0) 1 := by
  have h₁ := le_cornerRoot b a
  have h₂ := cornerRoot_lt_one hb ha
  have hm : max b 0 ≤ 1 := max_le (by linarith) zero_le_one
  unfold cornerDrop
  exact ⟨by nlinarith [ha.1, ha.2], by nlinarith [ha.1, ha.2]⟩

/-- The fall grows strictly with the distance. -/
theorem strictMonoOn_cornerDrop {b : ℝ} (hb : b ≤ 3 / 4) :
    StrictMonoOn (cornerDrop b) (Icc 0 1) := fun a ha a' ha' h => by
  have h₁ := cornerRoot_lt_one hb ha
  have h₂ := cornerRoot_mono b ha.1 h.le
  have h₃ : 0 < (a' - a) * (1 - cornerRoot b a) := mul_pos (by linarith) (by linarith)
  unfold cornerDrop
  nlinarith [mul_nonneg (sub_nonneg.2 ha'.2) (sub_nonneg.2 h₂)]

/-- The fall is smooth off the corner and its derivative in the distance is positive. -/
theorem contDiffAt_cornerDrop {b a : ℝ} (h : b ≠ 0 ∨ a ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cornerDrop q.1 q.2) (b, a) := by
  have h0 : b ^ 2 + a ^ 2 / 4 ≠ 0 := by
    rcases h with h | h <;> have := mul_self_pos.2 h <;> nlinarith
  exact contDiffAt_snd.add ((contDiffAt_const.sub contDiffAt_snd).mul
    ((contDiffAt_fst.add (((contDiffAt_fst.pow 2).add
      ((contDiffAt_snd.pow 2).div_const 4)).sqrt h0)).div_const 2))

/-- The derivative in the distance is positive. -/
theorem exists_hasDerivAt_cornerDrop {b a : ℝ} (hb : b ≤ 3 / 4) (ha : a ∈ Icc (0 : ℝ) 1)
    (h : b ≠ 0 ∨ a ≠ 0) : ∃ d, 0 < d ∧ HasDerivAt (cornerDrop b) d a := by
  have h0 : b ^ 2 + a ^ 2 / 4 ≠ 0 := by
    rcases h with h | h <;> have := mul_self_pos.2 h <;> nlinarith
  have hd := (hasDerivAt_id' a).add (((hasDerivAt_id' a).const_sub 1).mul
    (((((hasDerivAt_pow 2 a).div_const 4).const_add (b ^ 2)).sqrt h0).const_add b |>.div_const 2))
  refine ⟨_, ?_, hd⟩
  have h₁ := cornerRoot_lt_one hb ha
  unfold cornerRoot at h₁
  have h₂ : (0 : ℝ) ≤ (1 - a) * (a / 2 / (2 * √(b ^ 2 + a ^ 2 / 4)) / 2) := by
    have := ha.1
    exact mul_nonneg (sub_nonneg.2 ha.2) (by positivity)
  norm_num
  ring_nf at h₁ h₂ ⊢
  linarith

/-- The depth over a point of the tube, of squared length `t`. -/
def depthProfile (t : ℝ) : ℝ := -1 + (7 / 4 - 4 * t) * smoothTransition (2 - 2 * t)

/-- The depth is smooth. -/
theorem contDiff_depthProfile : ContDiff ℝ ∞ depthProfile :=
  contDiff_const.add ((contDiff_const.sub (contDiff_const.mul contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

/-- Outside the tube the depth is minus one. -/
theorem depthProfile_of_one_le {t : ℝ} (ht : 1 ≤ t) : depthProfile t = -1 := by
  rw [depthProfile, smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- The depth is at most three quarters. -/
theorem depthProfile_le {t : ℝ} (ht : 0 ≤ t) : depthProfile t ≤ 3 / 4 := by
  have h₁ := smoothTransition.nonneg (2 - 2 * t)
  have h₂ := smoothTransition.le_one (2 - 2 * t)
  unfold depthProfile
  nlinarith

/-- Where the depth is not negative it is linear. -/
theorem depthProfile_nonneg_iff (t : ℝ) : 0 ≤ depthProfile t ↔ t ≤ 3 / 16 := by
  constructor
  · intro h
    unfold depthProfile at h
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [smoothTransition.one_of_one_le (by linarith)] at h
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (show 7 / 4 - 4 * t ≤ 0 by linarith)
        (smoothTransition.nonneg (2 - 2 * t))
      linarith
  · intro ht
    rw [depthProfile, smoothTransition.one_of_one_le (by linarith)]
    linarith

/-- The depth near the core. -/
theorem depthProfile_of_le {t : ℝ} (ht : t ≤ 1 / 2) : depthProfile t = 3 / 4 - 4 * t := by
  rw [depthProfile, smoothTransition.one_of_one_le (by linarith)]
  ring

end FloerTheory.NegativeDefinite.Trace

end
