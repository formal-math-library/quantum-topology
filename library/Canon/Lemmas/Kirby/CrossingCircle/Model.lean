/-
The twist of a model solid cylinder that switches a crossing of two antiparallel strands.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# The twist at a crossing circle

In `ℝ × ℂ` the crossing circle is `u = 0`, `‖z‖ = 3`, and two strands run along the lines `z = 1`
and `z = -1`.  Seen through the shear `z ↦ z (1 + u i)` they are two skew lines, the first above
the second over the crossing at `u = 0`.  The factor `twistFactor u = (h u + u i) / (1 + u i)`,
with a height profile `h` that is `1` for `1 ≤ |u|` and `-1` near `0`, turns once around `0`, and
the twist multiplies the disc `‖z‖ ≤ 2` at height `u` by its phase and shrinks the middle of
the disc to its modulus.  So it carries the strands to `± twistFactor u`, which are sheared to the
lines `± (h u + u i)` with the crossing switched and the same projection along the real part.

Outside the middle the turn returns to `1`; together it turns once around the crossing circle
in the half plane of `u` and `‖z‖`.  So the twist is a bijection that fixes the crossing circle and
is smooth with injective derivative off it.

## Main definitions

* `Kirby.CrossingCircle.switchProfile`: the height profile `h`.
* `Kirby.CrossingCircle.twistFactor`: the multiplier of the strands.
* `Kirby.CrossingCircle.turn`: the turn of the circles about the axis.
* `Kirby.CrossingCircle.crossingCircle`: the crossing circle.
* `Kirby.CrossingCircle.twist`: the twist.

## Main results

* `Kirby.CrossingCircle.twist_strand`: the images of the strands.
* `Kirby.CrossingCircle.bijective_twist`, `Kirby.CrossingCircle.contDiffAt_twist`,
  `Kirby.CrossingCircle.fderiv_twist_injective`: the twist is a diffeomorphism off the circle.
-/

open Set Filter Complex
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Kirby.CrossingCircle

/-- The height of the first strand over the middle of the two: `1` for `1 ≤ |u|` and `-1` for
`|u| ≤ 1 / 2`. -/
def switchProfile (u : ℝ) : ℝ :=
  2 * Real.smoothTransition ((u ^ 2 - 1 / 4) / (3 / 4)) - 1

/-- The profile is smooth. -/
theorem contDiff_switchProfile : ContDiff ℝ ∞ switchProfile :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))).sub contDiff_const

/-- Away from the crossing the strand keeps its height. -/
theorem switchProfile_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : switchProfile u = 1 := by
  rw [switchProfile, Real.smoothTransition.one_of_one_le]
  · norm_num
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs u, abs_nonneg u]

/-- Near the crossing the strand has passed to the other side. -/
theorem switchProfile_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) : switchProfile u = -1 := by
  rw [switchProfile, Real.smoothTransition.zero_of_nonpos]
  · norm_num
  · apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    nlinarith [sq_abs u, abs_nonneg u]

/-- The profile lies between `-1` and `1`. -/
theorem abs_switchProfile_le_one (u : ℝ) : |switchProfile u| ≤ 1 := by
  rw [switchProfile, abs_le]
  constructor <;> linarith [Real.smoothTransition.nonneg ((u ^ 2 - 1 / 4) / (3 / 4)),
    Real.smoothTransition.le_one ((u ^ 2 - 1 / 4) / (3 / 4))]

/-- The sheared position of the first strand after the switch. -/
theorem switchPoint_ne_zero (u : ℝ) : (switchProfile u : ℂ) + u * I ≠ 0 := fun h => by
  have hu : u = 0 := by simpa using congrArg Complex.im h
  have := congrArg Complex.re h
  simp [hu, switchProfile_of_abs_le] at this

/-- The sheared position of the first strand before the switch. -/
theorem shearPoint_ne_zero (u : ℝ) : 1 + (u : ℂ) * I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The multiplier that carries the first strand to its switched position. -/
def twistFactor (u : ℝ) : ℂ := ((switchProfile u : ℂ) + u * I) / (1 + (u : ℂ) * I)

/-- The multiplier does not vanish. -/
theorem twistFactor_ne_zero (u : ℝ) : twistFactor u ≠ 0 :=
  div_ne_zero (switchPoint_ne_zero u) (shearPoint_ne_zero u)

/-- In the shear the first strand goes to its switched position. -/
theorem twistFactor_mul_shearPoint (u : ℝ) :
    twistFactor u * (1 + (u : ℂ) * I) = (switchProfile u : ℂ) + u * I :=
  div_mul_cancel₀ _ (shearPoint_ne_zero u)

/-- Away from the crossing the multiplier is `1`. -/
theorem twistFactor_of_one_le {u : ℝ} (hu : 1 ≤ |u|) : twistFactor u = 1 := by
  rw [twistFactor, switchProfile_of_one_le hu, ofReal_one, div_self (shearPoint_ne_zero u)]

/-- The switched strand is no further from the middle than the strand. -/
theorem norm_twistFactor_le_one (u : ℝ) : ‖twistFactor u‖ ≤ 1 := by
  rw [twistFactor, norm_div, div_le_one (norm_pos_iff.2 (shearPoint_ne_zero u)), Complex.norm_def,
    Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [normSq_apply, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, add_im, mul_im,
    one_re, one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  nlinarith [sq_abs (switchProfile u), abs_switchProfile_le_one u, abs_nonneg (switchProfile u)]

/-- The multiplier is smooth. -/
theorem contDiff_twistFactor : ContDiff ℝ ∞ twistFactor := by
  have hu : ContDiff ℝ ∞ fun u : ℝ => (u : ℂ) * I := ofRealCLM.contDiff.mul contDiff_const
  exact ((ofRealCLM.contDiff.comp contDiff_switchProfile).add hu).mul
    ((contDiff_const.add hu).inv shearPoint_ne_zero)

/-- The part of the radial cut-off that depends on the square of the radius: `1` up to `6 / 5`
and `0` from `9 / 5` on. -/
def cutoff (q : ℝ) : ℝ := Real.smoothTransition ((9 / 5 - q) / (3 / 5))

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem antitone_cutoff : Antitone cutoff := fun a b hab =>
  Real.smoothTransition.monotone (by gcongr)

theorem cutoff_of_le {q : ℝ} (hq : q ≤ 6 / 5) : cutoff q = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem cutoff_of_ge {q : ℝ} (hq : 9 / 5 ≤ q) : cutoff q = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

/-- The factor by which the twist shrinks the circle of squared radius `q` at height `u`. -/
def shrink (u q : ℝ) : ℝ := 1 - (1 - ‖twistFactor u‖) * cutoff q

theorem shrink_pos (u q : ℝ) : 0 < shrink u q := by
  have h1 : 0 ≤ cutoff q := Real.smoothTransition.nonneg _
  have h2 : cutoff q ≤ 1 := Real.smoothTransition.le_one _
  have h3 := norm_pos_iff.2 (twistFactor_ne_zero u)
  unfold shrink
  nlinarith [norm_twistFactor_le_one u]

theorem shrink_le_one (u q : ℝ) : shrink u q ≤ 1 := by
  have h1 : 0 ≤ cutoff q := Real.smoothTransition.nonneg _
  unfold shrink
  nlinarith [norm_twistFactor_le_one u]

theorem monotone_shrink (u : ℝ) : Monotone (shrink u) := fun a b hab => by
  unfold shrink
  nlinarith [norm_twistFactor_le_one u, antitone_cutoff hab]

theorem contDiff_shrink : ContDiff ℝ ∞ fun p : ℝ × ℝ => shrink p.1 p.2 :=
  contDiff_const.sub ((contDiff_const.sub
    (contDiff_twistFactor.norm ℝ twistFactor_ne_zero |>.comp contDiff_fst)).mul
      (contDiff_cutoff.comp contDiff_snd))

/-- The shrunk radius grows strictly with the radius. -/
theorem strictMonoOn_mul_shrink (u : ℝ) :
    StrictMonoOn (fun r => r * shrink u (r ^ 2)) (Ici 0) := fun a ha b _ hab => by
  have ha' : (0 : ℝ) ≤ a := ha
  have h := monotone_shrink u (pow_le_pow_left₀ ha' hab.le 2)
  nlinarith [shrink_pos u (b ^ 2)]

/-- The phase by which the twist turns the disc at height `u`. -/
def phase (u : ℝ) : ℂ := twistFactor u / (‖twistFactor u‖ : ℂ)

theorem norm_phase (u : ℝ) : ‖phase u‖ = 1 := by
  rw [phase, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 (twistFactor_ne_zero u))]

theorem phase_ne_zero (u : ℝ) : phase u ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_phase u).trans_ne one_ne_zero)

theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  contDiff_twistFactor.mul ((ofRealCLM.contDiff.comp
    (contDiff_twistFactor.norm ℝ twistFactor_ne_zero)).inv fun u =>
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 (twistFactor_ne_zero u)))

/-- An odd profile: `x` for `|x| ≤ 1 / 2` and the sign of `x` for `1 ≤ |x|`. -/
def clampProfile (x : ℝ) : ℝ :=
  x / √(1 + Real.smoothTransition ((x ^ 2 - 1 / 4) / (3 / 4)) * (x ^ 2 - 1))

private theorem clampProfile_denom_pos (x : ℝ) :
    0 < 1 + Real.smoothTransition ((x ^ 2 - 1 / 4) / (3 / 4)) * (x ^ 2 - 1) := by
  have h0 := Real.smoothTransition.nonneg ((x ^ 2 - 1 / 4) / (3 / 4))
  have h1 := Real.smoothTransition.le_one ((x ^ 2 - 1 / 4) / (3 / 4))
  rcases le_or_gt (x ^ 2) (1 / 4) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]
    norm_num
  · nlinarith

theorem contDiff_clampProfile : ContDiff ℝ ∞ clampProfile := by
  have hden : ContDiff ℝ ∞ fun x : ℝ =>
      1 + Real.smoothTransition ((x ^ 2 - 1 / 4) / (3 / 4)) * (x ^ 2 - 1) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)).mul
        ((contDiff_id.pow 2).sub contDiff_const))
  exact contDiff_id.div (hden.sqrt fun x => (clampProfile_denom_pos x).ne')
    fun x => (Real.sqrt_pos.2 (clampProfile_denom_pos x)).ne'

theorem clampProfile_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : clampProfile x = x := by
  rw [clampProfile, Real.smoothTransition.zero_of_nonpos]
  · simp
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x, abs_nonneg x]) (by norm_num)

theorem clampProfile_of_one_le {x : ℝ} (hx : 1 ≤ |x|) : clampProfile x = x / |x| := by
  rw [clampProfile, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs x]),
    show 1 + 1 * (x ^ 2 - 1) = x ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- The share of the identity in the turn of the circle of squared radius `q`: `0` up to `4`,
`1` from `14` on and affine near the crossing circle `q = 9`. -/
def outerShare (q : ℝ) : ℝ := (1 + clampProfile ((q - 9) / 4)) / 2

theorem contDiff_outerShare : ContDiff ℝ ∞ outerShare :=
  (contDiff_const.add (contDiff_clampProfile.comp
    ((contDiff_id.sub contDiff_const).div_const _))).div_const _

theorem outerShare_of_le {q : ℝ} (hq : q ≤ 4) : outerShare q = 0 := by
  have h : (q - 9) / 4 < 0 := by linarith
  rw [outerShare, clampProfile_of_one_le (by rw [abs_of_neg h]; linarith), abs_of_neg h,
    div_neg, div_self h.ne]
  norm_num

theorem outerShare_of_ge {q : ℝ} (hq : 14 ≤ q) : outerShare q = 1 := by
  have h : 0 < (q - 9) / 4 := by linarith
  rw [outerShare, clampProfile_of_one_le (by rw [abs_of_pos h]; linarith), abs_of_pos h,
    div_self h.ne']
  norm_num

/-- The share is one half on the crossing circle alone. -/
theorem eq_of_outerShare_eq_half {q : ℝ} (h : outerShare q = 1 / 2) : q = 9 := by
  have h' : clampProfile ((q - 9) / 4) = 0 := by rw [outerShare] at h; linarith
  rw [clampProfile, div_eq_zero_iff] at h'
  have := h'.resolve_right (Real.sqrt_pos.2 (clampProfile_denom_pos _)).ne'
  linarith

/-- The turn of the circle of squared radius `q` at height `u`, before it is normalised. -/
def turnVec (u q : ℝ) : ℂ := (outerShare q : ℂ) + ((1 - outerShare q : ℝ) : ℂ) * phase u

theorem contDiff_turnVec : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnVec p.1 p.2 :=
  (ofRealCLM.contDiff.comp (contDiff_outerShare.comp contDiff_snd)).add
    ((ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_outerShare.comp contDiff_snd))).mul
      (contDiff_phase.comp contDiff_fst))

/-- The phase is `-1` at the crossing alone. -/
theorem eq_zero_of_phase_eq_neg_one {u : ℝ} (h : phase u = -1) : u = 0 := by
  rw [phase, div_eq_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (twistFactor_ne_zero u)))] at h
  have h' := twistFactor_mul_shearPoint u
  rw [h] at h'
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  by_contra hu
  have hnorm : ‖twistFactor u‖ = -1 :=
    mul_right_cancel₀ hu (by linarith : ‖twistFactor u‖ * u = -1 * u)
  linarith [norm_nonneg (twistFactor u)]

/-- The turn degenerates on the crossing circle alone. -/
theorem turnVec_eq_zero {u q : ℝ} (h : turnVec u q = 0) : u = 0 ∧ q = 9 := by
  have h' : ((1 - outerShare q : ℝ) : ℂ) * phase u = -(outerShare q : ℂ) := by
    rw [turnVec] at h
    linear_combination h
  have hn := congrArg norm h'
  rw [norm_mul, norm_neg, norm_phase, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_eq_abs] at hn
  have hhalf : outerShare q = 1 / 2 := by rcases hn with hn | hn <;> linarith
  refine ⟨eq_zero_of_phase_eq_neg_one ?_, eq_of_outerShare_eq_half hhalf⟩
  rw [hhalf] at h'
  push_cast at h'
  linear_combination 2 * h'

open Classical in
/-- The turn of the circle of squared radius `q` at height `u`: `phase u` near the middle, `1`
far out and away from the crossing, turning once around the crossing circle. -/
def turn (u q : ℝ) : ℂ :=
  if turnVec u q = 0 then 1 else turnVec u q / (‖turnVec u q‖ : ℂ)

theorem norm_turn (u q : ℝ) : ‖turn u q‖ = 1 := by
  rw [turn]
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

theorem turn_ne_zero (u q : ℝ) : turn u q ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_turn u q).trans_ne one_ne_zero)

theorem turn_of_le (u : ℝ) {q : ℝ} (hq : q ≤ 4) : turn u q = phase u := by
  have h : turnVec u q = phase u := by simp [turnVec, outerShare_of_le hq]
  rw [turn, if_neg (h ▸ phase_ne_zero u), h, norm_phase, ofReal_one, div_one]

theorem turn_of_ge (u : ℝ) {q : ℝ} (hq : 14 ≤ q) : turn u q = 1 := by
  simp [turn, turnVec, outerShare_of_ge hq]

theorem turn_of_one_le {u : ℝ} (hu : 1 ≤ |u|) (q : ℝ) : turn u q = 1 := by
  simp [turn, turnVec, phase, twistFactor_of_one_le hu]

/-- The turn is smooth off the crossing circle. -/
theorem contDiffAt_turn {p : ℝ × ℝ} (h : p ≠ (0, 9)) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => turn x.1 x.2) p := by
  have hne : turnVec p.1 p.2 ≠ 0 := fun h0 => h (Prod.ext (turnVec_eq_zero h0).1
    (turnVec_eq_zero h0).2)
  have hV := contDiff_turnVec.contDiffAt (x := p)
  have hev : (fun x : ℝ × ℝ => turn x.1 x.2) =ᶠ[𝓝 p]
      fun x => turnVec x.1 x.2 / (‖turnVec x.1 x.2‖ : ℂ) := by
    filter_upwards [hV.continuousAt.eventually_ne hne] with x hx
    exact if_neg hx
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact hV.mul ((ofRealCLM.contDiff.contDiffAt.comp p (hV.norm ℝ hne)).inv
    (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)))

/-- The crossing circle in the window. -/
def crossingCircle : Set (ℝ × ℂ) := {p | p.1 = 0 ∧ ‖p.2‖ = 3}

/-- The twist: the circle of radius `r` at height `u` is shrunk by `shrink u (r ^ 2)` and turned
by `turn u (r ^ 2)`. -/
def twist (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, (shrink p.1 (‖p.2‖ ^ 2) : ℂ) * (turn p.1 (‖p.2‖ ^ 2) * p.2))

@[simp] theorem twist_fst (p : ℝ × ℂ) : (twist p).1 = p.1 := rfl

theorem norm_twist (p : ℝ × ℂ) : ‖(twist p).2‖ = ‖p.2‖ * shrink p.1 (‖p.2‖ ^ 2) := by
  rw [twist, norm_mul, norm_mul, norm_turn, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (shrink_pos _ _), one_mul, mul_comm]

theorem norm_twist_le (p : ℝ × ℂ) : ‖(twist p).2‖ ≤ ‖p.2‖ := by
  rw [norm_twist]
  exact mul_le_of_le_one_right (norm_nonneg _) (shrink_le_one _ _)

/-- Far out nothing moves. -/
theorem twist_of_le_norm {p : ℝ × ℂ} (h : 4 ≤ ‖p.2‖) : twist p = p := by
  have h16 : 16 ≤ ‖p.2‖ ^ 2 := by nlinarith
  rw [twist, shrink, cutoff_of_ge (by linarith), turn_of_ge _ (by linarith)]
  simp

/-- Away from the crossing nothing moves. -/
theorem twist_of_one_le {p : ℝ × ℂ} (h : 1 ≤ |p.1|) : twist p = p := by
  rw [twist, shrink, twistFactor_of_one_le h, turn_of_one_le h]
  simp

/-- A strand `z = σ` with `σ` of modulus one goes to `σ * twistFactor u`. -/
theorem twist_strand (u : ℝ) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    twist (u, σ) = (u, σ * twistFactor u) := by
  rw [twist, hσ, one_pow, shrink, cutoff_of_le (by norm_num), turn_of_le _ (by norm_num), phase]
  have h : (‖twistFactor u‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (twistFactor_ne_zero u))
  refine Prod.ext rfl ?_
  simp only [mul_one, sub_sub_cancel]
  field_simp

/-- The twist fixes the crossing circle. -/
theorem twist_of_mem_crossingCircle {p : ℝ × ℂ} (h : p ∈ crossingCircle) : twist p = p := by
  have hq : ‖p.2‖ ^ 2 = 9 := by rw [h.2]; norm_num
  have hv : turnVec 0 9 = 0 := by
    have h2 : outerShare 9 = 1 / 2 := by simp [outerShare, clampProfile]
    have h3 : phase 0 = -1 := by simp [phase, twistFactor, switchProfile_of_abs_le]
    simp [turnVec, h2, h3]
    norm_num
  rw [twist, hq, h.1, turn, if_pos hv, shrink, cutoff_of_ge (by norm_num)]
  exact Prod.ext h.1.symm (by simp)

theorem twist_injective : Function.Injective twist := fun p q h => by
  have h1 : p.1 = q.1 := by simpa using congrArg Prod.fst h
  have hn := congrArg (fun x : ℝ × ℂ => ‖x.2‖) h
  simp only [norm_twist, ← h1] at hn
  have hr : ‖p.2‖ = ‖q.2‖ :=
    (strictMonoOn_mul_shrink p.1).injOn (norm_nonneg p.2) (norm_nonneg q.2) hn
  have h2 := congrArg Prod.snd h
  simp only [twist, ← h1, ← hr] at h2
  exact Prod.ext h1 (mul_left_cancel₀ (turn_ne_zero _ _)
    (mul_left_cancel₀ (ofReal_ne_zero.2 (shrink_pos _ _).ne') h2))

theorem twist_surjective : Function.Surjective twist := fun ⟨u, w⟩ => by
  let f : ℝ → ℝ := fun r => r * shrink u (r ^ 2)
  have hpair : Continuous fun r : ℝ => ((u, r ^ 2) : ℝ × ℝ) :=
    continuous_const.prodMk (continuous_pow 2)
  have hshrink : Continuous ((fun p : ℝ × ℝ => shrink p.1 p.2) ∘ fun r => (u, r ^ 2)) :=
    contDiff_shrink.continuous.comp hpair
  have hf : Continuous f := continuous_id'.mul hshrink
  set R := max ‖w‖ 2
  have hR : f R = R := by
    show R * shrink u (R ^ 2) = R
    rw [shrink, cutoff_of_ge (by nlinarith [le_max_right ‖w‖ 2])]
    ring
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc ((norm_nonneg w).trans (le_max_left _ 2))
    hf.continuousOn (show ‖w‖ ∈ Icc (f 0) (f R) by
      rw [hR]; exact ⟨by simp [f], le_max_left _ _⟩)
  have hs : (shrink u (r ^ 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 (shrink_pos _ _).ne'
  refine ⟨(u, w / (turn u (r ^ 2) * (shrink u (r ^ 2) : ℂ))), ?_⟩
  have hn : ‖w / (turn u (r ^ 2) * (shrink u (r ^ 2) : ℂ))‖ = r := by
    rw [norm_div, norm_mul, norm_turn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (shrink_pos _ _), one_mul, div_eq_iff (shrink_pos _ _).ne']
    exact hfr.symm
  rw [twist, hn]
  refine Prod.ext rfl ?_
  have := turn_ne_zero u (r ^ 2)
  field_simp

theorem bijective_twist : Function.Bijective twist := ⟨twist_injective, twist_surjective⟩

theorem turnPair_ne {p : ℝ × ℂ} (h : p ∉ crossingCircle) :
    ((p.1, ‖p.2‖ ^ 2) : ℝ × ℝ) ≠ (0, 9) := fun e => by
  simp only [Prod.mk.injEq] at e
  exact h ⟨e.1, by nlinarith [norm_nonneg p.2]⟩

/-- The twist is smooth off the crossing circle. -/
theorem contDiffAt_twist {p : ℝ × ℂ} (h : p ∉ crossingCircle) : ContDiffAt ℝ ∞ twist p := by
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℂ => ((x.1, ‖x.2‖ ^ 2) : ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.norm_sq ℝ)
  exact contDiffAt_fst.prodMk ((ofRealCLM.contDiff.contDiffAt.comp p
    (contDiff_shrink.comp hp).contDiffAt).mul
      ((ContDiffAt.comp (g := fun x : ℝ × ℝ => turn x.1 x.2) p
        (contDiffAt_turn (turnPair_ne h)) hp.contDiffAt).mul contDiffAt_snd))

/-- The derivative of the twist is injective off the crossing circle. -/
theorem fderiv_twist_injective {p : ℝ × ℂ} (h : p ∉ crossingCircle) :
    Function.Injective (fderiv ℝ twist p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, z⟩ := p
  obtain ⟨du, w⟩ := v
  have hline : HasDerivAt (fun s : ℝ => ((u, z) : ℝ × ℂ) + s • (du, w)) (du, w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((du, w) : ℝ × ℂ)).const_add (u, z)
  have hcomp : HasDerivAt (fun s : ℝ => twist ((u, z) + s • (du, w))) 0 0 := by
    have hF : HasFDerivAt twist (fderiv ℝ twist (u, z)) ((u, z) + (0 : ℝ) • (du, w)) := by
      simpa using ((contDiffAt_twist h).differentiableAt (by simp)).hasFDerivAt
    simpa [Function.comp_def, hv] using hF.comp_hasDerivAt (0 : ℝ) hline
  obtain rfl : du = 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (twist ((u, z) + s • (du, w))).1) 0 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    have h2 : HasDerivAt (fun s : ℝ => u + s * du) du 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add u
    exact h2.unique (by simpa using h1)
  have hz : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  set G := fun q => shrink u q with hG
  set T := fun q => turn u q with hT
  have hGd : HasDerivAt G (deriv G (‖z‖ ^ 2)) (‖z + (0 : ℝ) • w‖ ^ 2) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_shrink.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) (‖z‖ ^ 2)).hasDerivAt
  have hTd : HasDerivAt T (deriv T (‖z‖ ^ 2)) (‖z + (0 : ℝ) • w‖ ^ 2) := by
    rw [zero_smul, add_zero]
    exact (((contDiffAt_turn (turnPair_ne h)).comp (‖z‖ ^ 2)
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)).hasDerivAt
  set d := 2 * ⟪z, w⟫ with hdd
  have hn2 : HasDerivAt (fun s : ℝ => ‖z + s • w‖ ^ 2) d 0 := by
    have h1 := hz.norm_sq
    rw [zero_smul, add_zero] at h1
    exact h1
  have hq : HasDerivAt (fun s : ℝ => G (‖z + s • w‖ ^ 2)) (deriv G (‖z‖ ^ 2) * d) 0 := by
    simpa [Function.comp_def] using hGd.comp (0 : ℝ) hn2
  have hq' : HasDerivAt (fun s : ℝ => T (‖z + s • w‖ ^ 2)) (d • deriv T (‖z‖ ^ 2)) 0 := by
    simpa [Function.comp_def] using hTd.scomp (0 : ℝ) hn2
  have hG' : 0 ≤ deriv G (‖z‖ ^ 2) := (monotone_shrink u).deriv_nonneg
  have hprod : HasDerivAt
      (fun s : ℝ => (G (‖z + s • w‖ ^ 2) : ℂ) * (T (‖z + s • w‖ ^ 2) * (z + s • w)))
      (((deriv G (‖z‖ ^ 2) * d : ℝ) : ℂ) * (T (‖z‖ ^ 2) * z) +
        (G (‖z‖ ^ 2) : ℂ) * ((d • deriv T (‖z‖ ^ 2)) * z + T (‖z‖ ^ 2) * w)) 0 := by
    simpa using hq.ofReal_comp.fun_mul (hq'.fun_mul hz)
  have h0 := hprod.unique (by
    simpa [Function.comp_def, twist, G, T] using
      (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp)
  -- the turn moves at right angles to itself
  have hperp : ⟪T (‖z‖ ^ 2), deriv T (‖z‖ ^ 2)⟫ = 0 := by
    have h1 : HasDerivAt (fun q => ‖T q‖ ^ 2) (2 * ⟪T (‖z‖ ^ 2), deriv T (‖z‖ ^ 2)⟫) (‖z‖ ^ 2) := by
      rw [zero_smul, add_zero] at hTd
      exact hTd.norm_sq
    have h2 : (fun q => ‖T q‖ ^ 2) = fun _ => (1 : ℝ) := funext fun q => by simp [T, norm_turn]
    rw [h2] at h1
    linarith [h1.unique (hasDerivAt_const _ _)]
  have hmul : ∀ a b c : ℂ, ⟪a * c, b * c⟫ = ‖c‖ ^ 2 * ⟪a, b⟫ := fun a b c => by
    simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hleft : ∀ a b c : ℂ, ⟪c * a, c * b⟫ = ‖c‖ ^ 2 * ⟪a, b⟫ := fun a b c => by
    rw [mul_comm c a, mul_comm c b, hmul]
  have hpos := shrink_pos u (‖z‖ ^ 2)
  have hzw : ⟪z, w⟫ = 0 := by
    have hin := congrArg (fun x => ⟪T (‖z‖ ^ 2) * z, x⟫) h0
    simp only [← Complex.real_smul, smul_mul_assoc, smul_add, smul_smul, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right, hmul, hleft, hperp]
      at hin
    rw [show ‖T (‖z‖ ^ 2)‖ = 1 from norm_turn _ _, hdd] at hin
    have : ⟪z, w⟫ * (2 * deriv G (‖z‖ ^ 2) * ‖z‖ ^ 2 + G (‖z‖ ^ 2)) = 0 := by
      rw [← hin]; ring
    refine (mul_eq_zero.1 this).resolve_right ?_
    have : 0 ≤ 2 * deriv G (‖z‖ ^ 2) * ‖z‖ ^ 2 := by positivity
    simp only [G] at this ⊢
    linarith
  simp only [hdd, hzw, mul_zero, zero_smul, zero_mul, ofReal_zero, zero_add] at h0
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd (ofReal_eq_zero.1 h1) hpos.ne'
  · rw [(mul_eq_zero.1 h1).resolve_left (turn_ne_zero _ _)]
    rfl

end Kirby.CrossingCircle

end
