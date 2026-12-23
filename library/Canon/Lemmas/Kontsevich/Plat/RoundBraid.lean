import Canon.Lemmas.Kontsevich.Plat.ProfileLoop
import Canon.Lemmas.Knot.AffineFamily

/-!
# The round closed braid with horizontal axis

The closed braid of a word, which winds around the vertical axis with its slots at different
distances from the axis, is isotopic to a closed braid that winds around a horizontal axis, with
its slots side by side along the axis: every strand runs on circles of radius about `R` in
vertical planes, upwards on one side of the axis and downwards on the other, and the whole word is
performed on the ascending side, while the height goes from `-1` to `1`, the depth in the braid
being an affine function of the height there.

## Main definitions

* `Kontsevich.Plat.sineStep`: a smooth step that is the sine near `0`.
* `Kontsevich.Plat.roundProfile`: the depth in the braid as a function of the angle of one turn.
* `Kontsevich.Plat.roundStrand w R k θ`: the point `x + y i` of the picture plane of the strand
  from the slot `k` at the angle `θ`.

## Main results

* `Kontsevich.Plat.roundStrand_of_asc`, `Kontsevich.Plat.roundStrand_of_desc`: the strands on the
  ascending and on the descending half of a turn.
* `Kontsevich.Plat.exists_isotopicB_horizontal`: a loop of configurations homotopic to that of a
  closed braid gives, after a quarter turn of the page, an isotopic link around a horizontal axis.
* `Kontsevich.Plat.exists_isotopicB_round`, `Kontsevich.Plat.exists_isotopicB_round_sin`: the
  closed braid of a word is isotopic to the round closed braid with horizontal axis, with the
  axis along the first or along the second coordinate axis.
* `Kontsevich.Plat.roundStrand_im_eq_zero`: outside the window of the word the strands rest.
-/

open scoped ContDiff Manifold

open Braid

noncomputable section

namespace Kontsevich

namespace Plat

variable {n : ℕ}

/-! ### A smooth step through the sine -/

/-- A smooth function that is the sine on `[-π/4, π/4]`, is `1` from `π/2` on and `-1` up to
`-π/2`, and in between lies between the sine and these values. -/
def sineStep (x : ℝ) : ℝ :=
  Real.sin x * (1 - Real.smoothTransition (4 * x / Real.pi - 1) -
      Real.smoothTransition (-(4 * x) / Real.pi - 1)) +
    Real.smoothTransition (4 * x / Real.pi - 1) - Real.smoothTransition (-(4 * x) / Real.pi - 1)

theorem contDiff_sineStep : ContDiff ℝ ∞ sineStep := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (4 * x / Real.pi - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (-(4 * x) / Real.pi - 1) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).neg.div_const _).sub contDiff_const)
  exact (((Real.contDiff_sin.mul ((contDiff_const.sub h1).sub h2)).add h1).sub h2)

/-- Near `0` the step is the sine. -/
theorem sineStep_of_abs_le {x : ℝ} (hx : |x| ≤ Real.pi / 4) : sineStep x = Real.sin x := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  have e1 : Real.smoothTransition (4 * x / Real.pi - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_one hpi]
    linarith
  have e2 : Real.smoothTransition (-(4 * x) / Real.pi - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos, div_le_one hpi]
    linarith
  simp [sineStep, e1, e2]

/-- The sine of `π / 4` is at least `1 / 2`. -/
theorem half_le_sin_pi_div_four : (1 : ℝ) / 2 ≤ Real.sin (Real.pi / 4) := by
  rw [Real.sin_pi_div_four]
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- From `π / 4` on the step is at least `1 / 2`. -/
theorem half_le_sineStep {x : ℝ} (hx : Real.pi / 4 ≤ x) : 1 / 2 ≤ sineStep x := by
  have hpi := Real.pi_pos
  have e2 : Real.smoothTransition (-(4 * x) / Real.pi - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have : -(4 * x) / Real.pi ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpi.le
    linarith
  have h0 := Real.smoothTransition.nonneg (4 * x / Real.pi - 1)
  have h1 := Real.smoothTransition.le_one (4 * x / Real.pi - 1)
  rcases le_total x (Real.pi / 2) with hle | hle
  · have hs : Real.sin (Real.pi / 4) ≤ Real.sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hle hx
    have hs1 := Real.sin_le_one x
    have := half_le_sin_pi_div_four
    simp only [sineStep, e2]
    nlinarith
  · have e1 : Real.smoothTransition (4 * x / Real.pi - 1) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      rw [le_sub_iff_add_le, le_div_iff₀ hpi]
      linarith
    simp only [sineStep, e1, e2]
    norm_num

/-- Up to `-π / 4` the step is at most `-1 / 2`. -/
theorem sineStep_le_neg_half {x : ℝ} (hx : x ≤ -(Real.pi / 4)) : sineStep x ≤ -(1 / 2) := by
  have h := half_le_sineStep (x := -x) (by linarith)
  have hodd : sineStep (-x) = -sineStep x := by
    simp only [sineStep, Real.sin_neg, neg_neg, mul_neg]
    ring
  linarith

/-! ### The depth profile of the round closed braid -/

/-- The depth in a braid of length `l` at the angle `s` of a turn of the round closed braid of
radius `R`: the turn starts at the bottom, and while the height `-R cos s` goes from `-1` to `1`
on the ascending side the depth `l (1 - R cos s) / 2` goes from `0` to `l`. -/
def roundProfile (l R s : ℝ) : ℝ :=
  l * (1 + R * sineStep (s - Real.pi / 2)) / 2

theorem contDiff_roundProfile (l R : ℝ) : ContDiff ℝ ∞ (roundProfile l R) :=
  (contDiff_const.mul (contDiff_const.add (contDiff_const.mul
    (contDiff_sineStep.comp (contDiff_id.sub contDiff_const))))).div_const _

/-- In the first eighth of the turn the depth is not positive. -/
theorem roundProfile_nonpos {l R s : ℝ} (hl : 0 ≤ l) (hR : 2 ≤ R) (hs : s ≤ Real.pi / 4) :
    roundProfile l R s ≤ 0 := by
  have h := sineStep_le_neg_half (x := s - Real.pi / 2) (by linarith)
  have h2 : 1 + R * sineStep (s - Real.pi / 2) ≤ 0 := by nlinarith
  have := mul_nonpos_of_nonneg_of_nonpos hl h2
  unfold roundProfile
  linarith

/-- After three eighths of the turn the depth is at least the length of the braid. -/
theorem le_roundProfile {l R s : ℝ} (hl : 0 ≤ l) (hR : 2 ≤ R) (hs : 3 * Real.pi / 4 ≤ s) :
    l ≤ roundProfile l R s := by
  have h := half_le_sineStep (x := s - Real.pi / 2) (by linarith)
  have h2 : 2 ≤ 1 + R * sineStep (s - Real.pi / 2) := by nlinarith
  have := mul_le_mul_of_nonneg_left h2 hl
  unfold roundProfile
  linarith

/-- Between one and three eighths of the turn the depth is an affine function of the height. -/
theorem roundProfile_of_mem {l R s : ℝ} (h0 : Real.pi / 4 ≤ s) (h1 : s ≤ 3 * Real.pi / 4) :
    roundProfile l R s = l * (1 - R * Real.cos s) / 2 := by
  have hx : |s - Real.pi / 2| ≤ Real.pi / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  rw [roundProfile, sineStep_of_abs_le hx, Real.sin_sub_pi_div_two]
  ring

/-- The depth of the round closed braid and the affine function of the height give the same
point of every strand during the ascending half of the turn. -/
theorem strand_roundProfile (w : List (Fin (n - 1) × Bool)) (k : Fin n) {R s : ℝ} (hR : 2 ≤ R)
    (h0 : 0 ≤ s) (h1 : s ≤ Real.pi) :
    strand w k (roundProfile w.length R s) = strand w k (w.length * (1 - R * Real.cos s) / 2) := by
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have hc4 : (1 : ℝ) / 2 ≤ Real.cos (Real.pi / 4) := by
    have := half_le_sin_pi_div_four
    rwa [Real.sin_pi_div_four, ← Real.cos_pi_div_four] at this
  rcases le_total s (Real.pi / 4) with hs | hs
  · have hc : Real.cos (Real.pi / 4) ≤ Real.cos s :=
      Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) hs
    have h2 : 1 - R * Real.cos s ≤ 0 := by nlinarith
    have h3 : (w.length : ℝ) * (1 - R * Real.cos s) / 2 ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos hl h2
      linarith
    rw [strand_of_nonpos w k (roundProfile_nonpos hl hR hs), strand_of_nonpos w k h3]
  · rcases le_total s (3 * Real.pi / 4) with hs' | hs'
    · rw [roundProfile_of_mem hs hs']
    · have hc : Real.cos s ≤ Real.cos (3 * Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h1 hs'
      have hc' : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
        rw [← Real.cos_pi_sub]
        congr 1
        ring
      have h2 : 2 ≤ 1 - R * Real.cos s := by nlinarith
      have h3 : (w.length : ℝ) ≤ (w.length : ℝ) * (1 - R * Real.cos s) / 2 := by
        have := mul_le_mul_of_nonneg_left h2 hl
        linarith
      rw [strand_of_length_le w k (le_roundProfile hl hR hs'), strand_of_length_le w k h3]

/-! ### The strands of the round closed braid -/

/-- The point `x + y i` of the picture plane of the strand that starts at the bottom, at the
angle `0`, in the slot `k`, at the angle `θ` of the round closed braid of radius `R` of the word
`w`: `x` is its place along the axis and `y` its displacement away from the axis. -/
def roundStrand (w : List (Fin (n - 1) × Bool)) (R : ℝ) (k : Fin n) (θ : ℝ) : ℂ :=
  profileStrand w (roundProfile w.length R) k θ

section RoundStrand

variable (w : List (Fin (n - 1) × Bool)) (R : ℝ)

/-- After a full turn a strand goes on as the strand of the slot in which it has arrived. -/
theorem roundStrand_add_two_pi (k : Fin n) (θ : ℝ) :
    roundStrand w R k (θ + 2 * Real.pi) = roundStrand w R (strandPerm w k) θ :=
  profileStrand_add_two_pi w _ k θ

/-- At every angle distinct strands are at distinct points. -/
theorem roundStrand_injective (θ : ℝ) : Function.Injective fun k => roundStrand w R k θ :=
  profileStrand_injective w _ θ

/-- The displacement away from the axis of a point of a strand lies between `-1 / 2` and
`1 / 2`. -/
theorem roundStrand_abs_im_le (k : Fin n) (θ : ℝ) : |(roundStrand w R k θ).im| ≤ 1 / 2 :=
  profileStrand_abs_im_le w _ k θ

variable {R}

/-- The loop of configurations of the round closed braid, in the page of the closed braid of the
word. -/
theorem isConfLoop_roundStrand (hR : 2 ≤ R) :
    IsConfLoop (strandPerm w) (fun k θ => (n : ℝ) - (roundStrand w R k θ).re)
      (fun k θ => -(roundStrand w R k θ).im) := by
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  exact isConfLoop_profile w (contDiff_roundProfile _ _)
    (fun s hs => roundProfile_nonpos hl hR (by linarith))
    (fun s hs => le_roundProfile hl hR (by linarith))

/-- The points of the strands of the round closed braid depend smoothly on the angle. -/
theorem contDiff_roundStrand (hR : 2 ≤ R) (k : Fin n) : ContDiff ℝ ∞ (roundStrand w R k) := by
  have h := isConfLoop_roundStrand w hR
  have hre : ContDiff ℝ ∞ fun θ => (roundStrand w R k θ).re := by
    have := contDiff_const (c := (n : ℝ)).sub (h.contDiff_r k)
    simpa using this
  have him : ContDiff ℝ ∞ fun θ => (roundStrand w R k θ).im := by
    have := (h.contDiff_z k).neg
    simpa using this
  have hsum : roundStrand w R k = fun θ =>
      Complex.ofRealCLM (roundStrand w R k θ).re +
        Complex.ofRealCLM (roundStrand w R k θ).im * Complex.I := by
    funext θ
    simp [Complex.re_add_im]
  rw [hsum]
  exact (Complex.ofRealCLM.contDiff.comp hre).add
    ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)

/-- **The ascending half of a turn.** During the first half of the turn number `j` the strand
from the slot `k` follows the strand of the geometric braid from the slot in which it starts this
turn, at the depth `l (1 + t) / 2`, where `l` is the length of the word and `t = -R cos θ` the
height on the circle of radius `R`: it stays in that slot while `t ≤ -1` and has arrived in its
next slot when `1 ≤ t`. -/
theorem roundStrand_of_asc (hR : 2 ≤ R) (k : Fin n) (j : ℤ) {θ : ℝ}
    (h0 : j * (2 * Real.pi) ≤ θ) (h1 : θ ≤ j * (2 * Real.pi) + Real.pi) :
    roundStrand w R k θ =
      strand w ((strandPerm w ^ j) k) (w.length * (1 - R * Real.cos θ) / 2) := by
  have hpi := Real.pi_pos
  rw [roundStrand, profileStrand_of_mem_Ico w _ k j h0 (by linarith),
    strand_roundProfile w _ hR (by linarith) (by linarith), Real.cos_sub_int_mul_two_pi]

/-- **The descending half of a turn.** During the second half of the turn number `j` the strand
from the slot `k` rests at the slot in which the next turn starts. -/
theorem roundStrand_of_desc (hR : 2 ≤ R) (k : Fin n) (j : ℤ) {θ : ℝ}
    (h0 : j * (2 * Real.pi) + Real.pi ≤ θ) (h1 : θ ≤ (j + 1) * (2 * Real.pi)) :
    roundStrand w R k θ = ((((strandPerm w ^ (j + 1)) k : Fin n) : ℕ) : ℂ) := by
  have hpi := Real.pi_pos
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · have hj : (((j + 1 : ℤ) : ℝ)) * (2 * Real.pi) ≤ ((j : ℝ) + 1) * (2 * Real.pi) := by
      push_cast; exact le_rfl
    have hj' : ((j : ℝ) + 1) * (2 * Real.pi) < (((j + 1 : ℤ) : ℝ) + 1) * (2 * Real.pi) := by
      push_cast; linarith
    rw [roundStrand, profileStrand_of_mem_Ico w _ k (j + 1) hj hj',
      strand_of_nonpos w _ (roundProfile_nonpos hl hR (by push_cast; linarith))]
  · rw [roundStrand, profileStrand_of_mem_Ico w _ k j (by linarith) hlt,
      strand_of_length_le w _ (le_roundProfile hl hR (by linarith)), ← Equiv.Perm.mul_apply,
      ← zpow_one_add, add_comm]

/-- Before the word, on the ascending half of the turn number `j`, the strand from the slot `k`
rests at the slot in which it starts this turn. -/
theorem roundStrand_of_asc_of_le (hR : 2 ≤ R) (k : Fin n) (j : ℤ) {θ : ℝ}
    (h0 : j * (2 * Real.pi) ≤ θ) (h1 : θ ≤ j * (2 * Real.pi) + Real.pi)
    (hc : 1 ≤ R * Real.cos θ) :
    roundStrand w R k θ = ((((strandPerm w ^ j) k : Fin n) : ℕ) : ℂ) := by
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  rw [roundStrand_of_asc w hR k j h0 h1, strand_of_nonpos]
  have := mul_nonpos_of_nonneg_of_nonpos hl (by linarith : 1 - R * Real.cos θ ≤ 0)
  linarith

/-- After the word, on the ascending half of the turn number `j`, the strand from the slot `k`
rests at the slot in which the next turn starts. -/
theorem roundStrand_of_asc_of_ge (hR : 2 ≤ R) (k : Fin n) (j : ℤ) {θ : ℝ}
    (h0 : j * (2 * Real.pi) ≤ θ) (h1 : θ ≤ j * (2 * Real.pi) + Real.pi)
    (hc : R * Real.cos θ ≤ -1) :
    roundStrand w R k θ = ((((strandPerm w ^ (j + 1)) k : Fin n) : ℕ) : ℂ) := by
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  rw [roundStrand_of_asc w hR k j h0 h1, strand_of_length_le, ← Equiv.Perm.mul_apply,
    ← zpow_one_add, add_comm]
  have := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) ≤ 1 - R * Real.cos θ) hl
  linarith

/-- **Outside the window of the word a strand is not displaced.** On the descending side, and on
the ascending side at the heights `t = -R cos θ` with `1 ≤ |t|`, the strands of the round closed
braid rest at their slots. -/
theorem roundStrand_im_eq_zero_of_one_le_mul (hR : 2 ≤ R) (k : Fin n) {θ : ℝ}
    (h : Real.sin θ ≤ 0 ∨ 1 ≤ R * |Real.cos θ|) : (roundStrand w R k θ).im = 0 := by
  have hpi := Real.pi_pos
  obtain ⟨hj0, hj1⟩ := (turns_eq_iff (θ := θ) (k := turns θ)).1 rfl
  set j := turns θ with hj
  rcases le_total θ (j * (2 * Real.pi) + Real.pi) with hle | hle
  · -- the ascending half: the sine is not negative there
    have hsin : 0 ≤ Real.sin θ := by
      have h1 : Real.sin (θ - j * (2 * Real.pi)) = Real.sin θ := Real.sin_sub_int_mul_two_pi θ j
      rw [← h1]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hcos : 1 ≤ R * |Real.cos θ| := by
      rcases h with h | h
      · have h0 : Real.sin θ = 0 := le_antisymm h hsin
        have h2 : |Real.cos θ| = 1 := by
          have h3 := Real.sin_sq_add_cos_sq θ
          rw [h0] at h3
          have h4 : Real.cos θ ^ 2 = 1 := by linarith
          have h5 : |Real.cos θ| ^ 2 = 1 := by rw [sq_abs]; exact h4
          have h6 : 0 ≤ |Real.cos θ| := abs_nonneg _
          nlinarith
        rw [h2]
        linarith
      · exact h
    rcases le_total 0 (Real.cos θ) with hc | hc
    · rw [abs_of_nonneg hc] at hcos
      rw [roundStrand_of_asc_of_le w hR k j hj0 hle hcos, Complex.natCast_im]
    · rw [abs_of_nonpos hc] at hcos
      rw [roundStrand_of_asc_of_ge w hR k j hj0 hle (by linarith), Complex.natCast_im]
  · rw [roundStrand_of_desc w hR k j hle hj1.le, Complex.natCast_im]

/-- Outside the window of the word a strand is not displaced: on the descending side, and where
`1 / R ≤ |cos θ|`, the strands of the round closed braid rest at their slots. -/
theorem roundStrand_im_eq_zero (hR : 2 ≤ R) (k : Fin n) {θ : ℝ}
    (h : Real.sin θ ≤ 0 ∨ 1 / R ≤ |Real.cos θ|) : (roundStrand w R k θ).im = 0 := by
  refine roundStrand_im_eq_zero_of_one_le_mul w hR k (h.imp_right fun h1 => ?_)
  have hR0 : (0 : ℝ) < R := by linarith
  rw [div_le_iff₀ hR0] at h1
  linarith

end RoundStrand

/-! ### The isotopy -/

/-- **Turning the page and the axis.** Let `L` be the closed braid of the word `w` with the base
slots `f`, and let `r`, `z` be a loop of configurations homotopic to the loop of the closed braid,
with `z < R` everywhere. Then `L` is isotopic to the link whose component `i` is, at the angle
`θ`, at the point `(n - r, -(R - z) sin θ, -(R - z) cos θ)`, for the strand of the slot `f i`:
the page has been turned by a right angle, so that the old distance from the axis is now measured
along the axis and the old height towards the axis, and the axis has been laid along the first
coordinate axis. -/
theorem exists_isotopicB_horizontal {m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom w f L) {r z : Fin n → ℝ → ℝ}
    (h : ConfHomotopic (strandPerm w) (fun k θ => (ClosedBraid.strandPos w k θ).1)
      (fun k θ => (ClosedBraid.strandPos w k θ).2) r z) {R : ℝ} (hR : ∀ k θ, z k θ < R) :
    ∃ Λ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L.IsotopicB Λ ∧ ∀ (i : Fin m) (t : ℝ),
        Λ i t = !₂[(n : ℝ) - r (f i) (Function.minimalPeriod (strandPerm w) (f i) * t),
          -((R - z (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)) *
            Real.sin (Function.minimalPeriod (strandPerm w) (f i) * t)),
          -((R - z (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)) *
            Real.cos (Function.minimalPeriod (strandPerm w) (f i) * t))] := by
  -- the page is turned by a right angle
  have h2 := confHomotopic_affine h.isConfLoop_right 0 (-1) 1 0 R (-(n : ℝ)) (fun u hu => by
      have h0 : 0 < (1 - u) ^ 2 + u ^ 2 := by
        rcases eq_or_lt_of_le hu.2 with rfl | hlt
        · norm_num
        · have : 0 < (1 - u) ^ 2 := pow_pos (sub_pos.2 hlt) 2
          have : 0 ≤ u ^ 2 := sq_nonneg u
          linarith
      have : ((1 - u) + u * 0) * ((1 - u) + u * 0) - u * (-1) * (u * 1) =
          (1 - u) ^ 2 + u ^ 2 := by ring
      rw [this]
      exact h0.ne') (fun k θ => by
      have := hR k θ
      linarith)
  have h3 := h.trans h2
  have hloop' := h3.isConfLoop_right
  -- the link along the new loop
  set P : Fin n → ℝ → ℝ × ℝ := fun k θ =>
    (0 * r k θ + -1 * z k θ + R, 1 * r k θ + 0 * z k θ + -(n : ℝ)) with hP
  set L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m :=
    ClosedBraid.strandLink (strandPerm w) P f hL.1
      (fun k => (hloop'.contDiff_r k).prodMk (hloop'.contDiff_z k))
      (fun k θ => Prod.ext (hloop'.shift_r k θ) (hloop'.shift_z k θ))
      (fun θ k l hkl => hloop'.inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl))
      (fun k θ => hloop'.pos k θ) with hL₁
  have iso1 : L.IsotopicB L₁ :=
    ClosedBraid.isotopic_of_confHomotopic h3 f hL.1 L L₁ (fun i t => hL.2 i t) (fun i t => rfl)
  -- the axis is laid along the first coordinate axis by three rotations
  have n0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have n1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have n2 : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have i01 : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  have i12 : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  set L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m :=
    L₁.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n0 n1 i01
      (-(Real.pi / 2))).injective 0 with hL₂
  set L₃ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m :=
    L₂.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n1 n2 i12
      (Real.pi / 2)).injective 0 with hL₃
  set L₄ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m :=
    L₃.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n0 n1 i01
      (-(Real.pi / 2))).injective 0 with hL₄
  have iso2 : L₁.IsotopicB L₂ :=
    Knot.Link.isotopic_of_planeRotation_add n0 n1 i01 (-(Real.pi / 2)) 0 fun i t => rfl
  have iso3 : L₂.IsotopicB L₃ :=
    Knot.Link.isotopic_of_planeRotation_add n1 n2 i12 (Real.pi / 2) 0 fun i t => rfl
  have iso4 : L₃.IsotopicB L₄ :=
    Knot.Link.isotopic_of_planeRotation_add n0 n1 i01 (-(Real.pi / 2)) 0 fun i t => rfl
  refine ⟨L₄, ((iso1.trans iso2).trans iso3).trans iso4, fun i t => ?_⟩
  have e4 : L₄ i t = InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) (-(Real.pi / 2))
      (InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ)) (Real.pi / 2)
        (InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
          (EuclideanSpace.single 1 (1 : ℝ)) (-(Real.pi / 2)) (L₁ i t))) := by
    show InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) (-(Real.pi / 2))
      (InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 2 (1 : ℝ)) (Real.pi / 2)
        (InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
          (EuclideanSpace.single 1 (1 : ℝ)) (-(Real.pi / 2)) (L₁ i t) + 0) + 0) + 0 = _
    rw [add_zero, add_zero, add_zero]
  have e1 : L₁ i t = ClosedBraid.cyl (P (f i) (Function.minimalPeriod (strandPerm w) (f i) * t))
      (Function.minimalPeriod (strandPerm w) (f i) * t) := rfl
  have hP1 : ∀ k θ, (P k θ).1 = R - z k θ := fun k θ => by
    simp only [hP]
    ring
  have hP2 : ∀ k θ, (P k θ).2 = r k θ - n := fun k θ => by
    simp only [hP]
    ring
  rw [e4, e1, Knot.planeRotation_single_zero_one, Knot.planeRotation_single_one_two,
    Knot.planeRotation_single_zero_one]
  ext q
  fin_cases q <;> simp [ClosedBraid.cyl, hP1, hP2]

/-- **The closed braid of a word is isotopic to the round closed braid with horizontal axis.**
Let `L` be the closed braid of the word `w` with the base slots `f`, and let `2 ≤ R`. Then `L`
is isotopic to the link whose component `i` is, at the angle `θ`, at the point
`(x, -(R + y) sin θ, -(R + y) cos θ)`, where `x + y i` is the point of the strand
`roundStrand w R (f i)` at the angle `θ`, and `θ` runs through as many turns as the cycle of
`f i` has slots. So the slot `x` lies in the vertical plane at `x` along the first axis, every
strand runs upwards on the side of the negative second coordinate during the first half of each
turn, and the word is performed there, the depth in the braid being `l (1 + t) / 2` at the height
`t = -R cos θ` of the circle of radius `R`. -/
theorem exists_isotopicB_round {m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom w f L) {R : ℝ} (hR : 2 ≤ R) :
    ∃ Λ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L.IsotopicB Λ ∧ ∀ (i : Fin m) (t : ℝ),
        Λ i t = !₂[(roundStrand w R (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).re,
          -((R + (roundStrand w R (f i)
              (Function.minimalPeriod (strandPerm w) (f i) * t)).im) *
            Real.sin (Function.minimalPeriod (strandPerm w) (f i) * t)),
          -((R + (roundStrand w R (f i)
              (Function.minimalPeriod (strandPerm w) (f i) * t)).im) *
            Real.cos (Function.minimalPeriod (strandPerm w) (f i) * t))] := by
  have hl : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
  have hpi := Real.pi_pos
  have h1 : ConfHomotopic (strandPerm w) (fun k θ => (ClosedBraid.strandPos w k θ).1)
      (fun k θ => (ClosedBraid.strandPos w k θ).2)
      (fun k θ => (n : ℝ) - (roundStrand w R k θ).re) (fun k θ => -(roundStrand w R k θ).im) :=
    confHomotopic_strandPos_profile w (contDiff_roundProfile _ _)
      (fun s hs => roundProfile_nonpos hl hR (by linarith))
      (fun s hs => le_roundProfile hl hR (by linarith))
  obtain ⟨Λ, hiso, hΛ⟩ := exists_isotopicB_horizontal hL h1 (R := R) fun k θ => by
    have := abs_le.1 (roundStrand_abs_im_le w R k θ)
    linarith [this.1]
  refine ⟨Λ, hiso, fun i t => ?_⟩
  rw [hΛ, sub_sub_cancel, sub_neg_eq_add]

/-- The round closed braid with horizontal axis, turned by a right angle about the vertical: the
component `i` is, at the angle `θ`, at the point `((R + y) sin θ, x, -(R + y) cos θ)`, where
`x + y i` is the point of the strand `roundStrand w R (f i)`. So the slot `x` lies in the vertical
plane at `x` along the second axis, and the strands run upwards on the side of the positive first
coordinate. -/
theorem exists_isotopicB_round_sin {m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraidFrom w f L) {R : ℝ} (hR : 2 ≤ R) :
    ∃ Λ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m,
      L.IsotopicB Λ ∧ ∀ (i : Fin m) (t : ℝ),
        Λ i t = !₂[(R + (roundStrand w R (f i)
              (Function.minimalPeriod (strandPerm w) (f i) * t)).im) *
            Real.sin (Function.minimalPeriod (strandPerm w) (f i) * t),
          (roundStrand w R (f i) (Function.minimalPeriod (strandPerm w) (f i) * t)).re,
          -((R + (roundStrand w R (f i)
              (Function.minimalPeriod (strandPerm w) (f i) * t)).im) *
            Real.cos (Function.minimalPeriod (strandPerm w) (f i) * t))] := by
  obtain ⟨Λ, hiso, hΛ⟩ := exists_isotopicB_round hL hR
  have n0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have n1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have i01 : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  refine ⟨Λ.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n0 n1 i01
      (Real.pi / 2)).injective 0, hiso.trans
    (Knot.Link.isotopic_of_planeRotation_add n0 n1 i01 (Real.pi / 2) 0 fun i t => rfl),
    fun i t => ?_⟩
  have e : (Λ.mapAffine _ (InnerProductGeometry.planeRotationEquiv _ _ n0 n1 i01
      (Real.pi / 2)).injective 0) i t = InnerProductGeometry.planeRotation
        (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ)) (Real.pi / 2)
        (Λ i t) := by
    show InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) (Real.pi / 2) (Λ i t) + 0 = _
    rw [add_zero]
  rw [e, hΛ, Knot.planeRotation_single_zero_one]
  ext q
  fin_cases q <;> simp

end Plat

end Kontsevich

end
