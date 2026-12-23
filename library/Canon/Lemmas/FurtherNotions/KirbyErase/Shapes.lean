/-
Smooth arches in the plane with vertical legs.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardStrands

/-!
# Arches above a standing 1-handle

An arch is a smooth plane curve with two vertical legs and one turning point between them: a cup or
a cap.  We fix the cap that joins the innermost legs on the two feet of a standing 1-handle, and the
nested cups that stand above this cap and take the places of the other legs.

## Main definitions

* `FurtherNotions.KirbyErase.arch b h c`: the arch of half width `b` that turns at the height `h`, a cup
  for `0 < c` and a cap for `c < 0`.
* `FurtherNotions.KirbyErase.page`: coordinates on the page through the feet of a standing handle.
* `FurtherNotions.KirbyErase.upright`: the blackboard framing of a plane set.
* `FurtherNotions.KirbyErase.cap`, `FurtherNotions.KirbyErase.cups`, `FurtherNotions.KirbyErase.strands`: the
  cap, the cups and the vertical strands in their place.

## Main results

* `FurtherNotions.KirbyErase.exists_arch_iff`: the equation of an arch.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

open RelativeHandlebody

/-- A smooth positive function that is `1` up to `0` and the identity from `1` on. -/
def flare (u : ℝ) : ℝ :=
  1 + (u - 1) * Real.smoothTransition u

/-- The arch of half width `b` that turns at the height `h`: its legs are vertical, it is a cup for
`0 < c` and a cap for `c < 0`. -/
def arch (b h c v : ℝ) : ℝ × ℝ :=
  (b * (v / √(flare (v ^ 2))), h + c * v ^ 2)

/-- Coordinates on the page through the two feet of a standing handle: `(ξ, h)` and `(-ξ, -h)` have
the same coordinate, a square, and the vertical lines become parabolas with the focus `0`. -/
def page (η ξ h : ℝ) : ℂ :=
  ⟨2 * η * ξ * h, (η * h) ^ 2 - ξ ^ 2⟩

/-- The framing `(0, -1, 0)` over a set in the plane of the blackboard. -/
def upright (C : Set (ℝ × ℝ)) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ p ∈ C, q = ((p.1, 0, p.2), (0, -1, 0))}

/-- Half the distance of the leg `j` on the left foot of a standing handle from its mirror image on
the right foot, when there are `n + 1` legs on each foot. -/
def half (n j : ℕ) : ℝ :=
  1 / 2 - offset (n + 1) j

/-- The vertical lines of height `7` over a set. -/
def lines (X : Set ℝ) : Set (ℝ × ℝ) :=
  X ×ˢ Icc 0 7

/-- The vertical strands of height `7` above all legs but the innermost ones on the two feet of a
standing handle with the middle `x₀`. -/
def strands (x₀ : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  lines {x | ∃ j < n, |x - x₀| = half n j}

/-- The cap that joins the innermost legs on the two feet of a standing handle with the middle
`x₀`. -/
def cap (x₀ : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ ∃ v, (p.1 - x₀, p.2) = arch (half n n) 2 (-1) v}

/-- The nested cups above the cap, up to the height `7`. -/
def cups (x₀ : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.2 ≤ 7 ∧ ∃ j < n, ∃ v, (p.1 - x₀, p.2) = arch (half n j) (4 + (j + 1) / (n + 1)) 1 v}

variable {b h c u v : ℝ} {n j : ℕ}

/-- The function `flare` is smooth. -/
theorem contDiff_flare : ContDiff ℝ ∞ flare :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul Real.smoothTransition.contDiff)

/-- The function `flare` is `1` up to `0`. -/
theorem flare_of_nonpos (hu : u ≤ 0) : flare u = 1 := by
  rw [flare, Real.smoothTransition.zero_of_nonpos hu]
  ring

/-- The function `flare` is the identity from `1` on. -/
theorem flare_of_one_le (hu : 1 ≤ u) : flare u = u := by
  rw [flare, Real.smoothTransition.one_of_one_le hu]
  ring

/-- The function `flare` is positive. -/
theorem flare_pos (u : ℝ) : 0 < flare u := by
  obtain hu | hu := le_or_gt u 0
  · rw [flare_of_nonpos hu]
    exact one_pos
  · have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    have e : flare u = u * Real.smoothTransition u + (1 - Real.smoothTransition u) := by
      rw [flare]
      ring
    rw [e]
    obtain h3 | h3 := h2.lt_or_eq
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hu.le h1) (by linarith)
    · rw [h3]
      linarith

/-- An arch is a smooth curve. -/
theorem contDiff_arch (b h c : ℝ) : ContDiff ℝ ∞ (arch b h c) := by
  have h1 : ContDiff ℝ ∞ fun v : ℝ => √(flare (v ^ 2)) :=
    (contDiff_flare.comp (contDiff_id.pow 2)).sqrt fun v => (flare_pos _).ne'
  have h2 : ∀ v : ℝ, √(flare (v ^ 2)) ≠ 0 := fun v => (Real.sqrt_pos.2 (flare_pos _)).ne'
  exact (contDiff_const.mul (contDiff_id.div h1 h2)).prodMk
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))

/-- The right leg of an arch. -/
theorem arch_of_one_le (hv : 1 ≤ v) : arch b h c v = (b, h + c * v ^ 2) := by
  have h0 : 0 < v := by linarith
  rw [arch, flare_of_one_le (by nlinarith), Real.sqrt_sq h0.le, div_self h0.ne', mul_one]

/-- The left leg of an arch. -/
theorem arch_neg (b h c v : ℝ) : arch b h c (-v) = (-(arch b h c v).1, (arch b h c v).2) := by
  simp only [arch, neg_sq, neg_div, mul_neg]

/-- **The equation of an arch.** -/
theorem exists_arch_iff (hb : 0 < b) (hc : c ≠ 0) {p : ℝ × ℝ} :
    (∃ v, p = arch b h c v) ↔
      p.1 ^ 2 * flare ((p.2 - h) / c) = b ^ 2 * ((p.2 - h) / c) := by
  constructor
  · rintro ⟨v, rfl⟩
    have e : ((arch b h c v).2 - h) / c = v ^ 2 := by
      rw [arch]
      field_simp
      ring
    rw [e, arch, mul_pow, div_pow, Real.sq_sqrt (flare_pos _).le]
    field_simp [(flare_pos (v ^ 2)).ne']
  · intro hp
    obtain ⟨u, hu⟩ : ∃ u, u = (p.2 - h) / c := ⟨_, rfl⟩
    rw [← hu] at hp
    have h1 : (p.1 * √(flare u) / b) ^ 2 = u := by
      rw [div_pow, mul_pow, Real.sq_sqrt (flare_pos _).le, hp]
      field_simp
    refine ⟨p.1 * √(flare u) / b, Prod.ext ?_ ?_⟩
    · have := Real.sqrt_pos.2 (flare_pos u)
      rw [arch, h1]
      field_simp
    · rw [arch, h1, hu]
      field_simp
      ring

/-- Each leg has a distance between `5 / 16` and `11 / 16` from the middle of the handle. -/
theorem half_mem (hj : j ≤ n) : half n j ∈ Ioo (5 / 16 : ℝ) (11 / 16) := by
  have := abs_lt.1 (abs_offset_lt (Nat.lt_succ_of_le hj))
  constructor <;> rw [half] <;> linarith

/-- The equation of the cap. -/
theorem mem_cap_iff {x₀ v w : ℝ} : (v, w) ∈ cap x₀ n ↔
    0 ≤ w ∧ (v - x₀) ^ 2 * flare (2 - w) = half n n ^ 2 * (2 - w) := by
  have h0 : 0 < half n n := by linarith [(half_mem (le_refl n)).1]
  refine and_congr_right fun _ => (exists_arch_iff h0 (by norm_num)).trans ?_
  have e : (w - 2) / (-1) = 2 - w := by ring
  rw [e]

/-- The equations of the cups. -/
theorem mem_cups_iff {x₀ v w : ℝ} : (v, w) ∈ cups x₀ n ↔ w ≤ 7 ∧ ∃ j < n,
    (v - x₀) ^ 2 * flare (w - (4 + (j + 1) / (n + 1))) =
      half n j ^ 2 * (w - (4 + (j + 1) / (n + 1))) := by
  refine and_congr_right fun _ => exists_congr fun j => and_congr_right fun hj => ?_
  have h0 : 0 < half n j := by linarith [(half_mem hj.le).1]
  refine (exists_arch_iff h0 one_ne_zero).trans ?_
  rw [div_one]

/-- The cap over the feet. -/
theorem mem_cap_iff_of_le {x₀ v w : ℝ} (hw : w ≤ 1) :
    (v, w) ∈ cap x₀ n ↔ 0 ≤ w ∧ |v - x₀| = half n n := by
  have h0 : 0 < half n n := by linarith [(half_mem (le_refl n)).1]
  rw [mem_cap_iff, flare_of_one_le (by linarith), mul_left_inj' (by linarith), ← sq_abs,
    pow_left_inj₀ (abs_nonneg _) h0.le two_ne_zero]

/-- The strands and the cups at their upper ends. -/
theorem mem_cups_seven_iff {x₀ v : ℝ} : (v, 7) ∈ cups x₀ n ↔ ∃ j < n, |v - x₀| = half n j := by
  rw [mem_cups_iff, and_iff_right le_rfl]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have h0 : 0 < half n j := by linarith [(half_mem hj.le).1]
  have h1 : ((j : ℝ) + 1) / (n + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_succ hj.le
  rw [flare_of_one_le (by linarith), mul_left_inj' (by linarith), ← sq_abs,
    pow_left_inj₀ (abs_nonneg _) h0.le two_ne_zero]

end FurtherNotions.KirbyErase

end
