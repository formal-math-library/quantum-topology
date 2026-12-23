/-
A curve winding twice around the first axis of the torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.CrossingWord
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Decorate
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Stack
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Switch

/-!
# The closed curves winding twice

The loop `double τ` has two strands at the angles `±1/2` near `0`, which cross at `π`, and the
heights `± sin ((θ - τ) / 2)`.  It is one of the two closed curves `A_(i,j)`, `i + j = 1`, according
to the sign of the height at `π`, and switching the crossing gives the square of the first axis.

## Main results

* `Homfly.TorusLoop.element_double`, `Homfly.TorusLoop.element_double_sub`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set FramedAnnulus TorusAlgebra
open scoped Manifold ContDiff Topology

/-- Twice the angle of the first strand over the turn `[0, 2π)`: `1` before the middle, `-1`
after it and linear in between. -/
def doubleFun (θ : ℝ) : ℝ :=
  Real.smoothTransition (Real.pi - 1 - θ) - Real.smoothTransition (θ - Real.pi - 1) +
    (1 - Real.smoothTransition (Real.pi - 1 - θ) - Real.smoothTransition (θ - Real.pi - 1)) *
      ((Real.pi - θ) / 3)

/-- The angles of the two strands. -/
def doubleY (c : Fin 2) (θ : ℝ) : ℝ :=
  extend (Equiv.swap (0 : Fin 2) 1) 0 0
    (fun c θ => (if c = 0 then 1 else -1) * (doubleFun θ / 2)) c θ

/-- The heights of the two strands. -/
def doubleH (τ : ℝ) (c : Fin 2) (θ : ℝ) : ℝ :=
  (if c = 0 then 1 else -1) * Real.sin ((θ - τ) / 2)

/-- Before the middle zone the function is `1`, after it `-1`, in it linear. -/
theorem doubleFun_eq (θ : ℝ) :
    (θ ≤ Real.pi - 2 → doubleFun θ = 1) ∧ (Real.pi + 2 ≤ θ → doubleFun θ = -1) ∧
      (|θ - Real.pi| ≤ 1 → doubleFun θ = (Real.pi - θ) / 3) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [doubleFun, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · rw [doubleFun, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    ring
  · have := abs_le.1 h
    rw [doubleFun, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring

/-- The function lies between `-1` and `1`, positive before `π` and negative after it. -/
theorem doubleFun_bounds (θ : ℝ) :
    |doubleFun θ| ≤ 1 ∧ (θ < Real.pi → 0 < doubleFun θ) ∧ (Real.pi < θ → doubleFun θ < 0) := by
  obtain ⟨e1, e2, -⟩ := doubleFun_eq θ
  rcases le_or_gt θ (Real.pi - 2) with h | h
  · rw [e1 h, abs_one]
    exact ⟨le_rfl, fun _ => one_pos, fun h' => by linarith⟩
  rcases le_or_gt (Real.pi + 2) θ with h' | h'
  · rw [e2 h', abs_neg, abs_one]
    exact ⟨le_rfl, fun h'' => by linarith, fun _ => by norm_num⟩
  set A := Real.smoothTransition (Real.pi - 1 - θ)
  set B := Real.smoothTransition (θ - Real.pi - 1)
  have hA : 0 ≤ A ∧ A ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hB : 0 ≤ B ∧ B ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases le_total θ Real.pi with hm | hm
  · have hB0 : B = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hd : doubleFun θ = A + (1 - A) * ((Real.pi - θ) / 3) := by
      show A - B + (1 - A - B) * ((Real.pi - θ) / 3) = _
      rw [hB0]; ring
    rw [hd]
    refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun hlt => ?_, fun hlt => by linarith⟩
    rcases hA.1.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith
  · have hA0 : A = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hd : doubleFun θ = -B + (1 - B) * ((Real.pi - θ) / 3) := by
      show A - B + (1 - A - B) * ((Real.pi - θ) / 3) = _
      rw [hA0]; ring
    rw [hd]
    refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, fun hlt => by linarith, fun hlt => ?_⟩
    rcases hB.1.eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith

/-- The angles are smooth. -/
theorem contDiff_doubleY (c : Fin 2) : ContDiff ℝ ∞ (doubleY c) := by
  have h1 : ContDiff ℝ ∞ doubleFun :=
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).sub
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).sub
        contDiff_const))).add
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub contDiff_id))).sub (Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).sub contDiff_const))).mul
        ((contDiff_const.sub contDiff_id).div_const _))
  refine contDiff_extend (fun c => contDiff_const.mul (h1.div_const 2)) (fun c => ?_) c
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_pos : (0 : ℝ) < 1)] with θ hθ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hθ
  rw [(doubleFun_eq θ).1 (by linarith [Real.pi_gt_three]),
    (doubleFun_eq _).2.1 (by linarith [Real.pi_gt_three])]
  fin_cases c <;> simp <;> ring

/-- The angles go on by turns in the other slot. -/
theorem doubleY_add_two_pi (c : Fin 2) (θ : ℝ) :
    doubleY c (θ + 2 * Real.pi) = doubleY (Equiv.swap 0 1 c) θ :=
  extend_zero_add_two_pi _ _ _ c θ

/-- The second strand is opposite to the first one. -/
theorem doubleY_one (θ : ℝ) : doubleY 1 θ = -doubleY 0 θ := by
  obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn 0 θ
  rw [shift_zpow doubleY_add_two_pi, shift_zpow doubleY_add_two_pi]
  simp only [doubleY, extend_eq _ _ _ _ hθ₁]
  have hb : ∀ k : Fin 2, (if k = 0 then (1 : ℝ) else -1) =
      -(if (Equiv.swap 0 1 k : Fin 2) = 0 then (1 : ℝ) else -1) := by
    intro k; fin_cases k <;> simp
  rw [hb (((Equiv.swap (0 : Fin 2) 1) ^ j) 1), ← Equiv.Perm.mul_apply,
    ((Commute.refl (Equiv.swap (0 : Fin 2) 1)).zpow_right j).eq, Equiv.Perm.mul_apply,
    Equiv.swap_apply_right, neg_mul]

/-- The first strand over the turn `[0, 2π)`. -/
theorem doubleY_eq {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi)) : doubleY 0 θ = doubleFun θ / 2 := by
  rw [doubleY, extend_eq _ _ _ _ (by simpa using hθ)]
  simp

/-- **The first strand about `0`**: positive on the turn `(-π, π)`, `1/2` within `1` of `0`, and
linear within `1` of `π`. -/
theorem doubleY_zero {θ : ℝ} :
    (θ ∈ Ioo (-Real.pi) Real.pi → 0 < doubleY 0 θ) ∧ |doubleY 0 θ| ≤ 1 / 2 ∧
      (|θ| ≤ 1 → doubleY 0 θ = 1 / 2) ∧ (|θ - Real.pi| ≤ 1 → doubleY 0 θ = (Real.pi - θ) / 6) := by
  have hπ := Real.pi_gt_three
  have hneg : ∀ x ∈ Ico (-(2 * Real.pi)) 0, doubleY 0 x = -(doubleFun (x + 2 * Real.pi) / 2) := by
    intro x hx
    rw [← doubleY_eq (θ := x + 2 * Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      doubleY_add_two_pi, Equiv.swap_apply_left, doubleY_one, neg_neg]
  refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rcases le_or_gt 0 θ with h0 | h0
    · rw [doubleY_eq ⟨h0, by linarith [h.2]⟩]
      linarith [(doubleFun_bounds θ).2.1 h.2]
    · rw [hneg θ ⟨by linarith [h.1], h0⟩]
      linarith [(doubleFun_bounds (θ + 2 * Real.pi)).2.2 (by linarith [h.1])]
  · obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn 0 θ
    rw [shift_zpow doubleY_add_two_pi]
    generalize ((Equiv.swap (0 : Fin 2) 1) ^ j) 0 = k
    have h1 := (doubleFun_bounds θ₁).1
    have h2 : |doubleY 0 θ₁| ≤ 1 / 2 := by
      rw [doubleY_eq (by simpa using hθ₁), abs_div, abs_two]
      linarith
    fin_cases k
    · exact h2
    · show |doubleY 1 θ₁| ≤ 1 / 2
      rwa [doubleY_one, abs_neg]
  · have := abs_le.1 h
    rcases le_or_gt 0 θ with h0 | h0
    · rw [doubleY_eq ⟨h0, by linarith⟩, (doubleFun_eq θ).1 (by linarith)]
    · rw [hneg θ ⟨by linarith, h0⟩, (doubleFun_eq _).2.1 (by linarith)]
      ring
  · have := abs_le.1 h
    rw [doubleY_eq ⟨by linarith, by linarith⟩, (doubleFun_eq θ).2.2 h]
    ring

/-- Over the turn `[-π, π)` the first strand is above the second but for the angle `-π`. -/
theorem doubleY_pos {θ : ℝ} (hθ : θ ∈ Ico (-Real.pi) Real.pi) :
    θ = -Real.pi ∧ doubleY 0 θ = 0 ∨ 0 < doubleY 0 θ := by
  rcases hθ.1.eq_or_lt with e | e
  · refine Or.inl ⟨e.symm, ?_⟩
    have h := doubleY_add_two_pi 0 θ
    rw [Equiv.swap_apply_left, doubleY_one,
      (doubleY_zero (θ := θ + 2 * Real.pi)).2.2.2 (by rw [← e]; ring_nf; simp), ← e] at h
    rw [← e]
    linarith
  · exact Or.inr (doubleY_zero.1 ⟨e, hθ.2⟩)

/-- The first height is not zero at `π`. -/
theorem sin_half_pi_sub {τ : ℝ} (hτ : Real.cos (τ / 2) ≠ 0) (j : ℤ) :
    Real.sin ((Real.pi + j * (2 * Real.pi) - τ) / 2) ≠ 0 := by
  rw [show (Real.pi + j * (2 * Real.pi) - τ) / 2 = Real.pi / 2 - τ / 2 + j * Real.pi by ring,
    Real.sin_add_int_mul_pi, Real.sin_pi_div_two_sub]
  exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) hτ

/-- **The two strands** form a loop when the height does not vanish at the crossing. -/
theorem isLoop_double {τ : ℝ} (hτ : Real.cos (τ / 2) ≠ 0) :
    IsLoop (Equiv.swap (0 : Fin 2) 1) doubleY (doubleH τ) where
  contDiff_y := contDiff_doubleY
  contDiff_h _ := contDiff_const.mul
    (Real.contDiff_sin.comp ((contDiff_id.sub contDiff_const).div_const 2))
  inj θ a b he hz := by
    by_contra hab
    have h01 : Circle.exp (doubleY 0 θ) = Circle.exp (doubleY 1 θ) ∧
        doubleH τ 0 θ = doubleH τ 1 θ := by
      fin_cases a <;> fin_cases b
      exacts [absurd rfl hab, ⟨he, hz⟩, ⟨he.symm, hz.symm⟩, absurd rfl hab]
    have hy := abs_le.1 (doubleY_zero (θ := θ)).2.1
    have hy0 : doubleY 0 θ = 0 := by
      have e := eq_of_exp_eq h01.1 (by
        rw [doubleY_one, abs_lt]; constructor <;> linarith [Real.pi_gt_three])
      rw [doubleY_one] at e
      linarith
    obtain ⟨j, θ₁, hθ₁, rfl⟩ := exists_turn (-Real.pi) θ
    rw [shift_zpow doubleY_add_two_pi] at hy0
    have hθ : θ₁ = -Real.pi := by
      rcases doubleY_pos (θ := θ₁) ⟨hθ₁.1, by linarith [hθ₁.2]⟩ with e | e
      · exact e.1
      · exfalso
        generalize ((Equiv.swap (0 : Fin 2) 1) ^ j) 0 = k at hy0
        fin_cases k
        · exact e.ne' hy0
        · exact e.ne' (by simpa [doubleY_one] using hy0)
    have hz' := h01.2
    simp only [doubleH] at hz'
    norm_num at hz'
    refine sin_half_pi_sub hτ (j - 1) ?_
    rw [show Real.pi + ((j - 1 : ℤ) : ℝ) * (2 * Real.pi) = θ₁ + j * (2 * Real.pi) by
      rw [hθ]; push_cast; ring]
    linarith
  shift_y c θ := by rw [doubleY_add_two_pi]
  shift_h c θ := by
    simp only [doubleH]
    rw [show (θ + 2 * Real.pi - τ) / 2 = (θ - τ) / 2 + Real.pi by ring, Real.sin_add_pi]
    fin_cases c <;> simp

variable {R : Type*} [CommRing R] {a z δ : R} {τ : ℝ}

/-- **The two closed curves winding twice.** -/
theorem element_double (hτ : Real.cos (τ / 2) ≠ 0) {i : ℕ}
    (hi : 1 ≤ i ∧ 0 < Real.cos (τ / 2) ∨ i = 0 ∧ Real.cos (τ / 2) < 0) :
    element a z δ (isLoop_double hτ) =
        decorate a z δ 1 (closure a z δ (crossingWord (1 + 1) i)) := by
  rw [element_word]
  have hperm : strandPerm (crossingWord (1 + 1) i) = Equiv.swap 0 1 := by
    ext c
    rw [strandPerm_crossingWord]
    fin_cases c <;> simp
  have H₁ : IsLoop (strandPerm (crossingWord (1 + 1) i))
      (fun c θ => doubleY (Equiv.swap 0 1 c) θ) (fun c θ => doubleH τ (Equiv.swap 0 1 c) θ) :=
    { contDiff_y := fun c => contDiff_doubleY _
      contDiff_h := fun c => (isLoop_double hτ).contDiff_h _
      inj := fun θ c c' he hz =>
        (Equiv.swap 0 1).injective ((isLoop_double hτ).inj θ _ _ he hz)
      shift_y := fun c θ => by rw [(isLoop_double hτ).shift_y, hperm]
      shift_h := fun c θ => by rw [(isLoop_double hτ).shift_h, hperm] }
  rw [← element_congr (loopClass_relabel (isLoop_double hτ) (Equiv.swap 0 1) H₁ (fun _ _ => rfl)
    fun _ _ => rfl)]
  refine element_congr (loopClass_eq_of_homotopic (Homotopic.of_pattern_Ico H₁ 0
    (isLoop_word _).contDiff_y (isLoop_word _).contDiff_h (fun c θ => ?_) (isLoop_word _).shift_h
    fun θ hθ p q hpq => ?_) _ _)
  · simp only [wordY_add_two_pi, doubleY_add_two_pi, hperm]
  rw [zero_add] at hθ
  have hb := abs_le.1 (doubleY_zero (θ := θ)).2.1
  have h11 : ((1 : Fin (1 + 1)).val : ℝ) = 1 := by norm_num
  have key : (0 < (doubleH τ 1 θ - doubleH τ 0 θ) *
      (wordH (crossingWord (1 + 1) i) 0 θ - wordH (crossingWord (1 + 1) i) 1 θ)) ∨
      SameGap (doubleY 1 θ - doubleY 0 θ)
        (wordY (crossingWord (1 + 1) i) 0 θ - wordY (crossingWord (1 + 1) i) 1 θ) := by
    obtain ⟨h1, h2⟩ := wordY_crossingWord_zero (d := 1) (i := i) hθ (c := 1) (by simp)
    rw [h11, show ((2 : ℝ) * 1 - 1) * Real.pi / (1 : ℕ) = Real.pi by norm_num] at h1 h2
    rcases lt_trichotomy θ Real.pi with h | h | h
    · right
      have hd := (doubleY_zero (θ := θ)).1 ⟨by linarith [hθ.1, Real.pi_pos], h⟩
      have hw := abs_lt.1 (abs_arctan_lt (-(strandPos (crossingWord (1 + 1) i) 0 θ).1))
      have hw' := abs_lt.1 (abs_arctan_lt (-(strandPos (crossingWord (1 + 1) i) 1 θ).1))
      have h0 := h1 h
      refine ⟨-1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try rw [doubleY_one]) <;>
        simp only [wordY] at h0 ⊢ <;>
        push_cast <;> linarith [Real.pi_gt_three]
    · left
      subst h
      have hh := wordH_crossingWord (d := 1) (i := i) (θ := Real.pi) (c := 1) (by simp)
        (by rw [h11]; norm_num)
      have e : doubleH τ 1 Real.pi - doubleH τ 0 Real.pi = -2 * Real.cos (τ / 2) := by
        simp only [doubleH]
        rw [show (Real.pi - τ) / 2 = Real.pi / 2 - τ / 2 by ring, Real.sin_pi_div_two_sub]
        norm_num
        ring
      rw [e]
      rcases hi with ⟨hi, hc⟩ | ⟨rfl, hc⟩
      · rw [if_pos (show (1 : Fin (1 + 1)).val ≤ i by simpa using hi)] at hh
        nlinarith
      · rw [if_neg (by simp)] at hh
        nlinarith
    · right
      have hd : doubleY 0 θ < 0 := by
        rw [doubleY_eq hθ]
        linarith [(doubleFun_bounds θ).2.2 h]
      have hw := abs_lt.1 (abs_arctan_lt (-(strandPos (crossingWord (1 + 1) i) 0 θ).1))
      have hw' := abs_lt.1 (abs_arctan_lt (-(strandPos (crossingWord (1 + 1) i) 1 θ).1))
      have h0 := h2 h
      refine ⟨0, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (try rw [doubleY_one]) <;>
        simp only [wordY] at h0 ⊢ <;>
        push_cast <;> linarith [Real.pi_gt_three]
  fin_cases p <;> fin_cases q
  · exact absurd rfl hpq
  · exact key
  · rcases key with e | e
    · exact Or.inl (by simpa using show 0 < (doubleH τ 0 θ - doubleH τ 1 θ) *
        (wordH (crossingWord (1 + 1) i) 1 θ - wordH (crossingWord (1 + 1) i) 0 θ) by nlinarith)
    · refine Or.inr ?_
      have := e.neg
      rw [neg_sub, neg_sub] at this
      simpa using this
  · exact absurd rfl hpq

end Homfly.TorusLoop
