/-
A knot is made straight near a point of a window on which it is a graph with monotone height.
-/
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Kontsevich.Invariance.MorseStep
import Canon.Lemmas.Kontsevich.Invariance.WindowCurve
import Canon.Lemmas.Analysis.EuclideanDeriv

/-!
# Straightening a knot near a point

A smooth curve differs from its tangent line at a parameter `s₀` by a term of second order.
Multiplying this defect by a cut-off function of the size `ρ` and adding it to the curve gives a
curve that is straight near `s₀`, coincides with the given curve at the distance at least `ρ`
from `s₀`, and differs from it by `O(ρ ^ 2)`, with velocities that differ by `O(ρ)`.  For a
knot that, on a window around `s₀`, is a graph over a direction of the plane with strictly
monotone height, a small `ρ` keeps these properties, and the knot that follows the new curve is
one step away from the given one.

## Main results

* `Kontsevich.Invariance.exists_straightening`: the family of curves that straightens a smooth
  curve near a parameter, with the estimates.
* `Kontsevich.Invariance.exists_straight`: a Morse knot with pairwise different critical values
  is made straight near the centre of a window by one step, inside the window and without new
  critical points.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### A cut-off function, translates by the period, lower bounds on a window -/

/-- A smooth cut-off function on the line: it takes its values in `[0, 1]`, is `1` on
`[-1/2, 1/2]`, vanishes off `(-1, 1)`, and its derivative is bounded. -/
theorem exists_straighten_cutoff : ∃ (χ : ℝ → ℝ) (C : ℝ), ContDiff ℝ ∞ χ ∧ 0 ≤ C ∧ (∀ x, 0 ≤ χ x) ∧
    (∀ x, χ x ≤ 1) ∧ (∀ x, |x| ≤ 1 / 2 → χ x = 1) ∧ (∀ x, 1 ≤ |x| → χ x = 0) ∧
    (∀ x, 1 ≤ |x| → deriv χ x = 0) ∧ ∀ x, |deriv χ x| ≤ C := by
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((4 - 4 * x ^ 2) / 3) with hχ
  have hsm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const 3)
  have h0 : ∀ x, 1 ≤ |x| → χ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    linarith
  have hnn : ∀ x, 0 ≤ χ x := fun x => Real.smoothTransition.nonneg _
  have hd0 : ∀ x, 1 ≤ |x| → deriv χ x = 0 := by
    intro x hx
    have hmin : IsLocalMin χ x := by
      refine Filter.Eventually.of_forall fun y => ?_
      rw [h0 x hx]
      exact hnn y
    exact hmin.deriv_eq_zero
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hsm.continuous_deriv (by simp)).continuousOn
  refine ⟨χ, max C 0, hsm, le_max_right _ _, hnn, fun x => Real.smoothTransition.le_one _,
    fun x hx => ?_, h0, hd0, fun x => ?_⟩
  · apply Real.smoothTransition.one_of_one_le
    have : x ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    linarith
  · by_cases hx : 1 ≤ |x|
    · rw [hd0 x hx, abs_zero]
      exact le_max_right _ _
    · have hx' : x ∈ Icc (-1 : ℝ) 1 := by
        rw [not_le, abs_lt] at hx
        exact ⟨hx.1.le, hx.2.le⟩
      exact (hC x hx').trans (le_max_left _ _)

/-- Every real number is within half a period of a given number up to a multiple of the
period. -/
theorem exists_int_abs_add_mul_two_pi_sub_le_pi (s s₀ : ℝ) :
    ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ Real.pi := by
  refine ⟨-round ((s - s₀) / (2 * Real.pi)), ?_⟩
  have h := abs_sub_round ((s - s₀) / (2 * Real.pi))
  have hpi := Real.pi_pos
  have e : s + ((-round ((s - s₀) / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi) - s₀ =
      (2 * Real.pi) * ((s - s₀) / (2 * Real.pi) - round ((s - s₀) / (2 * Real.pi))) := by
    push_cast
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith

/-- A continuous function that is positive on a window has a positive lower bound there. -/
theorem exists_pos_le_on_window {f : ℝ → ℝ} (hf : Continuous f) {s₀ r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, |s - s₀| ≤ r → 0 < f s) : ∃ m, 0 < m ∧ ∀ s, |s - s₀| ≤ r → m ≤ f s := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := s₀ - r) (b := s₀ + r)).exists_isMinOn
    ⟨s₀, by constructor <;> linarith⟩ hf.continuousOn
  have hx' : |x - s₀| ≤ r := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨f x, h x hx', fun s hs => hmin ?_⟩
  rw [abs_le] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-! ### Straightening a curve -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the defect of a curve from its tangent line at the parameter `s₀`. -/
theorem hasDerivAt_tangent_defect {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (s₀ y : ℝ) :
    HasDerivAt (fun y => γ s₀ + y • deriv γ s₀ - γ (s₀ + y))
      (deriv γ s₀ - deriv γ (s₀ + y)) y := by
  have h1 : HasDerivAt γ (deriv γ (s₀ + y)) (s₀ + y) :=
    (hγ.differentiable (by simp) (s₀ + y)).hasDerivAt
  have h2 : HasDerivAt (fun y => γ s₀ + y • deriv γ s₀ - γ (s₀ + y))
      (0 + (1 : ℝ) • deriv γ s₀ - deriv γ (s₀ + y)) y :=
    ((hasDerivAt_const y (γ s₀)).add ((hasDerivAt_id y).smul_const (deriv γ s₀))).sub
      (h1.comp_const_add s₀ y)
  rwa [zero_add, one_smul] at h2

/-- The defect of a smooth curve from its tangent line at the parameter `s₀` is of second order:
there is a constant `M` such that at the distance `|x| ≤ ρ ≤ 1` from `s₀` the velocity differs
from the velocity at `s₀` by at most `M ρ` and the curve from its tangent line by at most
`M ρ ^ 2`. -/
theorem exists_tangent_defect_bound {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (s₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ x : ℝ, ρ ≤ 1 → |x| ≤ ρ →
      ‖deriv γ s₀ - deriv γ (s₀ + x)‖ ≤ M * ρ ∧
      ‖γ s₀ + x • deriv γ s₀ - γ (s₀ + x)‖ ≤ M * ρ ^ 2 := by
  have hγ' : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.mp hγ).2
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s₀ - 1) (b := s₀ + 1)).exists_bound_of_continuousOn
    (hγ'.continuous_deriv (by simp)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s₀ ⟨by linarith, by linarith⟩)
  have hvel : ∀ ρ x : ℝ, ρ ≤ 1 → |x| ≤ ρ → ‖deriv γ s₀ - deriv γ (s₀ + x)‖ ≤ M * ρ := by
    intro ρ x hρ hx
    have hx' := abs_le.mp hx
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv γ)
      (s := Icc (s₀ - 1) (s₀ + 1)) (fun y _ => hγ'.differentiable (by simp) y) hM
      (convex_Icc _ _) (x := s₀) (y := s₀ + x) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left, Real.norm_eq_abs] at h
    rw [norm_sub_rev]
    exact h.trans (mul_le_mul_of_nonneg_left hx hM0)
  refine ⟨M, hM0, fun ρ x hρ hx => ⟨hvel ρ x hρ hx, ?_⟩⟩
  have hρ0 : 0 ≤ ρ := (abs_nonneg x).trans hx
  have hx' := abs_le.mp hx
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun y => γ s₀ + y • deriv γ s₀ - γ (s₀ + y)) (s := Icc (-ρ) ρ) (C := M * ρ)
    (fun y _ => (hasDerivAt_tangent_defect hγ s₀ y).differentiableAt)
    (fun y hy => by
      rw [(hasDerivAt_tangent_defect hγ s₀ y).deriv]
      exact hvel ρ y hρ (abs_le.mpr hy))
    (convex_Icc _ _) (x := 0) (y := x) ⟨by linarith, hρ0⟩ ⟨hx'.1, hx'.2⟩
  simp only [zero_smul, add_zero, sub_self, sub_zero, Real.norm_eq_abs] at h
  calc ‖γ s₀ + x • deriv γ s₀ - γ (s₀ + x)‖ ≤ M * ρ * |x| := h
    _ ≤ M * ρ * ρ := mul_le_mul_of_nonneg_left hx (mul_nonneg hM0 hρ0)
    _ = M * ρ ^ 2 := by ring

/-- **Straightening a curve near a parameter.**  For a smooth curve `γ` and a parameter `s₀`
there are constants `B`, `M` and, for every radius `0 < ρ ≤ 1`, a jointly smooth family `c ρ τ`
of curves that starts at `γ` (at the time `0`), coincides with `γ` at the distance at least
`ρ` from `s₀` at all times, is at the time `1` the tangent line of `γ` at `s₀` at the distance
at most `ρ / 2` from `s₀`, stays within `M ρ ^ 2` of `γ`, and has a velocity within `B ρ` of
the velocity of `γ`. -/
theorem exists_straightening {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (s₀ : ℝ) :
    ∃ (c : ℝ → ℝ → ℝ → E) (B M : ℝ), 0 ≤ B ∧ 0 ≤ M ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      (ContDiff ℝ ∞ fun p : ℝ × ℝ => c ρ p.1 p.2) ∧
      (∀ s, c ρ 0 s = γ s) ∧
      (∀ τ s, ρ ≤ |s - s₀| → c ρ τ s = γ s) ∧
      (∀ s, |s - s₀| ≤ ρ / 2 → c ρ 1 s = γ s₀ + (s - s₀) • deriv γ s₀) ∧
      (∀ τ s, ‖c ρ τ s - γ s‖ ≤ M * ρ ^ 2) ∧
      ∀ τ s, ∃ v : E, HasDerivAt (c ρ τ) (deriv γ s + v) s ∧ ‖v‖ ≤ B * ρ := by
  obtain ⟨χ, C, hχ, hC0, hχ0, hχ1, hχone, hχzero, hχd0, hχd⟩ := exists_straighten_cutoff
  obtain ⟨M, hM0, hM⟩ := exists_tangent_defect_bound hγ s₀
  refine ⟨fun ρ τ s => γ s + (Real.smoothTransition τ * χ ((s - s₀) / ρ)) •
    (γ s₀ + (s - s₀) • deriv γ s₀ - γ (s₀ + (s - s₀))), (C + 1) * M, M, by positivity, hM0,
    fun ρ hρ hρ1 => ?_⟩
  have hbig : ∀ s, ρ ≤ |s - s₀| → 1 ≤ |(s - s₀) / ρ| := fun s hs => by
    rw [abs_div, abs_of_pos hρ, le_div_iff₀ hρ]
    linarith
  have hw : ∀ τ s, |Real.smoothTransition τ * χ ((s - s₀) / ρ)| ≤ 1 := fun τ s => by
    rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg τ) (hχ0 _))]
    exact mul_le_one₀ (Real.smoothTransition.le_one τ) (hχ0 _) (hχ1 _)
  refine ⟨?_, fun s => ?_, fun τ s hs => ?_, fun s hs => ?_, fun τ s => ?_, fun τ s => ?_⟩
  · have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - s₀ := contDiff_snd.sub contDiff_const
    exact (hγ.comp contDiff_snd).add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul (hχ.comp (hs.div_const ρ))).smul
        ((contDiff_const.add (hs.smul contDiff_const)).sub (hγ.comp (contDiff_const.add hs))))
  · simp only [Real.smoothTransition.zero, zero_mul, zero_smul, add_zero]
  · simp only [hχzero _ (hbig s hs), mul_zero, zero_smul, add_zero]
  · have h1 : χ ((s - s₀) / ρ) = 1 := hχone _ (by
      rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
      linarith)
    simp only [h1, Real.smoothTransition.one, one_mul, one_smul, add_sub_cancel]
  · simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    by_cases h : |s - s₀| ≤ ρ
    · calc |Real.smoothTransition τ * χ ((s - s₀) / ρ)| *
            ‖γ s₀ + (s - s₀) • deriv γ s₀ - γ (s₀ + (s - s₀))‖
          ≤ 1 * (M * ρ ^ 2) :=
            mul_le_mul (hw τ s) (hM ρ (s - s₀) hρ1 h).2 (norm_nonneg _) zero_le_one
        _ = M * ρ ^ 2 := one_mul _
    · rw [hχzero _ (hbig s (not_le.mp h).le), mul_zero, abs_zero, zero_mul]
      positivity
  · have hu : HasDerivAt (fun x : ℝ => (x - s₀) / ρ) (1 / ρ) s :=
      ((hasDerivAt_id s).sub_const s₀).div_const ρ
    have hχu : HasDerivAt (fun x : ℝ => χ ((x - s₀) / ρ)) (deriv χ ((s - s₀) / ρ) * (1 / ρ)) s :=
      (hχ.differentiable (by simp) ((s - s₀) / ρ)).hasDerivAt.comp s hu
    have hD : HasDerivAt (fun x : ℝ => γ s₀ + (x - s₀) • deriv γ s₀ - γ (s₀ + (x - s₀)))
        (deriv γ s₀ - deriv γ (s₀ + (s - s₀))) s :=
      (hasDerivAt_tangent_defect hγ s₀ (s - s₀)).comp_sub_const s s₀
    have hF : HasDerivAt (fun x : ℝ => (Real.smoothTransition τ * χ ((x - s₀) / ρ)) •
        (γ s₀ + (x - s₀) • deriv γ s₀ - γ (s₀ + (x - s₀))))
        ((Real.smoothTransition τ * χ ((s - s₀) / ρ)) • (deriv γ s₀ - deriv γ (s₀ + (s - s₀))) +
          (Real.smoothTransition τ * (deriv χ ((s - s₀) / ρ) * (1 / ρ))) •
            (γ s₀ + (s - s₀) • deriv γ s₀ - γ (s₀ + (s - s₀)))) s :=
      (hχu.const_mul (Real.smoothTransition τ)).smul hD
    refine ⟨_, ((hγ.differentiable (by simp) s).hasDerivAt).add hF, ?_⟩
    by_cases h : |s - s₀| ≤ ρ
    · have hb := hM ρ (s - s₀) hρ1 h
      have h1 : ‖(Real.smoothTransition τ * χ ((s - s₀) / ρ)) •
          (deriv γ s₀ - deriv γ (s₀ + (s - s₀)))‖ ≤ 1 * (M * ρ) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hw τ s) hb.1 (norm_nonneg _) zero_le_one
      have h2 : ‖(Real.smoothTransition τ * (deriv χ ((s - s₀) / ρ) * (1 / ρ))) •
          (γ s₀ + (s - s₀) • deriv γ s₀ - γ (s₀ + (s - s₀)))‖ ≤ (C * (1 / ρ)) * (M * ρ ^ 2) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul ?_ hb.2 (norm_nonneg _) (by positivity)
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg τ),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ρ)]
        calc Real.smoothTransition τ * (|deriv χ ((s - s₀) / ρ)| * (1 / ρ))
            ≤ 1 * (C * (1 / ρ)) :=
              mul_le_mul (Real.smoothTransition.le_one τ)
                (mul_le_mul_of_nonneg_right (hχd _) (by positivity)) (by positivity) zero_le_one
          _ = C * (1 / ρ) := one_mul _
      have e : (C * (1 / ρ)) * (M * ρ ^ 2) = C * M * ρ := by
        field_simp
      calc _ ≤ 1 * (M * ρ) + (C * (1 / ρ)) * (M * ρ ^ 2) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (C + 1) * M * ρ := by rw [e]; ring
    · have hu1 := hbig s (not_le.mp h).le
      rw [hχzero _ hu1, hχd0 _ hu1]
      simp only [mul_zero, zero_mul, zero_smul, add_zero, norm_zero]
      positivity

end Curve

/-! ### Straightening a knot -/

/-- **Straightening a knot in a window.**  Let `K₀` be a Morse knot with pairwise different
critical values and a window of radius `r` around the parameter `s₀` on which the knot is a graph
over the direction `(ν₀, ν₁)` of the plane, the height is strictly monotone (`σ` gives its
direction) and stays within `η` of `c₀`.  Then, for every `κ > 0`, one step leads from `K₀` to a
Morse knot `K` with pairwise different critical values that is a straight segment with velocity
`V` at the parameters within `ρK` of `s₀`, is a modification of `K₀` inside the window that
stays within `κ` of `K₀`, and whose height is still strictly monotone on the window. -/
theorem exists_straight {K₀ : Knot3} {s₀ r ν₀ ν₁ d c₀ η σ : ℝ}
    (hB : IsWindowBase K₀ s₀ r d c₀ η) (hM : K₀.IsMorse) (hS : HasDistinctCriticalValues K₀)
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => K₀ 0 x 0) s * ν₀ + deriv (fun x => K₀ 0 x 1) s * ν₁)
    (hh : ∀ s, |s - s₀| ≤ r → 0 < σ * deriv (K₀.height 0) s)
    (hl : ∀ s, |s - s₀| ≤ r → |K₀.height 0 s - c₀| < η) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (K : Knot3) (ρK : ℝ) (V : EuclideanSpace ℝ (Fin 3)), 0 < ρK ∧ ρK ≤ r / 2 ∧
      MorseStep K₀ K ∧ K.IsMorse ∧ HasDistinctCriticalValues K ∧
      (∀ s, |s - s₀| ≤ ρK → K 0 s = K 0 s₀ + (s - s₀) • V) ∧
      IsWindowModif K₀ K s₀ r ν₀ ν₁ κ c₀ η ∧
      ∀ s, |s - s₀| ≤ r → 0 < σ * deriv (K.height 0) s := by
  have hγ : ContDiff ℝ ∞ (K₀ 0) := contMDiff_iff_contDiff.1 (K₀.contMDiff 0)
  obtain ⟨c, B, M, hB0, hM0, hc⟩ := exists_straightening hγ s₀
  have hr := hB.r_pos
  have hr1 := hB.r_lt
  have hd := hB.d_pos
  -- the coordinates of the velocity of the knot
  have hco : ∀ (i : Fin 3) (s : ℝ), deriv (fun x => K₀ 0 x i) s = deriv (K₀ 0) s i :=
    fun i s => (deriv_euclidean_apply (hγ.differentiable (by simp) s) i).symm
  have hcont : ∀ i : Fin 3, Continuous fun s => deriv (fun x => K₀ 0 x i) s := by
    intro i
    have e : (fun s => deriv (fun x => K₀ 0 x i) s) = fun s => deriv (K₀ 0) s i :=
      funext fun s => hco i s
    rw [e]
    exact (EuclideanSpace.proj i).continuous.comp (hγ.continuous_deriv (by simp))
  have hcoord0 : ∀ i : Fin 3, Continuous fun s => K₀ 0 s i := fun i =>
    (EuclideanSpace.proj i).continuous.comp hγ.continuous
  -- positive lower bounds on the window
  obtain ⟨mg, hmg0, hmg⟩ := exists_pos_le_on_window
    (f := fun s => deriv (fun x => K₀ 0 x 0) s * ν₀ + deriv (fun x => K₀ 0 x 1) s * ν₁)
    (((hcont 0).mul continuous_const).add ((hcont 1).mul continuous_const)) hr.le hg
  obtain ⟨mh, hmh0, hmh⟩ := exists_pos_le_on_window
    (f := fun s => σ * deriv (fun x => K₀ 0 x 2) s) (continuous_const.mul (hcont 2)) hr.le hh
  obtain ⟨ml, hml0, hml⟩ := exists_pos_le_on_window (f := fun s => η - |K₀ 0 s 2 - c₀|)
    (continuous_const.sub (continuous_abs.comp ((hcoord0 2).sub continuous_const))) hr.le
    (fun s hs => sub_pos.mpr (hl s hs))
  -- the radius of the straightening
  obtain ⟨μ, hμ0, hμg, hμh, hμκ, hμd, hμl⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ mg ∧ μ ≤ mh ∧ μ ≤ κ ∧
      μ ≤ d ∧ μ ≤ ml :=
    ⟨min (min mg mh) (min (min κ d) ml), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set A : ℝ := B * (|ν₀| + |ν₁| + |σ| + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set ρ : ℝ := min (3 * r / 4) (μ / (A + M + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ 3 * r / 4 := min_le_left _ _
  have hρ1 : ρ ≤ 1 := by linarith
  have hρμ : ρ * (A + M + 1) ≤ μ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hAρ : A * ρ < μ := by nlinarith
  have hMρ : M * ρ ^ 2 < μ := by nlinarith [mul_nonneg hM0 hρ0.le]
  obtain ⟨hcs, hc0, hcout, hcstr, hcdist, hcder⟩ := hc ρ hρ0 hρ1
  have hBρ : 0 ≤ B * ρ := mul_nonneg hB0 hρ0.le
  have hAeq : B * ρ * |ν₀| + B * ρ * |ν₁| + B * ρ * |σ| + B * ρ = A * ρ := by rw [hA]; ring
  -- the coordinates of the velocities of the curves of the family
  have hcoord : ∀ τ s (i : Fin 3), ∃ e : ℝ,
      deriv (fun x => c ρ τ x i) s = deriv (fun x => K₀ 0 x i) s + e ∧ |e| ≤ B * ρ := by
    intro τ s i
    obtain ⟨v, hv, hvn⟩ := hcder τ s
    refine ⟨v i, ?_, (PiLp.norm_apply_le v i).trans hvn⟩
    rw [← deriv_euclidean_apply hv.differentiableAt i, hv.deriv, hco i s]
    rfl
  have heq : ∀ τ s, 3 * r / 4 ≤ |s - s₀| → c ρ τ s = K₀ 0 s := fun τ s hs =>
    hcout τ s (hρr.trans hs)
  have hg' : ∀ τ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c ρ τ x 0) s * ν₀ + deriv (fun x => c ρ τ x 1) s * ν₁ := by
    intro τ s hs
    obtain ⟨e0, h0, he0⟩ := hcoord τ s 0
    obtain ⟨e1, h1, he1⟩ := hcoord τ s 1
    rw [h0, h1]
    have b0 : |e0 * ν₀| ≤ B * ρ * |ν₀| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right he0 (abs_nonneg _)
    have b1 : |e1 * ν₁| ≤ B * ρ * |ν₁| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
    have := hmg s hs
    have := (abs_le.mp b0).1
    have := (abs_le.mp b1).1
    have := mul_nonneg hBρ (abs_nonneg σ)
    linarith
  have hh' : ∀ τ s, |s - s₀| ≤ r → 0 < σ * deriv (fun x => c ρ τ x 2) s := by
    intro τ s hs
    obtain ⟨e2, h2, he2⟩ := hcoord τ s 2
    rw [h2]
    have b2 : |σ * e2| ≤ B * ρ * |σ| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right he2 (abs_nonneg _)
    have := hmh s hs
    have := (abs_le.mp b2).1
    have := mul_nonneg hBρ (abs_nonneg ν₀)
    have := mul_nonneg hBρ (abs_nonneg ν₁)
    linarith
  have hclose' : ∀ τ s, dist (c ρ τ s) (K₀ 0 s) ≤ M * ρ ^ 2 := fun τ s => by
    rw [dist_eq_norm]
    exact hcdist τ s
  have hl' : ∀ τ s, |s - s₀| ≤ r → |c ρ τ s 2 - c₀| < η := by
    intro τ s hs
    have h1 : |c ρ τ s 2 - K₀ 0 s 2| ≤ M * ρ ^ 2 := by
      have := (PiLp.norm_apply_le (c ρ τ s - K₀ 0 s) 2).trans (hcdist τ s)
      simpa using this
    have := hml s hs
    have := abs_sub_le (c ρ τ s 2) (K₀ 0 s 2) c₀
    linarith
  have hM' : ∀ τ s, |s - s₀| ≤ r → deriv (fun x => c ρ τ x 2) s = 0 →
      deriv (deriv fun x => c ρ τ x 2) s ≠ 0 := by
    intro τ s hs h0
    have := hh' τ s hs
    rw [h0, mul_zero] at this
    exact absurd this (lt_irrefl 0)
  have hS' : ∀ τ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c ρ τ x 2) s = 0 →
      deriv (fun x => c ρ τ x 2) s' = 0 → c ρ τ s 2 = c ρ τ s' 2 → s = s' := by
    intro τ s s' hs _ h0
    have := hh' τ s hs
    rw [h0, mul_zero] at this
    exact absurd this (lt_irrefl 0)
  -- the straightened knot
  have hc1 : ContDiff ℝ ∞ (c ρ 1) := hcs.comp (contDiff_const.prodMk contDiff_id)
  have hMd : M * ρ ^ 2 < d := hMρ.trans_le hμd
  obtain ⟨K, hK⟩ := exists_knot_of_window_curve hB hc1 (heq 1) (hg' 1)
    (fun s => (hclose' 1 s).trans_lt hMd)
  have hstep : MorseStep K₀ K :=
    MorseStep.of_window_curves hB hM hS hcs heq hg' (fun τ s => (hclose' τ s).trans_lt hMd) hl'
      hM' hS' zero_le_one (fun s _ => (hc0 s).symm) hK
  have hMK := isMorse_of_window_curve hB hM hS hc1 (heq 1) (hl' 1) (hM' 1) (hS' 1) hK
  have hπ : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hKd : ∀ s, |s - s₀| ≤ r → ∀ i : Fin 3,
      deriv (fun x => K 0 x i) s = deriv (fun x => c ρ 1 x i) s := by
    intro s hs i
    apply Filter.EventuallyEq.deriv_eq
    have hopen : IsOpen {x : ℝ | |x - s₀| < Real.pi} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (show |s - s₀| < Real.pi by linarith)] with x hx
    rw [hK x (le_of_lt hx)]
  have hper : ∀ (s : ℝ) (k : ℤ), K 0 (s + k * (2 * Real.pi)) = K 0 s ∧
      K₀ 0 (s + k * (2 * Real.pi)) = K₀ 0 s := fun s k =>
    ⟨(K.periodic 0).int_mul k s, (K₀.periodic 0).int_mul k s⟩
  refine ⟨K, ρ / 2, deriv (K₀ 0) s₀, by positivity, by linarith, hstep, hMK.1, hMK.2, ?_,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rw [hK s (by linarith), hK s₀ (by rw [sub_self, abs_zero]; positivity), hcstr s hs,
      hcstr s₀ (by rw [sub_self, abs_zero]; positivity), sub_self, zero_smul, add_zero]
  · intro s hs
    obtain ⟨k, hk⟩ := exists_int_abs_add_mul_two_pi_sub_le_pi s s₀
    rw [← (hper s k).1, ← (hper s k).2, hK _ hk, heq 1 _ (hs k)]
  · intro s hs
    rw [hKd s hs 0, hKd s hs 1]
    exact hg' 1 s hs
  · intro s
    obtain ⟨k, hk⟩ := exists_int_abs_add_mul_two_pi_sub_le_pi s s₀
    rw [← (hper s k).1, ← (hper s k).2, hK _ hk]
    exact (hclose' 1 _).trans_lt (hMρ.trans_le hμκ)
  · intro s hs
    have e : K.height 0 s = c ρ 1 s 2 := by
      rw [← hK s (by linarith)]
      rfl
    rw [e]
    exact hl' 1 s hs
  · intro s hs
    have e : deriv (K.height 0) s = deriv (fun x => c ρ 1 x 2) s := hKd s hs 2
    rw [e]
    exact hh' 1 s hs

end Invariance

end Kontsevich

end
