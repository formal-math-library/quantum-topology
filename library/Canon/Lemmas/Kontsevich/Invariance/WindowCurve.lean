/-
Closed curves that follow a given curve over the period around a window of a knot: they are
knots, they are Morse with pairwise different critical values, and families of them are steps.
-/
import Canon.Lemmas.Analysis.PeriodizeWindow
import Canon.Lemmas.Kontsevich.Invariance.MorseStep
import Canon.Lemmas.Kontsevich.Invariance.Window
import Canon.Lemmas.Kontsevich.Invariance.WindowInjective

/-!
# Curves on a window of a knot

A window of a knot `K₀` is an interval of parameters of radius `r < 1` around a parameter `s₀`.
A curve `c` of the line that coincides with `K₀` at the parameters at distance at least
`3 r / 4` from `s₀` describes a change of the knot inside the window; it is not periodic, but it
is followed over the period around the window by closed curves.  This file shows that such a
closed curve is a knot when `c` is a graph over a direction of the plane on the window and stays
nearer to `K₀` than the inner part of the window is to the rest of `K₀`, that it is a Morse knot
with pairwise different critical values when this holds for the heights of `c` on the window and
for `K₀`, and that a family of such curves gives a step between its knots.

## Main results

* `Kontsevich.Invariance.exists_knot_of_window_curve`: the knot that follows a curve.
* `Kontsevich.Invariance.isMorse_of_window_curve`: it is Morse, with pairwise different
  critical values.
* `Kontsevich.Invariance.MorseStep.of_window_curves`: the step of a family of curves.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Translates and derivatives -/

/-- Every parameter has a translate by a multiple of the period within `π` of a given one. -/
private theorem exists_int_abs_add_sub_le_pi (s s₀ : ℝ) :
    ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ Real.pi := by
  refine ⟨-round ((s - s₀) / (2 * Real.pi)), ?_⟩
  have h := Analysis.abs_sub_two_pi_mul_round_sub_le s s₀
  have heq : s + ((-round ((s - s₀) / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi) - s₀ =
      s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi)) - s₀ := by
    push_cast
    ring
  rw [heq]
  exact h

/-- The derivative of a periodic function is periodic. -/
private theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {T : ℝ} (hf : Function.Periodic f T) : Function.Periodic (deriv f) T := by
  intro x
  rw [← deriv_comp_add_const]
  congr 1
  funext y
  exact hf y

/-- The derivative of a coordinate of a smooth curve in space is the coordinate of the
derivative. -/
private theorem hasDerivAt_coord {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (i : Fin 3) (s : ℝ) : HasDerivAt (fun x => c x i) (deriv c s i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    (hc.differentiable (by simp) s).hasDerivAt

/-! ### A closed curve that follows a curve on a window

In this section `g` is a closed curve that coincides, over the period around `s₀`, with a curve
`c` which coincides with the knot `K₀` at distance at least `3 r / 4` from `s₀`. -/

section Core

variable {K₀ : Knot3} {s₀ r : ℝ} {c g : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The closed curve coincides with the knot at the parameters without a translate in the
inner part of the window. -/
private theorem eq_knot_of_forall_le (hper : Function.Periodic g (2 * Real.pi))
    (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s) {s : ℝ}
    (hs : ∀ k : ℤ, 3 * r / 4 ≤ |s + k * (2 * Real.pi) - s₀|) : g s = K₀ 0 s := by
  obtain ⟨k, hk⟩ := exists_int_abs_add_sub_le_pi s s₀
  rw [← hper.int_mul k s, hgc _ hk, heq _ (hs k), (K₀.periodic 0).int_mul k s]

/-- The closed curve coincides with the curve near every parameter of the open period around
the window. -/
private theorem eventuallyEq_curve (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s) {s : ℝ}
    (hs : |s - s₀| < Real.pi) : g =ᶠ[nhds s] c := by
  have hopen : IsOpen {x : ℝ | |x - s₀| < Real.pi} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds hs] with x hx using hgc x (le_of_lt hx)

/-- The closed curve coincides with the knot near every parameter without a translate in the
open window. -/
private theorem eventuallyEq_knot (hper : Function.Periodic g (2 * Real.pi))
    (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s) (hr : 0 < r) {s : ℝ}
    (hs : ∀ k : ℤ, r ≤ |s + k * (2 * Real.pi) - s₀|) : g =ᶠ[nhds s] K₀ 0 := by
  have hopen : IsOpen {x : ℝ | |x - s| < r / 4} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hmem : s ∈ {x : ℝ | |x - s| < r / 4} := by
    show |s - s| < r / 4
    rw [sub_self, abs_zero]
    linarith
  filter_upwards [hopen.mem_nhds hmem] with x hx
  refine eq_knot_of_forall_le hper hgc heq fun k => ?_
  have h1 := hs k
  have h2 : |s + k * (2 * Real.pi) - s₀| ≤ |x + k * (2 * Real.pi) - s₀| + |x - s| := by
    have h3 : s + k * (2 * Real.pi) - s₀ = x + k * (2 * Real.pi) - s₀ - (x - s) := by ring
    rw [h3]
    exact abs_sub _ _
  have h4 : |x - s| < r / 4 := hx
  linarith

/-- The velocity of the closed curve vanishes nowhere, if the curve is a graph over a direction
of the plane on the window. -/
private theorem deriv_ne_zero_of_window (hr0 : 0 < r) (hr1 : r < 1) (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic g (2 * Real.pi)) (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s) {ν₀ ν₁ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c x 0) s * ν₀ + deriv (fun x => c x 1) s * ν₁) (s : ℝ) :
    deriv g s ≠ 0 := by
  have hpi := Real.two_le_pi
  by_cases h : ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ r
  · obtain ⟨k, hk⟩ := h
    have h1 : deriv g s = deriv c (s + k * (2 * Real.pi)) := by
      rw [← (periodic_deriv hper).int_mul k s]
      exact (eventuallyEq_curve hgc (by linarith)).deriv_eq
    rw [h1]
    intro h0
    have h2 := hg _ hk
    rw [(hasDerivAt_coord hc 0 _).deriv, (hasDerivAt_coord hc 1 _).deriv, h0] at h2
    simp at h2
  · simp only [not_exists, not_le] at h
    rw [(eventuallyEq_knot hper hgc heq hr0 fun k => (h k).le).deriv_eq]
    exact K₀.deriv_ne_zero 0 s

/-- The closed curve is injective up to the period, if the curve is a graph over a direction of
the plane on the window and is nearer to the knot than the inner part of the window is to the
rest of the knot. -/
private theorem exists_int_of_window_curve {d c₀ η : ℝ} (hB : IsWindowBase K₀ s₀ r d c₀ η)
    (hc : ContDiff ℝ ∞ c) (hper : Function.Periodic g (2 * Real.pi))
    (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s) {ν₀ ν₁ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c x 0) s * ν₀ + deriv (fun x => c x 1) s * ν₁)
    (hclose : ∀ s, dist (c s) (K₀ 0 s) < d) (s t : ℝ) (hst : g s = g t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hr0 := hB.r_pos
  have hr1 := hB.r_lt
  have hpi := Real.two_le_pi
  have hIcc : ∀ x, x ∈ Icc (s₀ - r) (s₀ + r) ↔ |x - s₀| ≤ r := fun x => by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hIoo : ∀ x, x ∈ Ioo (s₀ - r) (s₀ + r) ↔ |x - s₀| < r := fun x => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine exists_int_of_window hper (A := s₀ - r) (B := s₀ + r) (ν₀ := ν₀) (ν₁ := ν₁)
    (by linarith) (by linarith) ?_ ?_ ?_ s t hst
  · -- on the window the closed curve is the curve, a graph over the direction
    have hd : ∀ (i : Fin 3) (x : ℝ), DifferentiableAt ℝ (fun y => c y i) x := fun i x =>
      (hasDerivAt_coord hc i x).differentiableAt
    have hmono : StrictMonoOn (fun x => c x 0 * ν₀ + c x 1 * ν₁) (Icc (s₀ - r) (s₀ + r)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx => ?_
      · exact fun x _ => (((hd 0 x).mul_const ν₀).add ((hd 1 x).mul_const ν₁)).continuousAt
          |>.continuousWithinAt
      · rw [interior_Icc] at hx
        have h1 := hg x ((hIcc x).1 (Ioo_subset_Icc_self hx))
        rwa [deriv_fun_add ((hd 0 x).mul_const ν₀) ((hd 1 x).mul_const ν₁),
          deriv_mul_const (hd 0 x), deriv_mul_const (hd 1 x)]
    refine hmono.congr fun x hx => ?_
    have h1 := (hIcc x).1 hx
    show c x 0 * ν₀ + c x 1 * ν₁ = g x 0 * ν₀ + g x 1 * ν₁
    rw [hgc x (by linarith)]
  · -- off the window the closed curve is the knot
    intro x y hx hy hxy
    have hx' : g x = K₀ 0 x := eq_knot_of_forall_le hper hgc heq fun k => by
      have h1 := hx k
      rw [hIoo, not_lt] at h1
      linarith
    have hy' : g y = K₀ 0 y := eq_knot_of_forall_le hper hgc heq fun k => by
      have h1 := hy k
      rw [hIoo, not_lt] at h1
      linarith
    exact (K₀.injective' 0 0 x y (by rw [← hx', ← hy', hxy])).2
  · -- a point of the window is not a point of the rest
    intro x hx y hy hxy
    have hx1 : |x - s₀| ≤ r := (hIcc x).1 hx
    have hy1 : ∀ k : ℤ, r < |y + k * (2 * Real.pi) - s₀| := fun k => by
      have h1 := hy k
      rwa [hIcc, not_le] at h1
    have hy' : g y = K₀ 0 y := eq_knot_of_forall_le hper hgc heq fun k => by
      have h1 := hy1 k
      linarith
    rw [hgc x (by linarith), hy'] at hxy
    by_cases h34 : |x - s₀| ≤ 3 * r / 4
    · have h1 := hB.sep x h34 y fun k => (hy1 k).le
      have h2 := hclose x
      rw [hxy, dist_comm] at h2
      linarith
    · rw [not_le] at h34
      rw [heq x h34.le] at hxy
      obtain ⟨k, hk⟩ := (K₀.injective' 0 0 x y hxy).2
      have h1 := hy1 k
      rw [show y + k * (2 * Real.pi) = x by linarith] at h1
      linarith

/-- A critical point of the height of the closed curve with a translate in the window is,
after the translation, a critical point of the height of the curve, with the same height and
the same second derivative. -/
private theorem crit_of_mem_window (hr1 : r < 1) (hper : Function.Periodic g (2 * Real.pi))
    (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s) {s : ℝ} {k : ℤ}
    (hk : |s + k * (2 * Real.pi) - s₀| ≤ r) :
    deriv (fun x => g x 2) s = deriv (fun x => c x 2) (s + k * (2 * Real.pi)) ∧
      deriv (deriv fun x => g x 2) s = deriv (deriv fun x => c x 2) (s + k * (2 * Real.pi)) ∧
      g s 2 = c (s + k * (2 * Real.pi)) 2 := by
  have hpi := Real.two_le_pi
  have hper2 : Function.Periodic (fun x => g x 2) (2 * Real.pi) := fun x => by
    show g (x + 2 * Real.pi) 2 = g x 2
    rw [hper x]
  have hE : (fun x => g x 2) =ᶠ[nhds (s + k * (2 * Real.pi))] fun x => c x 2 :=
    (eventuallyEq_curve hgc (by linarith)).mono fun x hx => by
      show g x 2 = c x 2
      rw [hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [← (periodic_deriv hper2).int_mul k s]
    exact hE.deriv_eq
  · rw [← (periodic_deriv (periodic_deriv hper2)).int_mul k s]
    exact hE.deriv.deriv_eq
  · rw [← hper.int_mul k s, hgc _ (by linarith)]

/-- A critical point of the height of the closed curve without a translate in the window is a
critical point of the height of the knot, with the same height and the same second
derivative. -/
private theorem crit_of_forall_lt (hr0 : 0 < r) (hper : Function.Periodic g (2 * Real.pi))
    (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s) {s : ℝ}
    (hs : ∀ k : ℤ, r < |s + k * (2 * Real.pi) - s₀|) :
    deriv (fun x => g x 2) s = deriv (K₀.height 0) s ∧
      deriv (deriv fun x => g x 2) s = deriv (deriv (K₀.height 0)) s ∧
      g s 2 = K₀.height 0 s := by
  have hE : (fun x => g x 2) =ᶠ[nhds s] K₀.height 0 :=
    (eventuallyEq_knot hper hgc heq hr0 fun k => (hs k).le).mono fun x hx => by
      show g x 2 = K₀ 0 x 2
      rw [hx]
  exact ⟨hE.deriv_eq, hE.deriv.deriv_eq, hE.self_of_nhds⟩

/-- The critical points of the height of the closed curve are nondegenerate, if those of the
knot and those of the curve on the window are. -/
private theorem deriv_deriv_ne_zero_of_window (hr0 : 0 < r) (hr1 : r < 1) (hM₀ : K₀.IsMorse)
    (hper : Function.Periodic g (2 * Real.pi)) (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s)
    (hM : ∀ s, |s - s₀| ≤ r → deriv (fun x => c x 2) s = 0 →
      deriv (deriv fun x => c x 2) s ≠ 0)
    (s : ℝ) (hs : deriv (fun x => g x 2) s = 0) : deriv (deriv fun x => g x 2) s ≠ 0 := by
  by_cases h : ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ r
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h1, h2, -⟩ := crit_of_mem_window hr1 hper hgc hk
    rw [h2]
    exact hM _ hk (h1 ▸ hs)
  · simp only [not_exists, not_le] at h
    obtain ⟨h1, h2, -⟩ := crit_of_forall_lt hr0 hper hgc heq h
    rw [h2]
    exact hM₀ 0 s (h1 ▸ hs)

/-- The critical values of the height of the closed curve are pairwise different, if those of
the knot and those of the curve on the window are, the heights of the curve on the window are
near a level and the critical levels of the knot outside the window are far from it. -/
private theorem exists_int_of_window_crit {d c₀ η : ℝ} (hB : IsWindowBase K₀ s₀ r d c₀ η)
    (hS₀ : HasDistinctCriticalValues K₀) (hper : Function.Periodic g (2 * Real.pi))
    (hgc : ∀ s, |s - s₀| ≤ Real.pi → g s = c s)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s)
    (hl : ∀ s, |s - s₀| ≤ r → |c s 2 - c₀| < η)
    (hS : ∀ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c x 2) s = 0 →
      deriv (fun x => c x 2) s' = 0 → c s 2 = c s' 2 → s = s')
    (s s' : ℝ) (hs : deriv (fun x => g x 2) s = 0) (hs' : deriv (fun x => g x 2) s' = 0)
    (hss' : g s 2 = g s' 2) : ∃ k : ℤ, s - s' = k * (2 * Real.pi) := by
  have hr0 := hB.r_pos
  have hr1 := hB.r_lt
  -- a critical level of the window is not a critical level of the rest
  have hmixed : ∀ x y : ℝ, deriv (fun z => g z 2) x = 0 → deriv (fun z => g z 2) y = 0 →
      g x 2 = g y 2 → (∃ k : ℤ, |x + k * (2 * Real.pi) - s₀| ≤ r) →
      ¬ ∀ k : ℤ, r < |y + k * (2 * Real.pi) - s₀| := by
    rintro x y - hy hxy ⟨k, hk⟩ hy'
    obtain ⟨-, -, h3⟩ := crit_of_mem_window hr1 hper hgc hk
    obtain ⟨h4, -, h6⟩ := crit_of_forall_lt hr0 hper hgc heq hy'
    have h7 := hl _ hk
    have h8 := hB.level y hy' (h4 ▸ hy)
    rw [← h6, ← hxy, h3] at h8
    linarith
  by_cases h : ∃ k : ℤ, |s + k * (2 * Real.pi) - s₀| ≤ r
  · by_cases h' : ∃ k : ℤ, |s' + k * (2 * Real.pi) - s₀| ≤ r
    · obtain ⟨k, hk⟩ := h
      obtain ⟨k', hk'⟩ := h'
      obtain ⟨h1, -, h3⟩ := crit_of_mem_window hr1 hper hgc hk
      obtain ⟨h1', -, h3'⟩ := crit_of_mem_window hr1 hper hgc hk'
      have h4 := hS _ _ hk hk' (h1 ▸ hs) (h1' ▸ hs') (by rw [← h3, ← h3', hss'])
      exact ⟨k' - k, by push_cast; linarith⟩
    · simp only [not_exists, not_le] at h'
      exact absurd h' (hmixed s s' hs hs' hss' h)
  · by_cases h' : ∃ k : ℤ, |s' + k * (2 * Real.pi) - s₀| ≤ r
    · simp only [not_exists, not_le] at h
      exact absurd h (hmixed s' s hs' hs hss'.symm h')
    · simp only [not_exists, not_le] at h h'
      obtain ⟨h1, -, h3⟩ := crit_of_forall_lt hr0 hper hgc heq h
      obtain ⟨h1', -, h3'⟩ := crit_of_forall_lt hr0 hper hgc heq h'
      exact hS₀ s s' (h1 ▸ hs) (h1' ▸ hs') (by rw [← h3, ← h3', hss'])

end Core

/-! ### The knot that follows a curve, and the step of a family of curves -/

/-- A smooth curve that coincides with the knot `K₀` outside the inner part of a window, is a
graph over a direction of the plane on the window and is nearer to `K₀` than the inner part of
the window is to the rest of `K₀`, closes up to a knot: a knot that follows the curve over the
period around the window. -/
theorem exists_knot_of_window_curve {K₀ : Knot3} {s₀ r d c₀ η : ℝ}
    (hB : IsWindowBase K₀ s₀ r d c₀ η) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s) {ν₀ ν₁ : ℝ}
    (hg : ∀ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c x 0) s * ν₀ + deriv (fun x => c x 1) s * ν₁)
    (hclose : ∀ s, dist (c s) (K₀ 0 s) < d) :
    ∃ K : Knot3, ∀ s, |s - s₀| ≤ Real.pi → K 0 s = c s := by
  have hr0 := hB.r_pos
  have hr1 := hB.r_lt
  have hpi := Real.two_le_pi
  -- the difference of the curve and the knot, made periodic
  have hB₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.2 - K₀ 0 p.2 :=
    (hc.comp contDiff_snd).sub ((K₀.contDiff 0).comp contDiff_snd)
  obtain ⟨B, hBs, hBper, hBeq⟩ := Analysis.exists_periodic_eq_window (B₀ := fun _ s => c s - K₀ 0 s)
    hB₀ (s₀ := s₀) (r := 3 * r / 4) (by linarith) fun τ s hs => by rw [heq s hs, sub_self]
  have hgs : ContDiff ℝ ∞ fun s => K₀ 0 s + B 0 s :=
    (K₀.contDiff 0).add (hBs.comp (contDiff_const.prodMk contDiff_id))
  have hper : Function.Periodic (fun s => K₀ 0 s + B 0 s) (2 * Real.pi) := fun s => by
    show K₀ 0 (s + 2 * Real.pi) + B 0 (s + 2 * Real.pi) = K₀ 0 s + B 0 s
    rw [K₀.periodic 0 s, hBper 0 s]
  have hgc : ∀ s, |s - s₀| ≤ Real.pi → K₀ 0 s + B 0 s = c s := fun s hs => by
    rw [hBeq 0 s hs, add_sub_cancel]
  exact ⟨Knot.Link.ofContDiff (fun _ s => K₀ 0 s + B 0 s) (fun _ => hgs) (fun _ => hper)
    (fun _ s => deriv_ne_zero_of_window hr0 hr1 hc hper hgc heq hg s)
    (fun i j s t h => ⟨Subsingleton.elim i j,
      exists_int_of_window_curve hB hc hper hgc heq hg hclose s t h⟩), hgc⟩

/-- A knot that follows, over the period around a window of the Morse knot `K₀` with pairwise
different critical values, a curve that coincides with `K₀` outside the inner part of the
window, is a Morse knot with pairwise different critical values if on the window the heights of
the curve are within `η` of `c₀`, its critical points are nondegenerate and its critical values
are pairwise different.  The smoothness of the curve is not used. -/
theorem isMorse_of_window_curve {K₀ : Knot3} {s₀ r d c₀ η : ℝ}
    (hB : IsWindowBase K₀ s₀ r d c₀ η) (hM₀ : K₀.IsMorse) (hS₀ : HasDistinctCriticalValues K₀)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (_hc : ContDiff ℝ ∞ c)
    (heq : ∀ s, 3 * r / 4 ≤ |s - s₀| → c s = K₀ 0 s)
    (hl : ∀ s, |s - s₀| ≤ r → |c s 2 - c₀| < η)
    (hM : ∀ s, |s - s₀| ≤ r → deriv (fun x => c x 2) s = 0 →
      deriv (deriv fun x => c x 2) s ≠ 0)
    (hS : ∀ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c x 2) s = 0 →
      deriv (fun x => c x 2) s' = 0 → c s 2 = c s' 2 → s = s')
    {K : Knot3} (hK : ∀ s, |s - s₀| ≤ Real.pi → K 0 s = c s) :
    K.IsMorse ∧ HasDistinctCriticalValues K := by
  refine ⟨fun i t ht => ?_, fun s s' hs hs' hss' => ?_⟩
  · rw [Subsingleton.elim i 0] at ht ⊢
    exact deriv_deriv_ne_zero_of_window hB.r_pos hB.r_lt hM₀ (K.periodic 0) hK heq hM t ht
  · exact exists_int_of_window_crit hB hS₀ (K.periodic 0) hK heq hl hS s s' hs hs' hss'

/-- A jointly smooth family of curves that coincide with the Morse knot `K₀` with pairwise
different critical values outside the inner part of a window, are graphs over one direction of
the plane on the window, are nearer to `K₀` than the inner part of the window is to the rest of
`K₀`, and whose heights on the window are within `η` of `c₀`, with nondegenerate critical
points and pairwise different critical values, gives a step between the knots that follow its
curves at two times. -/
theorem MorseStep.of_window_curves {K₀ : Knot3} {s₀ r d c₀ η : ℝ}
    (hB : IsWindowBase K₀ s₀ r d c₀ η) (hM₀ : K₀.IsMorse) (hS₀ : HasDistinctCriticalValues K₀)
    {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2)
    (heq : ∀ τ s, 3 * r / 4 ≤ |s - s₀| → c τ s = K₀ 0 s) {ν₀ ν₁ : ℝ}
    (hg : ∀ τ s, |s - s₀| ≤ r →
      0 < deriv (fun x => c τ x 0) s * ν₀ + deriv (fun x => c τ x 1) s * ν₁)
    (hclose : ∀ τ s, dist (c τ s) (K₀ 0 s) < d)
    (hl : ∀ τ s, |s - s₀| ≤ r → |c τ s 2 - c₀| < η)
    (hM : ∀ τ s, |s - s₀| ≤ r → deriv (fun x => c τ x 2) s = 0 →
      deriv (deriv fun x => c τ x 2) s ≠ 0)
    (hS : ∀ τ s s', |s - s₀| ≤ r → |s' - s₀| ≤ r → deriv (fun x => c τ x 2) s = 0 →
      deriv (fun x => c τ x 2) s' = 0 → c τ s 2 = c τ s' 2 → s = s')
    {a b : ℝ} (hab : a ≤ b) {K K' : Knot3} (hK : ∀ s, |s - s₀| ≤ Real.pi → K 0 s = c a s)
    (hK' : ∀ s, |s - s₀| ≤ Real.pi → K' 0 s = c b s) : MorseStep K K' := by
  have hr0 := hB.r_pos
  have hr1 := hB.r_lt
  have hpi := Real.two_le_pi
  -- the difference of the curves and the knot, made periodic
  have hB₀ : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 - K₀ 0 p.2 :=
    hc.sub ((K₀.contDiff 0).comp contDiff_snd)
  obtain ⟨B, hBs, hBper, hBeq⟩ := Analysis.exists_periodic_eq_window
    (B₀ := fun τ s => c τ s - K₀ 0 s) hB₀ (s₀ := s₀) (r := 3 * r / 4) (by linarith)
    fun τ s hs => by rw [heq τ s hs, sub_self]
  have hγs : ContDiff ℝ ∞ fun p : ℝ × ℝ => K₀ 0 p.2 + B p.1 p.2 :=
    ((K₀.contDiff 0).comp contDiff_snd).add hBs
  have hper : ∀ τ, Function.Periodic (fun s => K₀ 0 s + B τ s) (2 * Real.pi) := fun τ s => by
    show K₀ 0 (s + 2 * Real.pi) + B τ (s + 2 * Real.pi) = K₀ 0 s + B τ s
    rw [K₀.periodic 0 s, hBper τ s]
  have hγc : ∀ τ s, |s - s₀| ≤ Real.pi → K₀ 0 s + B τ s = c τ s := fun τ s hs => by
    rw [hBeq τ s hs, add_sub_cancel]
  have hcτ : ∀ τ, ContDiff ℝ ∞ (c τ) := fun τ => hc.comp (contDiff_const.prodMk contDiff_id)
  -- a knot that follows a curve of the family is the closed curve of its time
  have hext : ∀ (L : Knot3) (τ : ℝ), (∀ s, |s - s₀| ≤ Real.pi → L 0 s = c τ s) →
      ∀ s, L 0 s = K₀ 0 s + B τ s := by
    intro L τ hL s
    obtain ⟨k, hk⟩ := exists_int_abs_add_sub_le_pi s s₀
    rw [← (L.periodic 0).int_mul k s, hL _ hk, ← hγc τ _ hk]
    exact (hper τ).int_mul k s
  exact MorseStep.of_curves (γ := fun τ s => K₀ 0 s + B τ s) hab one_pos hγs hper
    (fun u _ s => deriv_ne_zero_of_window hr0 hr1 (hcτ u) (hper u) (hγc u) (heq u) (hg u) s)
    (fun u _ s t h =>
      exists_int_of_window_curve hB (hcτ u) (hper u) (hγc u) (heq u) (hg u) (hclose u) s t h)
    (fun u _ s hs =>
      deriv_deriv_ne_zero_of_window hr0 hr1 hM₀ (hper u) (hγc u) (heq u) (hM u) s hs)
    ∅
    (fun u _ _ s s' hs hs' hss' =>
      exists_int_of_window_crit hB hS₀ (hper u) (hγc u) (heq u) (hl u) (hS u) s s' hs hs' hss')
    (hext K a hK) (hext K' b hK')

end Invariance

end Kontsevich

end
