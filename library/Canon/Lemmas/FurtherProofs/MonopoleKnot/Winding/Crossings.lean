/-
The number of integral values of a function on the real line with limits.
-/
import Canon.Lemmas.Analysis.AxisCrossings
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integral values of a function with limits

A function on the real line with limits which are no integers takes integral values finitely often,
if these are simple.  Their number, counted with the signs of the derivative, is the difference of
the floors of the limits.

## Main result

* `FurtherProofs.MonopoleKnot.exists_finset_sum_sign_deriv`.
-/

open Set Filter
open scoped Topology

namespace FurtherProofs.MonopoleKnot

/-- Values near a number which is no integer have the same floor and are no integers. -/
private theorem eventually_floor_eq {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) :
    ∀ᶠ b : ℝ in 𝓝 a, ⌊b⌋ = ⌊a⌋ ∧ ∀ m : ℤ, b ≠ m := by
  have h1 : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha _).symm
  filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one a)] with b hb
  have h2 : ⌊b⌋ = ⌊a⌋ := Int.floor_eq_iff.2 ⟨hb.1.le, hb.2⟩
  refine ⟨h2, fun m hm => ?_⟩
  rw [hm, Int.floor_intCast] at h2
  rw [hm, h2] at hb
  exact hb.1.false

/-- The integral values of a function are isolated if they are simple. -/
private theorem eventually_ne_intCast {h : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ h t)
    (h0 : (∃ m : ℤ, h t = m) → deriv h t ≠ 0) : ∀ᶠ s in 𝓝[≠] t, ∀ m : ℤ, h s ≠ m := by
  by_cases hm : ∃ m : ℤ, h t = m
  · have h5 := hd.hasDerivAt.eventually_ne (c := (hm.choose : ℝ)) (h0 hm)
    have hm' := hm.choose_spec
    set m := hm.choose
    have h1 : ∀ᶠ s in 𝓝[≠] t, h s ∈ Ioo ((m : ℝ) - 1) (m + 1) :=
      (hd.continuousAt.mono_left nhdsWithin_le_nhds).eventually
        (Ioo_mem_nhds (by rw [hm']; linarith) (by rw [hm']; linarith))
    filter_upwards [h1, h5] with s h2 h3 n hn
    rw [hn] at h2 h3
    have h4 : m - 1 < n := by exact_mod_cast h2.1
    have h5 : n < m + 1 := by exact_mod_cast h2.2
    exact h3 (by rw [show n = m by omega])
  · push Not at hm
    exact (hd.continuousAt.mono_left nhdsWithin_le_nhds).eventually
      ((eventually_floor_eq hm).mono fun b hb => hb.2)

/-- **The number of simple integral values** of a function with limits. -/
theorem exists_finset_sum_sign_deriv {h : ℝ → ℝ} {a b : ℝ} (ha : ∀ m : ℤ, a ≠ m)
    (hb : ∀ m : ℤ, b ≠ m) (h1 : Tendsto h atBot (𝓝 a)) (h2 : Tendsto h atTop (𝓝 b))
    (hd : Differentiable ℝ h) (h0 : ∀ t, (∃ m : ℤ, h t = m) → deriv h t ≠ 0) :
    ∃ Z : Finset ℝ, (∀ t, t ∈ Z ↔ ∃ m : ℤ, h t = m) ∧
      ∑ t ∈ Z, ((SignType.sign (deriv h t) : SignType) : ℤ) = ⌊b⌋ - ⌊a⌋ := by
  obtain ⟨A, hA⟩ := eventually_atBot.1 (h1.eventually (eventually_floor_eq ha))
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h2.eventually (eventually_floor_eq hb))
  have h3 : {t | ∃ m : ℤ, h t = m} ⊆ Ioo A B := fun t ⟨m, hm⟩ =>
    ⟨not_le.1 fun h => (hA t h).2 m hm, not_le.1 fun h => (hB t h).2 m hm⟩
  have hf : {t | ∃ m : ℤ, h t = m}.Finite := by
    by_contra hi
    obtain ⟨t, -, ht⟩ := (show Set.Infinite _ from hi).exists_accPt_of_subset_isCompact
      isCompact_Icc (h3.trans Ioo_subset_Icc_self)
    obtain ⟨s, ⟨m, hm⟩, hs⟩ := ((accPt_iff_frequently_nhdsNE.1 ht).and_eventually
      (eventually_ne_intCast (hd t) (h0 t))).exists
    exact hs m hm
  have hA' := hA (min A B) (min_le_left A B)
  have hB' := hB (max A B) (le_max_right A B)
  refine ⟨hf.toFinset, fun t => hf.mem_toFinset, ?_⟩
  rw [← hA'.1, ← hB'.1]
  let φ (s : ℝ) : ℝ := Real.pi * (h s + 1 / 2)
  have hφ : ∀ s, φ s / Real.pi - 1 / 2 = h s := fun s => by
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, add_sub_cancel_right]
  have hφd : ∀ s, HasDerivAt φ (Real.pi * deriv h s) s := fun s =>
    ((hd s).hasDerivAt.add_const _).const_mul _
  have hcos : ∀ s, Real.cos (φ s) = 0 ↔ ∃ m : ℤ, h s = m := fun s => by
    rw [Real.cos_eq_zero_iff]
    refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
    · have := mul_left_cancel₀ Real.pi_ne_zero
        (h.trans (by ring : (2 * (m : ℝ) + 1) * Real.pi / 2 = Real.pi * (m + 1 / 2)))
      linarith
    · simp only [φ, h]
      ring
  have hD : ∀ s, deriv (fun s => Real.cos (φ s)) s = -Real.sin (φ s) * (Real.pi * deriv h s) :=
    fun s => (hφd s).cos.deriv
  have hsin : ∀ s, (∃ m : ℤ, h s = m) → Real.sin (φ s) ≠ 0 := fun s hs h => by
    simpa [h, (hcos s).2 hs] using Real.sin_sq_add_cos_sq (φ s)
  have key := AxisCrossings.sum_sign_eq_floor_sub (φ := φ) (ρ := fun _ => 1)
    (D := fun s => Real.cos (φ s)) (L := fun s => Real.sin (φ s)) (Z := hf.toFinset)
    (min_le_max (a := A) (b := B)) (fun s _ => (hφd s).continuousAt.continuousWithinAt)
    (fun _ _ => one_pos) (fun _ _ => (one_mul _).symm) (fun _ _ => (one_mul _).symm)
    (fun s _ hs => by
      have h1 := (hcos s).1 hs
      rw [hD]
      exact mul_ne_zero (neg_ne_zero.2 (hsin s h1)) (mul_ne_zero Real.pi_ne_zero (h0 s h1)))
    (fun h => let ⟨m, hm⟩ := (hcos _).1 h; hA'.2 m hm)
    (fun h => let ⟨m, hm⟩ := (hcos _).1 h; hB'.2 m hm)
    (fun s => hf.mem_toFinset.trans ⟨fun h => ⟨⟨(min_le_left A B).trans (h3 h).1.le,
      (h3 h).2.le.trans (le_max_right A B)⟩, (hcos s).2 h⟩, fun h => (hcos s).1 h.2⟩)
  rw [hφ, hφ] at key
  rw [← neg_sub, ← key, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h1 := hsin s (hf.mem_toFinset.1 hs)
  rw [hD, sign_mul, sign_mul, Left.sign_neg, sign_pos Real.pi_pos, one_mul]
  rcases lt_or_gt_of_ne h1 with h1 | h1
  · simp [sign_neg h1]
  · simp [sign_pos h1]

end FurtherProofs.MonopoleKnot
