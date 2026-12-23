/-
Continuous angles of the images of all directions under linear maps of the plane.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.AngleLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle

/-!
# Angles of all directions

A family of linear maps of the plane which keep the orientation has a continuous angle of the images
of all directions at once. It grows with the direction, by half a turn when the direction turns by
half a turn.

## Main definitions

* `IsTurnLift X Y Λ D`: the function `Λ` is such an angle, for the linear maps with the columns `X`
  and `Y`.

## Main results

* `exists_isTurnLift`: it exists on star-shaped open sets.
-/

open Set Filter Kuperberg
open scoped Topology Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- On the set `D` the number `Λ z φ` is an angle of the image of the direction with the angle `φ`
under the linear map which sends `1` to `X z` and `i` to `Y z`, in full turns. -/
structure IsTurnLift {E : Type*} [TopologicalSpace E] (X Y : E → ℂ) (Λ : E → ℝ → ℝ) (D : Set E) :
    Prop where
  isAngleOn : IsAngleOn (fun q : E × ℝ => Real.cos (2 * π * q.2) * X q.1 +
    Real.sin (2 * π * q.2) * Y q.1) (fun q => Λ q.1 q.2) (D ×ˢ univ)
  add_half : ∀ z ∈ D, ∀ φ, Λ z (φ + 1 / 2) = Λ z φ + 1 / 2
  strictMono : ∀ z ∈ D, StrictMono (Λ z)

/-- The angle between two vectors in positive order. -/
theorem exists_int_of_im_pos {v w : ℂ} {a b : ℝ} (ha : IsAngle v.re v.im a)
    (hb : IsAngle w.re w.im b) (h : 0 < (conj v * w).im) :
    ∃ n : ℤ, b - a - n ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨r, hr, e⟩ := isAngle_iff.1 (isAngle_sub ha hb)
  have h1 : 0 < r * Real.sin (2 * π * (b - a)) := by
    rw [mul_comm, e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
    exact h
  have h2 : 0 < Real.sin (2 * π * (b - a)) := pos_of_mul_pos_right h1 hr.le
  have h3 : Real.sin (2 * π * (b - a)) = Real.sin (2 * π * Int.fract (b - a)) := by
    have h4 : 2 * π * (b - a) = 2 * π * Int.fract (b - a) + ⌊b - a⌋ * (2 * π) := by
      rw [Int.fract]
      ring
    rw [h4, Real.sin_add_int_mul_two_pi]
  rw [h3] at h2
  have h5 := Int.fract_nonneg (b - a)
  have h6 := Int.fract_lt_one (b - a)
  refine ⟨⌊b - a⌋, h5.lt_of_ne fun (h7 : 0 = Int.fract (b - a)) => ?_, ?_⟩
  · rw [← h7] at h2
    simp at h2
  · by_contra! h7
    change 1 / 2 ≤ Int.fract (b - a) at h7
    have h8 : 0 ≤ Real.sin (2 * π * Int.fract (b - a) - π) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at h8
    linarith

/-- **The angle of the images of all directions** exists on a star-shaped open set. -/
theorem exists_isTurnLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y : E → ℂ}
    {D : Set E} {x₀ : E} (hD : StarConvex ℝ x₀ D) (hDo : IsOpen D) (hx₀ : x₀ ∈ D)
    (hX : ContinuousOn X D) (hY : ContinuousOn Y D) (hpos : ∀ z ∈ D, 0 < (conj (X z) * Y z).im) :
    ∃ Λ, IsTurnLift X Y Λ D := by
  set f : E × ℝ → ℂ := fun q => Real.cos (2 * π * q.2) * X q.1 + Real.sin (2 * π * q.2) * Y q.1
    with hf
  have him : ∀ z φ φ', (conj (f (z, φ)) * f (z, φ')).im =
      Real.sin (2 * π * (φ' - φ)) * (conj (X z) * Y z).im := fun z φ φ' => by
    rw [hf, mul_sub, Real.sin_sub]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have h0 : ∀ q ∈ D ×ˢ (univ : Set ℝ), f q ≠ 0 := fun q hq hq0 => by
    have h1 := him q.1 q.2 (q.2 + 1 / 4)
    rw [show (q.1, q.2) = q from rfl, hq0, map_zero, zero_mul, Complex.zero_im, add_sub_cancel_left,
      show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two, one_mul] at h1
    exact (hpos q.1 hq.1).ne h1
  have hfc : ContinuousOn f (D ×ˢ univ) := by
    have h1 : MapsTo Prod.fst (D ×ˢ (univ : Set ℝ)) D := fun q hq => hq.1
    exact (Continuous.continuousOn (by fun_prop)).mul (hX.comp continuousOn_fst h1) |>.add
      ((Continuous.continuousOn (by fun_prop)).mul (hY.comp continuousOn_fst h1))
  obtain ⟨a, ha⟩ := exists_isAngleOn (isSimplyConnected_of_starConvex
    (hD.prod (starConvex_univ (0 : ℝ))) ⟨(x₀, 0), hx₀, mem_univ _⟩) (hDo.prod isOpen_univ) hfc h0
  have hac : ∀ z ∈ D, Continuous fun φ : ℝ => a (z, φ) := fun z hz =>
    ha.continuousOn.comp_continuous (by fun_prop) fun φ => ⟨hz, mem_univ _⟩
  -- less than half a turn
  have key : ∀ z ∈ D, ∀ φ φ' : ℝ, φ < φ' → φ' < φ + 1 / 2 →
      a (z, φ') - a (z, φ) ∈ Ioo 0 (1 / 2) := by
    intro z hz φ φ' h1 h2
    have h3 : ∀ φ' ∈ Ioo φ (φ + 1 / 2), ∃ n : ℤ, a (z, φ') - a (z, φ) - n ∈ Ioo (0 : ℝ) (1 / 2) :=
      fun φ' hφ' => exists_int_of_im_pos (ha.isAngle (z, φ) ⟨hz, mem_univ _⟩)
        (ha.isAngle (z, φ') ⟨hz, mem_univ _⟩) (by
          rw [him]
          exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hφ'.1])
            (by nlinarith [Real.pi_pos, hφ'.2])) (hpos z hz))
    have h4 : ∀ r : ℝ, (∀ n : ℤ, r - n ∉ Ioo (0 : ℝ) (1 / 2)) →
        r ∉ Ioo 0 (a (z, φ') - a (z, φ)) ∧ r ∉ Ioo (a (z, φ') - a (z, φ)) 0 := fun r hr => by
      have h5 : ContinuousOn (fun φ' => a (z, φ') - a (z, φ)) (Icc φ φ') :=
        ((hac z hz).sub continuous_const).continuousOn
      constructor <;> intro h6
      · obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Ioo h1.le h5 (by simpa using h6)
        obtain ⟨n, hn⟩ := h3 ρ ⟨hρ.1, hρ.2.trans h2⟩
        exact hr n hn
      · obtain ⟨ρ, hρ, rfl⟩ := intermediate_value_Ioo' h1.le h5 (by simpa using h6)
        obtain ⟨n, hn⟩ := h3 ρ ⟨hρ.1, hρ.2.trans h2⟩
        exact hr n hn
    obtain ⟨n, hn⟩ := h3 φ' ⟨h1, h2⟩
    have h5 : ∀ (m n : ℤ) (x : ℝ), x = m ∨ x = m + 1 / 2 → x - n ∉ Ioo (0 : ℝ) (1 / 2) := by
      rintro m n x (rfl | rfl) ⟨h6, h7⟩
      · have h8 : (0 : ℝ) < (m - n : ℤ) := by push_cast; linarith
        have h9 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; linarith
        have h8' : 0 < m - n := by exact_mod_cast h8
        have h9' : m - n < 1 := by exact_mod_cast h9
        omega
      · have h8 : (-1 : ℝ) < (m - n : ℤ) := by push_cast; linarith
        have h9 : ((m - n : ℤ) : ℝ) < 0 := by push_cast; linarith
        have h8' : -1 < m - n := by exact_mod_cast h8
        have h9' : m - n < 0 := by exact_mod_cast h9
        omega
    have h6 := (h4 (1 / 2) fun n => h5 0 n _ (.inr (by simp))).1
    have h7 := (h4 (-1 / 2) fun n => h5 (-1) n _ (.inr (by push_cast; ring))).2
    simp only [mem_Ioo, not_and, not_lt] at h6 h7
    have h8 : a (z, φ') - a (z, φ) ≤ 1 / 2 := h6 (by norm_num)
    have h9 : -1 / 2 ≤ a (z, φ') - a (z, φ) := by
      by_contra! h
      exact absurd (h7 h) (by norm_num)
    have hn1 : (n : ℝ) < 1 := by linarith [hn.1]
    have hn2 : (-1 : ℝ) < n := by linarith [hn.2]
    have hn1' : n < 1 := by exact_mod_cast hn1
    have hn2' : -1 < n := by exact_mod_cast hn2
    obtain rfl : n = 0 := by omega
    simpa using hn
  refine ⟨fun z φ => a (z, φ), ha, fun z hz φ => ?_, fun z hz => ?_⟩
  · have h1 := key z hz φ (φ + 1 / 4) (by linarith) (by linarith)
    have h2 := key z hz (φ + 1 / 4) (φ + 1 / 2) (by linarith) (by linarith)
    have h3 : f (z, φ + 1 / 2) = f (z, φ) * -1 := by
      have h4 : 2 * π * (φ + 1 / 2) = 2 * π * φ + π := by ring
      simp only [hf, h4, Real.cos_add_pi, Real.sin_add_pi]
      push_cast
      ring
    have h4 : IsAngle (-1 : ℂ).re (-1 : ℂ).im (1 / 2) := by
      rw [show (-1 : ℂ).re = -1 by simp, show (-1 : ℂ).im = 0 by simp, IsAngle,
        show 2 * π * (1 / 2) = π by ring, Real.sin_pi, Real.cos_pi]
      norm_num
    obtain ⟨m, hm⟩ := exists_int_of_isAngle
      (isAngle_complex_mul (ha.isAngle (z, φ) ⟨hz, mem_univ _⟩) h4)
      (h3 ▸ ha.isAngle (z, φ + 1 / 2) ⟨hz, mem_univ _⟩)
    have h5 : (m : ℝ) < 1 := by linarith [h1.2, h2.2]
    have h6 : (-1 : ℝ) < m := by linarith [h1.1, h2.1]
    have h5' : m < 1 := by exact_mod_cast h5
    have h6' : -1 < m := by exact_mod_cast h6
    obtain rfl : m = 0 := by omega
    simpa using hm
  · have h1 : ∀ n : ℕ, ∀ φ φ' : ℝ, φ < φ' → φ' < φ + n / 4 → a (z, φ) < a (z, φ') := fun n => by
      induction n with
      | zero => exact fun φ φ' h2 h3 => by simp at h3; linarith
      | succ n ih =>
        intro φ φ' h2 h3
        push_cast at h3
        by_cases h4 : φ' ≤ φ + 1 / 4
        · linarith [(key z hz φ φ' h2 (by linarith)).1]
        · rw [not_le] at h4
          linarith [(key z hz φ (φ + 1 / 4) (by linarith) (by linarith)).1,
            ih (φ + 1 / 4) φ' h4 (by linarith)]
    intro φ φ' h2
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * (φ' - φ))
    exact h1 n φ φ' h2 (by linarith)

end FurtherProofs.KuperbergFramed
