/-
A configuration at which the product of the forms of the wheel does not vanish.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.WheelSign

/-!
# The wheel does not vanish

At a certain configuration of three bulk points, one above the other, and three boundary points the
product of the volume forms of the wheel is not zero.

## Main results

* `FurtherProofs.SeamWheel.exists_wheelForm_ne_zero`: the configuration.
* `FurtherProofs.SeamWheel.exists_sign_wheelForm`: **the sign and the configuration**, on the
  standard basis.
-/

open BVBFV
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The derivative along a coordinate on the slope of the plateau in this coordinate. -/
theorem fderiv_boxPlateau_single_ne_zero {n : ℕ} {c a : Fin n → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (ha : a j ≠ 0) (hd : deriv plateau (a j * (u j - c j)) ≠ 0)
    (h : ∀ i, |a i * (u i - c i)| < 2) :
    fderiv ℝ (boxPlateau c a) u (EuclideanSpace.single j 1) ≠ 0 := by
  rw [fderiv_boxPlateau_single]
  exact mul_ne_zero (mul_ne_zero ha hd) (Finset.prod_ne_zero_iff.2 fun i _ =>
    (plateau_pos_iff.2 (h i)).ne')

/-- Where the first component does not vanish. -/
theorem cornerMap_ne_zero {σ : E₄ → ℝ} {c a : Fin (3 + 1) → ℝ} {i j : Fin (3 + 1)} {z : E₄ × E₄}
    (h1 : ∀ k, |z.1 k| < 100) (h2 : ∀ k, |z.2 k| < 100) (hσ : σ z.2 ≠ 0)
    (h : ∀ k, |a k * (relativePosition z.1 z.2 k - c k)| < 2) : cornerMap σ c a i j z 0 ≠ 0 := by
  show window 100 z.1 * window 100 z.2 * σ z.2 * boxPlateau c a (relativePosition z.1 z.2) ≠ 0
  rw [(eventually_window_eq_one (by norm_num) h1).self_of_nhds,
    (eventually_window_eq_one (by norm_num) h2).self_of_nhds, one_mul, one_mul]
  exact mul_ne_zero hσ (boxPlateau_pos_iff.2 h).ne'

theorem relativePosition_vec (x y : Fin (3 + 1) → ℝ) :
    relativePosition (WithLp.toLp 2 x) (WithLp.toLp 2 y) = !₂[(y 0)⁻¹ * x 0, (y 0)⁻¹ * (x 1 - y 1),
      (y 0)⁻¹ * (x 2 - y 2), (y 0)⁻¹ * (x 3 - y 3)] := by
  ext k
  fin_cases k
  · exact relativePosition_apply_zero _ _
  · exact relativePosition_apply (by decide) _ _
  · exact relativePosition_apply (by decide) _ _
  · exact relativePosition_apply (by decide) _ _

theorem forall_abs_lt {b a₀ a₁ a₂ a₃ : ℝ} (h0 : |a₀| < b) (h1 : |a₁| < b) (h2 : |a₂| < b)
    (h3 : |a₃| < b) (k : Fin (3 + 1)) : |![a₀, a₁, a₂, a₃] k| < b := by
  fin_cases k
  exacts [h0, h1, h2, h3]

/-- **There is a configuration at which the product does not vanish.** -/
theorem exists_wheelForm_ne_zero : ∃ P : ConfigurationVector 3 3 3, (∀ v, 0 < P.1 v 0) ∧
    slopeBox 0 (horizontalLift 3 (P.2 0)) ≠ 0 ∧ slopeBox 1 (horizontalLift 3 (P.2 1)) ≠ 0 ∧
      ∀ r : Fin 3 → Fin 3, r 2 = 0 →
        wedgeValue (wheelForm 1 r P) (blockFrame (wheelFrame 1 P)) ≠ 0 := by
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := exists_deriv_plateau
  obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := exists_deriv_smoothTransition
  have t0 : t ≠ 0 := by linarith
  have tt : t * t < 4 := by nlinarith
  have tt' : 1 < t * t := by nlinarith
  set p : ℝ := 2 + t / 10 with hp
  have p1 : 21 / 10 < p := by linarith
  have p2 : p < 22 / 10 := by linarith
  have p0 : p ≠ 0 := by linarith
  have tp : t * p < 44 / 10 := by nlinarith
  have tp' : 21 / 10 < t * p := by nlinarith
  have ttp : t * (t * p) < 88 / 10 := by nlinarith
  have ttp' : 0 < t * (t * p) := by nlinarith
  let x : Fin 3 → Fin (3 + 1) → ℝ :=
    ![![t, s, 0, 0], ![t * p, s + t, 0, 0], ![35 / 2 * t, s + t, t * (t * p), 0]]
  let y : Fin 3 → Fin 3 → ℝ := fun j => ![10 * (j : ℕ) + t, 0, 0]
  let P : ConfigurationVector 3 3 3 := (fun v => WithLp.toLp 2 (x v), fun j => WithLp.toLp 2 (y j))
  have hpos : ∀ v, 0 < P.1 v 0 := fun v => by
    fin_cases v
    · show 0 < t
      linarith
    · show 0 < t * p
      linarith
    · show 0 < 35 / 2 * t
      linarith
  have hlt : ∀ v k, |P.1 v k| < 100 := fun v => by
    fin_cases v
    · exact forall_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num)
    · exact forall_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (by norm_num) (by norm_num)
    · exact forall_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
        (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) (by norm_num)
  have hml : relativePosition (P.1 1) (P.1 0) = !₂[p, 1, 0, 0] := by
    refine (relativePosition_vec (x 1) (x 0)).trans (congrArg (WithLp.toLp 2) ?_)
    show ![t⁻¹ * (t * p), t⁻¹ * (s + t - s), t⁻¹ * (0 - 0), t⁻¹ * (0 - 0)] = ![p, 1, 0, 0]
    rw [inv_mul_cancel_left₀ t0, add_sub_cancel_left, inv_mul_cancel₀ t0, sub_self, mul_zero]
  have hhl : relativePosition (P.1 2) (P.1 0) = !₂[35 / 2, 1, t * p, 0] := by
    refine (relativePosition_vec (x 2) (x 0)).trans (congrArg (WithLp.toLp 2) ?_)
    show ![t⁻¹ * (35 / 2 * t), t⁻¹ * (s + t - s), t⁻¹ * (t * (t * p) - 0), t⁻¹ * (0 - 0)] = _
    rw [mul_comm (35 / 2) t, inv_mul_cancel_left₀ t0, add_sub_cancel_left, inv_mul_cancel₀ t0,
      sub_zero, inv_mul_cancel_left₀ t0, sub_self, mul_zero]
  have hhm : relativePosition (P.1 2) (P.1 1) = !₂[35 / 2 * p⁻¹, 0, t, 0] := by
    refine (relativePosition_vec (x 2) (x 1)).trans (congrArg (WithLp.toLp 2) ?_)
    show ![(t * p)⁻¹ * (35 / 2 * t), (t * p)⁻¹ * (s + t - (s + t)),
      (t * p)⁻¹ * (t * (t * p) - 0), (t * p)⁻¹ * (0 - 0)] = _
    rw [sub_self, mul_zero, sub_zero, sub_self, mul_zero, show (t * p)⁻¹ * (35 / 2 * t) =
      35 / 2 * p⁻¹ by field_simp, show (t * p)⁻¹ * (t * (t * p)) = t by field_simp]
  have q1 : 795 / 100 < 35 / 2 * p⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ (by linarith)]
    linarith
  have q2 : 35 / 2 * p⁻¹ < 834 / 100 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
    linarith
  have t1 : |t| < 2 := abs_lt.2 ⟨by linarith, ht2⟩
  have z2 : ∀ a : ℝ, |a * (0 - 0)| < 2 := fun a => by norm_num
  have ep : (10 : ℝ) * (p - 2) = t := by rw [hp]; ring
  have bml : ∀ k, |![(10 : ℝ), 5, 10, 10] k * (relativePosition (P.1 1) (P.1 0) k -
      ![2, 1, 0, 0] k)| < 2 := fun k => by
    rw [hml]
    fin_cases k
    · show |(10 : ℝ) * (p - 2)| < 2
      rwa [ep]
    · show |(5 : ℝ) * (1 - 1)| < 2
      norm_num
    · exact z2 10
    · exact z2 10
  have bhl : ∀ k, |![(10 : ℝ), 20, 1, 1] k * (relativePosition (P.1 2) (P.1 0) k -
      ![35 / 2, 1, 3, 0] k)| < 2 := fun k => by
    rw [hhl]
    fin_cases k
    · show |(10 : ℝ) * (35 / 2 - 35 / 2)| < 2
      norm_num
    · show |(20 : ℝ) * (1 - 1)| < 2
      norm_num
    · show |(1 : ℝ) * (t * p - 3)| < 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact z2 1
  have bhm : ∀ k, |![(2 : ℝ), 100, 1, 10] k * (relativePosition (P.1 2) (P.1 1) k -
      ![8, 0, 0, 0] k)| < 2 := fun k => by
    rw [hhm]
    fin_cases k
    · show |(2 : ℝ) * (35 / 2 * p⁻¹ - 8)| < 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact z2 100
    · show |(1 : ℝ) * (t - 0)| < 2
      rwa [one_mul, sub_zero]
    · exact z2 10
  have bout : ∀ (j : Fin 3) k, |(1 : ℝ) * (horizontalLift 3 (P.2 j) k -
      (![0, 10 * (j : ℕ), 0, 0] : Fin (3 + 1) → ℝ) k)| < 2 := fun j k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [horizontalLift_apply_zero]
      exact z2 1
    · rw [horizontalLift_apply_succ]
      fin_cases i
      · show |(1 : ℝ) * (10 * (j : ℕ) + t - 10 * (j : ℕ))| < 2
        rwa [add_sub_cancel_left, one_mul]
      · exact z2 1
      · exact z2 1
  have bslope : ∀ j : Fin 3, slopeBox j (horizontalLift 3 (P.2 j)) ≠ 0 := fun j => by
    refine (boxPlateau_pos_iff.2 fun k => ?_).ne'
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [horizontalLift_apply_zero]
      exact z2 1
    · rw [horizontalLift_apply_succ]
      fin_cases i
      · show |(1 : ℝ) * (10 * (j : ℕ) + t - (10 * (j : ℕ) + 2))| < 2
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · exact z2 (1 / 2)
      · exact z2 (1 / 2)
  have bscale : ∀ k, |![(1 : ℝ), 1 / 4, 1, 1] k * (P.1 0 k - 0)| < 2 := fun k => by
    fin_cases k
    · show |(1 : ℝ) * (t - 0)| < 2
      rwa [one_mul, sub_zero]
    · show |(1 / 4 : ℝ) * (s - 0)| < 2
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · exact z2 1
    · exact z2 1
  refine ⟨P, hpos, bslope 0, bslope 1, fun r hr => ?_⟩
  have hH : fderiv ℝ (boxPlateau ![2, 1, 0, 0] ![10, 5, 10, 10])
      (relativePosition (P.1 1) (P.1 0)) (unit 1) = 0 := by
    refine fderiv_boxPlateau_single_eq_zero ?_
    rw [hml]
    show |(5 : ℝ) * (1 - 1)| ≤ 1
    norm_num
  have hK : fderiv ℝ (boxPlateau ![8, 0, 0, 0] ![2, 100, 1, 10])
      (relativePosition (P.1 2) (P.1 1)) (unit 0) = 0 := by
    refine fderiv_boxPlateau_single_eq_zero ?_
    rw [hhm]
    show |(2 : ℝ) * (35 / 2 * p⁻¹ - 8)| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine (wedgeValue_wheelForm_frame (ρ := 1) hpos hlt
    (cornerMap_ne_zero (hlt 1) (hlt 0) one_ne_zero bml)
    (cornerMap_ne_zero (hlt 2) (hlt 1) one_ne_zero bhm) (cornerMap_ne_zero (hlt 2) (hlt 0)
      (Real.smoothTransition.pos_of_pos hs1).ne' bhl) hH hK).trans_ne ?_
  have ht' : deriv plateau t ≠ 0 := by
    rw [ht]
    norm_num
  have hout : ∀ j : Fin 3, fderiv ℝ (outerBox j) (horizontalLift 3 (P.2 j)) (unit 1) ≠ 0 :=
    fun j => by
      refine fderiv_boxPlateau_single_ne_zero one_ne_zero ?_ (bout j)
      show deriv plateau (1 * (10 * (j : ℕ) + t - 10 * (j : ℕ))) ≠ 0
      rwa [add_sub_cancel_left, one_mul]
  have hpow : ∀ v (m : ℕ), (P.1 v 0)⁻¹ ^ m ≠ 0 := fun v m =>
    pow_ne_zero m (inv_ne_zero (hpos v).ne')
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hout 2)
    (hout 0)) (hout 1)) (mul_ne_zero (hpow _ _) ?_)) (mul_ne_zero (hpow _ _) ?_))
      (mul_ne_zero (hpow _ _) (mul_ne_zero (boxPlateau_pos_iff.2 bhl).ne' ?_)))
        (mul_ne_zero (bslope 2) ?_)
  · refine fderiv_boxPlateau_single_ne_zero (by norm_num) ?_ bml
    rw [show relativePosition (P.1 ((1 : Equiv.Perm (Fin 3)) 1))
      (P.1 ((1 : Equiv.Perm (Fin 3)) 0)) = !₂[p, 1, 0, 0] from hml]
    show deriv plateau (10 * (p - 2)) ≠ 0
    rwa [ep]
  · refine fderiv_boxPlateau_single_ne_zero one_ne_zero ?_ bhm
    rw [show relativePosition (P.1 ((1 : Equiv.Perm (Fin 3)) 2))
      (P.1 ((1 : Equiv.Perm (Fin 3)) 1)) = !₂[35 / 2 * p⁻¹, 0, t, 0] from hhm]
    show deriv plateau (1 * (t - 0)) ≠ 0
    rwa [one_mul, sub_zero]
  · exact hs.trans_ne one_ne_zero
  · rw [hr]
    have h0 : relativePosition (P.1 0) (P.1 0) 0 = 1 := by
      rw [relativePosition_apply_zero, inv_mul_cancel₀ (hpos 0).ne']
    have h1 : relativePosition (P.1 0) (P.1 0) 1 = 0 := by
      rw [relativePosition_apply (by decide), sub_self, mul_zero]
    refine (congrArg₂ (fun a b => a * fderiv ℝ scaleBox (P.1 0) (unit 0) +
      b * fderiv ℝ scaleBox (P.1 0) (unit 1)) h0 h1).trans_ne ?_
    show 1 * fderiv ℝ scaleBox (P.1 0) (unit 0) + 0 * fderiv ℝ scaleBox (P.1 0) (unit 1) ≠ 0
    rw [one_mul, zero_mul, add_zero]
    refine fderiv_boxPlateau_single_ne_zero one_ne_zero ?_ bscale
    show deriv plateau (1 * (t - 0)) ≠ 0
    rwa [one_mul, sub_zero]

/-- **The product of the forms of the wheel has one sign and does not vanish identically.** -/
theorem exists_sign_wheelForm : ∃ κ : ℝ,
    (∀ (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → Fin 3) (P : ConfigurationVector 3 3 3),
      (∀ v, 0 < P.1 v 0) → 0 ≤ κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) *
        slopeBox 1 (horizontalLift 3 (P.2 1)) *
          wedgeValue (wheelForm ρ r P) (configurationBasis 3 3 3))) ∧
    ∃ P : ConfigurationVector 3 3 3, (∀ v, 0 < P.1 v 0) ∧ ∀ r : Fin 3 → Fin 3, r 2 = 0 →
      0 < κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) * slopeBox 1 (horizontalLift 3 (P.2 1)) *
        wedgeValue (wheelForm 1 r P) (configurationBasis 3 3 3)) := by
  obtain ⟨κ, hκ, h⟩ := exists_wedgeValue_eq_frame
  have hnn : ∀ (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → Fin 3) (P : ConfigurationVector 3 3 3),
      (∀ v, 0 < P.1 v 0) → 0 ≤ κ * (slopeBox 0 (horizontalLift 3 (P.2 0)) *
        slopeBox 1 (horizontalLift 3 (P.2 1)) *
          wedgeValue (wheelForm ρ r P) (configurationBasis 3 3 3)) := fun ρ r P hP => by
    rw [h ρ (carry (P.1 (ρ 1)) (P.1 (ρ 0))) (carry (P.1 (ρ 2)) (P.1 (ρ 1)))]
    refine (mul_nonneg (mul_self_nonneg κ)
      (wedgeValue_wheelForm_nonneg (ρ := ρ) (r := r) hP)).trans_eq ?_
    rw [wheelFrame]
    ring
  obtain ⟨P, hP, h0, h1, hr⟩ := exists_wheelForm_ne_zero
  refine ⟨κ, hnn, P, hP, fun r hr2 => (hnn 1 r P hP).lt_of_ne' ?_⟩
  rw [h 1 (carry (P.1 1) (P.1 0)) (carry (P.1 2) (P.1 1))]
  exact mul_ne_zero hκ (mul_ne_zero (mul_ne_zero h0 h1) (mul_ne_zero hκ (hr r hr2)))

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
