/-
Flat marked connections over the bifold of the empty web have no parallel sections.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebValue.FlatClass

/-!
# Parallel sections over the bifold of the empty web

In flat gauges a parallel section of the adjoint bundle is constant.  For a marked connection the
constant commutes with the two anticommuting quaternions at the walls of the marked ball, so it
vanishes.

## Main result

* `GaugeAnalysis.EmptyWebValue.eq_zero_of_covDeriv_eq_zero`: there are no parallel sections.
-/

open scoped Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.EmptyWebFlat GaugeAnalysis.WebAtlas

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

/-- An imaginary quaternion that commutes with two anticommuting units vanishes. -/
theorem eq_zero_of_commute_anticomm {n a b : ℍ[ℝ]} (hn : n.re = 0) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a * b = -(b * a)) (hna : n * a = a * n) (hnb : n * b = b * n) : n = 0 := by
  have ha0 := HopfFlat.re_eq_zero_of_anticomm hb hab
  have h1 : star (n * a) = n * a := by
    rw [star_mul, Quaternion.star_eq_neg.2 hn, Quaternion.star_eq_neg.2 ha0, neg_mul_neg, hna]
  have h2 : n * a * b = -(b * (n * a)) := by
    rw [mul_assoc, hab, mul_neg, ← mul_assoc, hnb, mul_assoc]
  rw [Quaternion.star_eq_self.1 h1, ← Quaternion.coe_commutes] at h2
  have h3 := (smul_eq_zero.1 ((two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h2))).resolve_left
    two_ne_zero
  rw [← Quaternion.star_eq_self.1 h1] at h3
  have h4 : ∀ {q : ℍ[ℝ]}, ‖q‖ = 1 → q ≠ 0 := fun hq => norm_ne_zero_iff.1 (by simp [hq])
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right (h4 hb))).resolve_right (h4 ha)

variable {r : ℝ} {hr : 0 < r}

/-- **A flat marked connection over the bifold of the empty web has no parallel section.** -/
theorem eq_zero_of_covDeriv_eq_zero
    (c : MarkedConnection (flatAtlas hr) (markedBall r) (hopfArc r))
    (hc : ∀ i, ∀ x ∈ band i, ∀ μ ν, curvature c.form i x μ ν = 0)
    {γ : FrameZeroForm (flatAtlas hr)} (hγ : c.bundle.IsZeroForm γ)
    (hpar : ∀ i, ∀ x ∈ band i, covDeriv c.form γ i x = 0) : γ = 0 := by
  obtain ⟨G, ρ, hG, h⟩ := exists_isRootGauge c.isConnection hc
  obtain ⟨g, Φ, hF⟩ := h.exists_isRoomFrame c.spin
  -- the section is constant in the gauges
  let w : Bool × Bool → E3 → ℍ[ℝ] := fun i x => G i x * spinValue (γ i x) * star (G i x)
  have hw : ∀ i, ∀ x ∈ band i, ∀ y ∈ band i, w i x = w i y := fun i x hx y hy => by
    have ho : IsOpen (band i) := (flatAtlas hr).isOpen_domain i
    have hd : ∀ x ∈ band i, HasFDerivAt (w i) (0 : E3 →L[ℝ] ℍ[ℝ]) x := fun x hx => by
      obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1 ho x hx
      refine (hasFDerivAt_const (w i x) x).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds x hR] with y hy
      exact flatGauge_section_const c.isConnection hγ (fun z hz => congrFun (hpar i z (hsub hz)))
        hsub (fun z hz => hG i z (hsub hz)) hy (Metric.mem_ball_self hR)
    refine (convex_band i).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => ?_) hx hy
    rw [fderivWithin_of_isOpen ho hz, (hd z hz).fderiv]
  -- the rotations of the signs carry the constants into each other
  have hρ : ∀ i j, i ≠ j → ∀ s k, LiftsRotation k (ρ s) → ∀ x ∈ band i, ∀ y ∈ band j,
      w j y = k * w i x * star k := fun i j hij s k hk x hx y hy => by
    obtain ⟨a, b, ha, hb, e, hs⟩ := exists_signs hr hij s
    have h1 := h.transition_eq ha hb e
    rw [show rootSigns i j a b = s from funext hs] at h1
    have hGa := h.norm_eq_one i a ha.1
    have hGb := h.norm_eq_one j b hb.1
    have h2 := spinValue_eq_conj hγ ha hb.1 e (q := star (G j b) * k * G i a) (h1 ▸ lifts_mul
      (lifts_mul (lifts_star (liftsRotation_conjTurn hGb)).1 hk) (liftsRotation_conjTurn hGa))
    rw [hw i x hx a ha.1, hw j y hy b hb.1]
    show G j b * spinValue (γ j b) * star (G j b) = k * (G i a * _ * star (G i a)) * star k
    have h3 := (unit_mul_star hGb).1
    rw [h2]
    simp only [star_mul, star_star, mul_assoc, h3, mul_one]
    rw [← mul_assoc, h3, one_mul]
  funext i x
  by_cases hx : x ∈ band i
  swap
  · exact hγ.2.1 i x hx
  -- so they commute with the quaternions at the walls
  have hij : i ≠ (!i.1, i.2) := fun e => by simpa using congrArg Prod.fst e
  obtain ⟨-, y, -, hy, -⟩ := exists_signs hr hij fun _ => false
  have h0 := hρ i _ hij (fun _ => false) 1 (h.turn_zero ▸ liftsRotation_one) x hx y hy.1
  have h1 : ∀ k, w i x * g k = g k * w i x := fun k => by
    have h2 := hρ i _ hij _ _ (hF.liftsRotation_jump k) x hx y hy.1
    rw [h0, star_one, one_mul, mul_one] at h2
    calc w i x * g k = g k * w i x * star (g k) * g k := by rw [← h2]
      _ = g k * w i x := by rw [mul_assoc _ (star _), (unit_mul_star (hF.liftsRotation_jump k).1).2,
        mul_one]
  have h2 : (w i x).re = 0 := Quaternion.star_eq_neg.1 (by
    have h3 := Quaternion.star_eq_neg.2 (show (spinValue (γ i x)).re = 0 from rfl)
    simp only [w, star_mul, star_star, h3, mul_neg, neg_mul, mul_assoc])
  have h3 := eq_zero_of_commute_anticomm h2 (hF.liftsRotation_jump false).1
    (hF.liftsRotation_jump true).1 (hF.mul_eq_neg h c.isMarking) (h1 false) (h1 true)
  have h4 : G i x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one i x hx])
  exact spinValue_eq_zero (hγ.2.2.1 i x) ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right
    (star_ne_zero.2 h4))).resolve_left h4)

end GaugeAnalysis.EmptyWebValue

end
