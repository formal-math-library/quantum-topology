/-
The linking number of two stacked vertical bands of the thickened torus, seen in space.
-/
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Canon.Lemmas.Skein.Height
import Canon.Lemmas.Skein.TorusSlopeLinking
import Canon.Lemmas.Skein.TorusTwistLinking

/-!
# Stacked slope bands

Vertical bands over two slope curves of the torus, the first pushed to positive and the second to
negative heights, are carried by `Skein.TorusChart.thickTorusEmbedding` to bands of `ℝ³` whose
edges lie on nested tori of revolution.

## Main results

* `GaussLinking.gaussLinking_torusPoint_slope_pair`: an outer `(p, q)` curve and an inner
  `(p', q')` curve link `p q'` times.
* `Skein.totalLinkingIntegral_stack_slopeBands`: the stack of the bands over `(p, q)` and
  `(p', q')` has total linking number `pq + p'q' + 2pq'`.
-/

open Real Set Function
open scoped Manifold ContDiff

namespace GaussLinking

/-- Slope curves on nested tori of revolution: an outer `(p, q)` curve and an inner `(p', q')`
curve have Gauss linking integral `4π p q'`. -/
theorem gaussLinking_torusPoint_slope_pair (p q p' q' : ℤ) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ')
    (h : ρ' < ρ) (h4 : ρ < 4) :
    gaussLinking (2 * π) (fun s => torusPoint ρ (p * s) (q * s))
      (fun u => torusPoint ρ' (p' * u) (q' * u)) = 4 * π * p * q' := by
  have hfam := gaussLinking_eq_of_smooth_family
    (g₁ := fun _ s => torusPoint ρ (p * s) (q * s))
    (g₂ := fun v u => torusPoint (ρ' * cos v ^ 2) (p' * u) (q' * u)) (T := 2 * π)
    (contDiff_torusPoint_slope (f := fun _ => ρ) contDiff_const p q)
    (contDiff_torusPoint_slope (f := fun x => ρ' * cos x.1 ^ 2)
      (contDiff_const.mul ((contDiff_cos.comp contDiff_fst).pow 2)) p' q')
    (fun _ s => torusPoint_slope_periodic ρ p q s)
    (fun v u => torusPoint_slope_periodic (ρ' * cos v ^ 2) p' q' u)
    (fun v s t => torusPoint_ne (mul_nonneg h0 (sq_nonneg _))
      (lt_of_le_of_lt (by nlinarith [cos_sq_le_one v, sq_nonneg (cos v)]) h) h4 _ _ _ _)
    0 (π / 2)
  simp only [cos_zero, one_pow, mul_one, cos_pi_div_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at hfam
  have hρ : 0 < ρ := lt_of_le_of_lt h0 h
  have e : (fun u : ℝ => torusPoint 0 (p' * u) (q' * u)) =
      fun u => (fun v => torusPoint 0 0 v) (q' * u) := by
    funext u
    exact torusPoint_zero _ _
  rw [hfam, e, gaussLinking_comp_int_mul_right (contDiff_torusPoint_slope_curve ρ p q)
    contDiff_torusPoint_core torusPoint_core_periodic
    (fun s t => torusPoint_ne le_rfl hρ h4 _ _ _ _) q',
    gaussLinking_torusPoint_slope_core p q hρ h4]
  ring

end GaussLinking

noncomputable section

namespace Skein

open GaussLinking TorusChart
open Knot (coords3 coords3_apply)

/-- The vertical band of heights `[-1, 1]` over the slope-`(p, q)` curve of the torus. -/
def slopeBand (p q : ℤ) : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ :=
  fun _ x => (Torus.slopeParam p q x.1, x.2)

/-- The band over a curve of coprime slope is a family of bands. -/
theorem isBandFamily_slopeBand {p q : ℤ} (h : IsCoprime p q) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (slopeBand p q) := by
  have hne : p ≠ 0 ∨ q ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [hcon.1, hcon.2] at h
    exact not_isCoprime_zero_zero h
  have hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (Torus.slopeParam p q) (fun _ => 0) 1 :=
    isBandFamily_verticalBand_const (I := (𝓡 1).prod (𝓡 1))
      (γ := fun _ : Fin 1 => Torus.slopeParam p q) (m := fun _ => 0) (r := fun _ => 1)
      (fun _ => one_pos) (fun _ => Torus.contMDiff_slopeParam p q)
      (fun _ => Torus.periodic_slopeParam p q)
      (fun _ t => Torus.mfderiv_slopeParam_ne_zero hne t)
      (fun _ t t' e => (Torus.slopeParam_eq_iff h).1 e)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ t => BoundarylessManifold.isInteriorPoint)
  have e : slopeBand p q =
      fun _ : Fin 1 => verticalBand (Torus.slopeParam p q) (fun _ => 0) 1 := by
    funext _ x
    simp [slopeBand, verticalBand_apply]
  rw [e]
  exact hb

/-- The stack of the bands over two slope curves, seen in space. -/
def stackedSlopeBands (p q p' q' : ℤ) : Fin (1 + 1) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun i x => thickTorusEmbedding
    (Fin.append (fun k y => ((slopeBand p q k y).1, Height.up (slopeBand p q k y).2))
      (fun k y => ((slopeBand p' q' k y).1, Height.down (slopeBand p' q' k y).2)) i x)

/-- An edge of the upper band of a stack. -/
theorem edgeCurve_stackedSlopeBands_zero (p q p' q' : ℤ) (t : ℝ) :
    edgeCurve (stackedSlopeBands p q p' q') 0 t =
      fun s => torusPoint (radius (Height.up t)) (p * (2 * π * s)) (q * (2 * π * s)) := by
  funext s
  have h1 : 2 * π * p * s = p * (2 * π * s) := by ring
  have h2 : 2 * π * q * s = q * (2 * π * s) := by ring
  simp only [edgeCurve, stackedSlopeBands]
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, Fin.append_left]
  simp only [slopeBand, Torus.slopeParam, thickTorusEmbedding_exp, coords3_apply,
    torusPoint, h1, h2]
  rfl

/-- An edge of the lower band of a stack. -/
theorem edgeCurve_stackedSlopeBands_one (p q p' q' : ℤ) (t : ℝ) :
    edgeCurve (stackedSlopeBands p q p' q') 1 t =
      fun s => torusPoint (radius (Height.down t)) (p' * (2 * π * s)) (q' * (2 * π * s)) := by
  funext s
  have h1 : 2 * π * p' * s = p' * (2 * π * s) := by ring
  have h2 : 2 * π * q' * s = q' * (2 * π * s) := by ring
  simp only [edgeCurve, stackedSlopeBands]
  rw [show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_right]
  simp only [slopeBand, Torus.slopeParam, thickTorusEmbedding_exp, coords3_apply,
    torusPoint, h1, h2]
  rfl

/-- The Gauss linking integral of curves of two nested tori, over the unit period. -/
theorem gaussLinking_unit_slope (p q p' q' : ℤ) {s t : ℝ} (h : t < s) :
    gaussLinking 1 (fun u => torusPoint (radius s) (p * (2 * π * u)) (q * (2 * π * u)))
        (fun u => torusPoint (radius t) (p' * (2 * π * u)) (q' * (2 * π * u))) =
      4 * π * p * q' ∧
    gaussLinking 1 (fun u => torusPoint (radius t) (p' * (2 * π * u)) (q' * (2 * π * u)))
        (fun u => torusPoint (radius s) (p * (2 * π * u)) (q * (2 * π * u))) =
      4 * π * p * q' := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have hr : radius t < radius s := by
    unfold radius
    linarith [Real.arctan_strictMono h]
  have hpair := gaussLinking_torusPoint_slope_pair p q p' q' (radius_pos t).le hr
    (radius_lt_four s)
  have hsymm := gaussLinking_symm (T := 2 * π) (by positivity)
    (contDiff_torusPoint_slope_curve (radius s) (p : ℝ) q)
    (contDiff_torusPoint_slope_curve (radius t) (p' : ℝ) q')
    fun u v => torusPoint_ne (radius_pos t).le hr (radius_lt_four s) _ _ _ _
  constructor
  · have h1 := gaussLinking_comp_mul_left hpi (2 * π)
      (fun u => torusPoint (radius s) (p * u) (q * u))
      (fun u => torusPoint (radius t) (p' * u) (q' * u))
    rw [div_self hpi, hpair] at h1
    exact h1
  · have h1 := gaussLinking_comp_mul_left hpi (2 * π)
      (fun u => torusPoint (radius t) (p' * u) (q' * u))
      (fun u => torusPoint (radius s) (p * u) (q * u))
    rw [div_self hpi, ← hsymm, hpair] at h1
    exact h1

/-- The total linking integral of the stack of the bands over the slopes `(p, q)` and
`(p', q')`. -/
theorem totalLinkingIntegral_stack_slopeBands (p q p' q' : ℤ) :
    totalLinkingIntegral (stackedSlopeBands p q p' q') =
      4 * π * ((p * q + p' * q' + 2 * p * q' : ℤ) : ℝ) := by
  have hu : Height.up (-1) < Height.up 1 := Real.exp_lt_exp.2 (by norm_num)
  have hd : Height.down (-1) < Height.down 1 := neg_lt_neg (Real.exp_lt_exp.2 (by norm_num))
  have h10 : ∀ a b : ℝ, Height.down a < Height.up b := fun a b =>
    (Height.down_neg a).trans (Height.up_pos b)
  rw [totalLinkingIntegral, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [edgeCurve_stackedSlopeBands_zero, edgeCurve_stackedSlopeBands_one]
  rw [(gaussLinking_unit_slope p q p q hu).1, (gaussLinking_unit_slope p q p' q' (h10 _ _)).1,
    (gaussLinking_unit_slope p q p' q' (h10 _ _)).2, (gaussLinking_unit_slope p' q' p' q' hd).1]
  push_cast
  ring

end Skein
