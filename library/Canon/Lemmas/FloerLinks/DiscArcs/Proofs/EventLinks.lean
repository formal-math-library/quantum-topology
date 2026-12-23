/-
The links of a moving link read with period two pi, and its branches leaving a point.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.EventArcs
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent

/-!
# The data of double points at the times of a moving link

The heights and the velocities of the shadows of the link at a time, read with period `2π`, are
those of the moving link, so the determinant at a double point of arcs has the sign of the cross
product of the moving link.  An immersed branch leaves each of its points with growing distance.

## Main results

* `FloerLinks.DiscArcs.linkAt_apply_two`, `arcDet_linkAt_pos_iff`: heights and signs.
* `FloerLinks.DiscArcs.eventually_radialSpeed_pos`: growing distance at an immersed branch.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace FloerLinks.DiscArcs

variable {F : Canon.CurveFamily} {τ : ℝ}

/-- The height of the link read with period `2π` at the parameter `2π t` is that at `t`. -/
theorem linkAt_apply_two (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (t : ℝ) :
    linkAt F hτ i (2 * Real.pi * t) 2 = F.height i (τ, t) := by
  have h : Real.pi⁻¹ * 2⁻¹ * (2 * Real.pi * t) = t := by field_simp
  simp [linkAt, Knot.Link.ofPeriodOne_apply, Canon.CurveFamily.link, h]

/-- The velocity of the shadow of the link read with period `2π`. -/
theorem shadowVelocity_linkAt (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin F.numComponents) (t : ℝ) :
    shadowVelocity (linkAt F hτ) i (2 * Real.pi * t) =
      (2 * Real.pi)⁻¹ • Canon.partialParam (F.plane i) (τ, t) := by
  have h2π : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have heq : (fun v => FoamCat.planeProj (linkAt F hτ i v)) =
      (fun u => F.plane i (τ, u)) ∘ fun v => (2 * Real.pi)⁻¹ * v := funext fun v => by
    rw [Function.comp_apply, ← planeProj_linkAt hτ, mul_inv_cancel_left₀ h2π]
  have hd : HasDerivAt (fun v => (2 * Real.pi)⁻¹ * v) (2 * Real.pi)⁻¹ (2 * Real.pi * t) := by
    simpa using (hasDerivAt_id (2 * Real.pi * t)).const_mul (2 * Real.pi)⁻¹
  rw [shadowVelocity, heq]
  refine (HasDerivAt.scomp _ ?_ hd).deriv
  rw [inv_mul_cancel_left₀ h2π]
  exact F.hasDerivAt_plane i τ t

/-- The determinant at a double point of the arcs has the sign of the cross product. -/
theorem arcDet_linkAt_pos_iff (hτ : τ ∈ Icc (0 : ℝ) 1) {a : ℕ}
    (I : Fin a → Fin F.numComponents) (q q' : Fin a) (t t' : ℝ) :
    0 < arcDet (linkAt F hτ) I ((q, 2 * Real.pi * t), q', 2 * Real.pi * t') ↔
      0 < F.cross τ (I q, t) (I q', t') := by
  have h : arcDet (linkAt F hτ) I ((q, 2 * Real.pi * t), q', 2 * Real.pi * t') =
      (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * F.cross τ (I q, t) (I q', t') := by
    simp only [arcDet, shadowVelocity_linkAt, GlFoam.det2, Canon.CurveFamily.cross,
      Canon.Link.planeCross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h, mul_pos_iff_of_pos_left]
  have := Real.two_pi_pos
  positivity

/-- An immersed branch leaves each of its points with growing distance in both directions. -/
theorem eventually_radialSpeed_pos {s p : ℝ} {y : ℝ × ℝ} {i : Fin F.numComponents}
    (hy : F.plane i (s, p) = y) (hv : Canon.partialParam (F.plane i) (s, p) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] p, 0 < (t - p) * F.radialSpeed y i (s, t) := by
  set v := Canon.partialParam (F.plane i) (s, p) with hvdef
  have hp := F.hasDerivAt_plane i s p
  have hw := Canon.hasDerivAt_param (τ := s) (t := p)
    ((Canon.contDiff_partialParam (F.contDiff_plane i)).differentiable (by simp) _)
  rw [← hvdef] at hp
  have hpos : 0 < v.1 * v.1 + v.2 * v.2 := by
    refine lt_of_le_of_ne (by nlinarith) fun h => hv (Prod.ext ?_ ?_) <;>
      dsimp <;> nlinarith
  have hd : HasDerivAt (fun t => F.radialSpeed y i (s, t)) (v.1 * v.1 + v.2 * v.2) p := by
    have h₁ := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hp).sub_const
      y.1).mul ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hw)
    have h₂ := (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hp).sub_const
      y.2).mul ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt p hw)
    refine (h₁.add h₂).congr_deriv ?_
    simp [hy, ← hvdef]
  have h₀ : F.radialSpeed y i (s, p) = 0 := by simp [Canon.CurveFamily.radialSpeed, hy]
  refine eventually_nhdsWithin_iff.2 ?_
  filter_upwards [Canon.eventually_mul_pos_of_hasDerivAt hd h₀ hpos.ne'] with t ht hne
  have := ht hne
  rw [mul_assoc] at this
  exact pos_of_mul_pos_right this hpos.le

end FloerLinks.DiscArcs

end
