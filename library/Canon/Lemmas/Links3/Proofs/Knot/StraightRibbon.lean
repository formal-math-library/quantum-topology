/-
The straight ribbons along a framed link and the ribbon of a framed knot.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Ribbons
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Knot.FramedRibbon
import Canon.Lemmas.Knot.FramedComponent
import Canon.Other.Proofs.Knot.Framed.Sphere

/-!
# Straight ribbons and the ribbon of a framed knot

The proofs map a strip along every component of a framed link of a vector space: the point at
height `t` is the point of the core moved by `ε t` times the vector of the field. Officially the
ribbon of a framed knot in `ℝ³` is a set, the distances in it do not depend on the lengths of the
vectors, and it must not meet itself. For a field of unit length the official ribbon of half width
`ε` is the set covered by the strip of the proofs, when that strip is injective.

## Main definitions

* `StraightRibbon.unitFramedLink`: an official framed knot with its field scaled to unit length, as
  a framed link of the proofs.

## Main results

* `StraightRibbon.ribbon_eq_bandPoint`: the points of the two ribbons.
* `StraightRibbon.isRibbon_iff_bandSet_ribbon`: the two ribbons.
-/

open Real
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.StraightRibbon

/-- **The points of the ribbons.** On the ribbon of the proofs along a component of a framed link
in `ℝ³`, the point at height `t` is the official point at the signed distance `ε t ‖v‖`, where `v`
is the vector of the field. -/
theorem ribbon_eq_bandPoint {n : ℕ} (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ)
    (i : Fin n) (s t : ℝ) : K.toPeriodOneFramed.toFramedLink.ribbon ε i (s, t) =
      (K.component i).bandPoint (ε * t * ‖K.framing i (2 * π * s)‖) (2 * π * s) := by
  show K.toFun i (2 * π * s) + (ε * t) • K.framing i (2 * π * s) = K.toFun i (2 * π * s) +
    (ε * t * ‖K.framing i (2 * π * s)‖ / ‖K.framing i (2 * π * s)‖) • K.framing i (2 * π * s)
  rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (K.framing_ne_zero i _))]

/-- An official framed knot in `ℝ³`, with its field scaled to unit length, as a framed link of the
proofs. -/
def unitFramedLink (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    Canon.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  (Knot.FramedLink.withFraming K.toLink (fun i t => ‖K.framing i t‖⁻¹ • K.framing i t)
    (fun i => ((K.contDiff_framing i).norm ℝ fun t => K.framing_ne_zero i t).inv
      (fun t => norm_ne_zero_iff.2 (K.framing_ne_zero i t)) |>.smul (K.contDiff_framing i))
    (fun i t => by simp only [K.periodic_framing i t])
    fun i t c h => K.not_tangent i t (‖K.framing i t‖ * c) (by
      rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (K.framing_ne_zero i t)),
        one_smul])).toPeriodOneFramed.toFramedLink

/-- The point at height `t` of the ribbon of the proofs is the official point at the signed
distance `ε t`. -/
theorem ribbon_unitFramedLink (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε s t : ℝ) :
    (unitFramedLink K).ribbon ε (0 : Fin 1) (s, t) = K.bandPoint (ε * t) (2 * π * s) := by
  show K.toFun 0 (2 * π * s) + (ε * t) • (‖K.framing 0 (2 * π * s)‖⁻¹ • K.framing 0 (2 * π * s)) = _
  rw [smul_smul, Knot.FramedLink.bandPoint, div_eq_mul_inv]

/-- **The ribbon of a framed knot.** A set is officially the ribbon of half width `ε` of a framed
knot in `ℝ³` exactly when `ε` is positive, the ribbon of half width `ε` of the proofs, taken along
the field of unit length, does not meet itself, and the set is what this ribbon covers. -/
theorem isRibbon_iff_bandSet_ribbon (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) :
    K.IsRibbon ε B ↔ 0 < ε ∧
      (∀ s t s' t', |t| ≤ 1 → |t'| ≤ 1 →
        (unitFramedLink K).ribbon ε (0 : Fin 1) (s, t) =
          (unitFramedLink K).ribbon ε (0 : Fin 1) (s', t') → t = t' ∧ ∃ k : ℤ, s = s' + k) ∧
      B = Skein.bandSet ((unitFramedLink K).ribbon ε) := by
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  refine and_congr_right fun hε => ?_
  have habs : ∀ t, |t| ≤ 1 → ε * t ∈ Set.Icc (-ε) ε := fun t ht =>
    ⟨by nlinarith [(abs_le.1 ht).1], by nlinarith [(abs_le.1 ht).2]⟩
  have hpoint : ∀ a s, a ∈ Set.Icc (-ε) ε → |a / ε| ≤ 1 ∧
      (unitFramedLink K).ribbon ε (0 : Fin 1) (s / (2 * π), a / ε) = K.bandPoint a s :=
    fun a s ha => ⟨by rw [abs_div, abs_of_pos hε, div_le_one hε]; exact abs_le.2 ha,
      by rw [ribbon_unitFramedLink, mul_div_cancel₀ _ hε.ne', mul_div_cancel₀ _ hπ]⟩
  refine and_congr ⟨fun h s t s' t' ht ht' e => ?_, fun h a ha b hb s t e => ?_⟩ ?_
  · rw [ribbon_unitFramedLink, ribbon_unitFramedLink] at e
    obtain ⟨h1, k, hk⟩ := h _ (habs t ht) _ (habs t' ht') _ _ e
    exact ⟨mul_left_cancel₀ hε.ne' h1, k, mul_left_cancel₀ hπ (by linarith)⟩
  · obtain ⟨ha1, ha2⟩ := hpoint a s ha
    obtain ⟨hb1, hb2⟩ := hpoint b t hb
    obtain ⟨h1, k, hk⟩ := h _ _ _ _ ha1 hb1 (ha2.trans (e.trans hb2.symm))
    refine ⟨(div_left_inj' hε.ne').1 h1, k, ?_⟩
    rw [div_eq_iff hπ, add_mul, div_mul_cancel₀ _ hπ] at hk
    linarith
  · refine Eq.congr_right (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨a, ha, s, rfl⟩
      exact ⟨(0 : Fin 1), _, _, (hpoint a s ha).1, (hpoint a s ha).2⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      exact ⟨_, habs t ht, _, ribbon_unitFramedLink K ε s t⟩

end Published3.Links.StraightRibbon

end
