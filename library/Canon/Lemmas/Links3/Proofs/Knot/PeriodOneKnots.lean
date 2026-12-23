/-
Knots, complements of links and framings of closed curves, of period one and of period `2π`.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Links3.Proofs.Knot.FramingNumber
import Canon.Lemmas.Links3.Proofs.Knot.LinkBasic
import Canon.Published3.Knot.Framing
import Canon.Published3.Knot.ZeroFramed

/-!
# Knots, complements and framings in periods one and `2π`

Some proofs use links of `ℝ³` whose components are curves of period one (`Canon.Link`), and framed
links of this kind (`Canon.SpatialFramedLink`).  The change of parameter `t ↦ 2πt` identifies them
with the official ones.

## Main results

* `Published3.Links.isKnot_iff_exists_link`: the knots are the official links with one component.
* `Published3.Links.complement_toPeriodOne`: a link keeps its complement.
* `Published3.Links.closedCurve_isFraming_iff`: the official framings are the framings of smooth
  closed curves that never stop.
* `Published3.Links.isZeroFramed_iff`: the zero-framed links are the same.
-/

open scoped Manifold ContDiff
open Real

namespace Published3.Links

/-- **Knots.**  A link of period one is a knot exactly when it is an official link with one
component, read in period one. -/
theorem isKnot_iff_exists_link {M : Canon.Link} :
    M.IsKnot ↔
      ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K.toPeriodOne = M := by
  constructor
  · intro hM
    obtain ⟨⟨m, L⟩, rfl⟩ := LinkBasic.link_agreement.1.2 M
    obtain rfl : m = 1 := hM
    exact ⟨L, rfl⟩
  · rintro ⟨K, rfl⟩
    rfl

/-- **Complements of links.**  A link has the same complement in `ℝ³` in either period. -/
theorem complement_toPeriodOne {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.complement = L.complement :=
  congrArg (·ᶜ) (LinkBasic.image_agreement L)

/-- **Framings of closed curves.**  The field `v` along `γ`, read with period `2π`, is an official
framing exactly when `γ` is a smooth closed curve of period one that never stops and `v` is a
framing of it. -/
theorem closedCurve_isFraming_iff {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} :
    ClosedCurve.IsFraming (fun t => γ ((2 * π)⁻¹ * t)) (fun t => v ((2 * π)⁻¹ * t)) ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ 1 ∧ (∀ t, deriv γ t ≠ 0) ∧ Canon.IsFraming γ v := by
  have hp : 2 * π ≠ 0 := by positivity
  have hread : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
      (fun t => (fun s => f ((2 * π)⁻¹ * s)) (2 * π * t)) = f := fun f =>
    funext fun t => congrArg f (inv_mul_cancel_left₀ hp t)
  have hsmooth : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun t => f ((2 * π)⁻¹ * t)) ↔ ContDiff ℝ ∞ f := fun f =>
    ⟨fun h => hread f ▸ h.comp (contDiff_const.mul contDiff_id),
      fun h => h.comp (contDiff_const.mul contDiff_id)⟩
  have hper : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
      Function.Periodic (fun t => f ((2 * π)⁻¹ * t)) (2 * π) ↔ Function.Periodic f 1 := fun f => by
    constructor
    · intro h t
      have := h (2 * π * t)
      simp only [mul_add, inv_mul_cancel₀ hp, inv_mul_cancel_left₀ hp] at this
      exact this
    · intro h t
      simp only [mul_add, inv_mul_cancel₀ hp]
      exact h _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h6 : ∀ t, LinearIndependent ℝ ![(2 * π)⁻¹ • deriv γ t, v t] := fun t => by
      have := h5 (2 * π * t)
      rwa [deriv_comp_mul_left, inv_mul_cancel_left₀ hp] at this
    have h7 : ∀ t, (2 * π)⁻¹ • deriv γ t ≠ 0 := fun t => (h6 t).ne_zero 0
    refine ⟨(hsmooth γ).1 h1, (hper γ).1 h2, fun t h => h7 t (by rw [h, smul_zero]),
      (hsmooth v).1 h3, (hper v).1 h4, fun t c h => ?_⟩
    refine (LinearIndependent.pair_iff' (h7 t)).1 (h6 t) (c * (2 * π)) ?_
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hp, mul_one, h]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨(hsmooth γ).2 h1, (hper γ).2 h2, (hsmooth v).2 h4, (hper v).2 h5, fun t => ?_⟩
    rw [deriv_comp_mul_left, LinearIndependent.pair_iff' (smul_ne_zero (inv_ne_zero hp) (h3 _))]
    exact fun a h => h6 ((2 * π)⁻¹ * t) (a * (2 * π)⁻¹) (by rw [← h, smul_smul])

/-- **Zero-framed links.**  The framing numbers of a framed link of period one all vanish exactly
when the same framed link, read with period `2π`, is officially zero-framed. -/
theorem isZeroFramed_iff {F : Canon.SpatialFramedLink} :
    F.IsZeroFramed ↔
      FramedLink.IsZeroFramed (Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)) :=
  forall_congr' fun _ => framingNumber_eq_iff_isSelfLinkingNumber

end Published3.Links
