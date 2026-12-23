import Canon.Bridge.Proofs.Hennings.HeightEvents
import Canon.Lemmas.Links3.Proofs.Knot.RegularProjection
import Canon.Published3.Knot.HeightDiagram

/-!
# Diagrams with a height function

The proof that evaluates a diagram in a Hopf algebra asks for a link of period one in general
position whose height has non-degenerate critical points away from the crossings. These are the
official diagrams with a height function, for the same link with the period `2π`.
-/

open Real
open scoped Manifold

namespace Published3.Links.HeightDiagram

/-- **Height functions.** The projection of a link of period one is generic for the height exactly
when the official projection is a diagram with a height function. By
`Knot.Link.toPeriodOne_ofPeriodOne` all links of period one are covered. -/
theorem isHeightGeneric_toPeriodOne_iff {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toPeriodOne.IsHeightGeneric ↔ LinkProjection.IsHeightDiagram L := by
  have hd (i : Fin n) (s : ℝ) : deriv (L.toPeriodOne.ordinate i) s =
      2 * π * deriv (LinkProjection.drawnHeight L i) (2 * π * s) :=
    deriv_comp_mul_left (2 * π) (LinkProjection.drawnHeight L i) s
  have hd₀ (i : Fin n) (s : ℝ) : deriv (L.toPeriodOne.ordinate i) s = 0 ↔
      deriv (LinkProjection.drawnHeight L i) (2 * π * s) = 0 := by
    rw [hd, mul_eq_zero_iff_left two_pi_pos.ne']
  have hdd (i : Fin n) (s : ℝ) : deriv (deriv (L.toPeriodOne.ordinate i)) s = 0 ↔
      deriv (deriv (LinkProjection.drawnHeight L i)) (2 * π * s) = 0 := by
    rw [funext (hd i), deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
      mul_eq_zero_iff_left two_pi_pos.ne', mul_eq_zero_iff_left two_pi_pos.ne']
  have hsurj (u : ℝ) : ∃ s, 2 * π * s = u := ⟨u / (2 * π), mul_div_cancel₀ u two_pi_pos.ne'⟩
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(RegularProjection.isGeneric_toPeriodOne_iff L).1 h₁, fun i u hu => ?_,
      fun i u hu h => ?_⟩ <;> obtain ⟨s, rfl⟩ := hsurj u
    · exact fun h => h₂ i s ((hd₀ i s).2 hu) ((hdd i s).2 h)
    · exact h₃ i s ((hd₀ i s).2 h) ((RegularProjection.isDoublePoint_toPeriodOne_iff L i s).2 hu)
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨(RegularProjection.isGeneric_toPeriodOne_iff L).2 h₁,
      fun i s hs h => h₂ i _ ((hd₀ i s).1 hs) ((hdd i s).1 h), fun i s hs h =>
        h₃ i _ ((RegularProjection.isDoublePoint_toPeriodOne_iff L i s).1 h) ((hd₀ i s).1 hs)⟩

end Published3.Links.HeightDiagram
