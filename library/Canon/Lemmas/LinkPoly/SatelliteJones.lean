/-
The Jones polynomial of a link from the Kauffman bracket of bands along it.
-/
import Canon.Knot.JonesPolynomial
import Canon.Lemmas.Diagram.CircleCount
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.LinkPoly.JonesTransfer
import Canon.Lemmas.LinkPoly.KauffmanLink
import Canon.Lemmas.Skein.Bracket.Value

/-!
# Jones polynomials from brackets of framed links

For a link `C` of `ℝ³` with bands along its components, the Kauffman bracket of the framed link
swept out by the bands, its framing and the total linking number of `C` determine the Jones
polynomial of `C`.

* `Knot.Link.jonesPolynomial_eq_of_bracket_eq`: two links with the same three invariants have the
  same Jones polynomial.
-/

open scoped Manifold
open Diagram LinkPoly LinkPoly.KauffmanDescent Skein Skein.KauffmanSphere LaurentPolynomial

namespace Knot.Link

/-- The chosen code of a link is a code of the framed link of any bands along its components. -/
theorem exists_isCode_isDiagramOf {n : ℕ} (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {b : Fin n → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hC : ∀ i s, b i (s, 0) = C i (2 * Real.pi * s))
    {L : Skein.FramedLink 𝓘(ℝ, E3) E3} (hL : (L : Set E3) = bandSet b) :
    ∃ (P : PD) (o : P.Orientation), IsCode L P ∧ P.IsDiagramOf o C ∧
      C.jonesPolynomial = LinkPoly.jones P o := by
  set P := (PD.exists_isDiagramOf_link C).choose
  set o := (PD.exists_isDiagramOf_link C).choose_spec.choose
  have hP : P.IsDiagramOf o C := (PD.exists_isDiagramOf_link C).choose_spec.choose_spec
  refine ⟨P, o, ⟨n, b, hb, o, hL, ?_⟩, hP, rfl⟩
  have e : coreLink b hb = C := Link.ext fun i θ => by
    show b i (θ / (2 * Real.pi), 0) = C i θ
    rw [hC, mul_div_cancel₀ _ (by positivity)]
  rw [e]
  exact hP

/-- Two non-empty links of `ℝ³` with bands along their components whose framed links have equal
framings and equal Kauffman brackets, and with equal total linking numbers, have the same Jones
polynomial. -/
theorem jonesPolynomial_eq_of_bracket_eq {m : ℕ}
    {C C' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)}
    {b b' : Fin (m + 1) → ℝ × ℝ → E3} (hb : IsBandFamily 𝓘(ℝ, E3) b)
    (hb' : IsBandFamily 𝓘(ℝ, E3) b') (hC : ∀ i s, b i (s, 0) = C i (2 * Real.pi * s))
    (hC' : ∀ i s, b' i (s, 0) = C' i (2 * Real.pi * s))
    {L L' : Skein.FramedLink 𝓘(ℝ, E3) E3} (hL : (L : Set E3) = bandSet b)
    (hL' : (L' : Set E3) = bandSet b') (hf : L.framing = L'.framing)
    (hlk : C.totalLinkingNumber = C'.totalLinkingNumber)
    (hbr : (L.bracket (isUnit_T 1).unit : ℤ[T;T⁻¹]) = L'.bracket (isUnit_T 1).unit) :
    C.jonesPolynomial = C'.jonesPolynomial := by
  obtain ⟨P, o, hc, hd, hj⟩ := C.exists_isCode_isDiagramOf hb hC hL
  obtain ⟨P', o', hc', hd', hj'⟩ := C'.exists_isCode_isDiagramOf hb' hC' hL'
  have pos : ∀ {Q : PD}, Q.numComponentsB = m + 1 → 0 < Q.numCrossings ∨ 0 < Q.loops :=
      fun {Q} h => by
    by_contra hcon
    rw [not_or, not_lt, not_lt, Nat.le_zero, Nat.le_zero] at hcon
    have : IsEmpty Q.Crossing := by
      rw [show Q.Crossing = Fin Q.numCrossings from rfl, hcon.1]; infer_instance
    have : IsEmpty Q.Dart := inferInstanceAs (IsEmpty (Q.Crossing × ZMod 4))
    rw [Q.numComponents_eq, hcon.2, StateCircles.numCircles, Nat.card_of_isEmpty] at h
    omega
  rw [hj, hj']
  refine jonesSum_eq_of_kauffmanBracket o' o (pos hd'.numComponents_eq) (pos hd.numComponents_eq) ?_
  set A : ℤ[T;T⁻¹]ˣ := (isUnit_T 1).unit
  rw [FramedLink.bracket_eq_of_isCode A hc, FramedLink.bracket_eq_of_isCode A hc', hf] at hbr
  show bracketAt A P = _ * bracketAt A P'
  rw [show P.writhe o - P'.writhe o' =
      -(L'.framing - selfWrithe P) + (L'.framing - selfWrithe P') by
    rw [hd.writhe_eq_selfWrithe_add, hd'.writhe_eq_selfWrithe_add, hlk]; ring,
    zpow_add, Units.val_mul, mul_assoc, ← hbr, ← mul_assoc, ← Units.val_mul, zpow_neg,
    inv_mul_cancel, Units.val_one, one_mul]

end Knot.Link
