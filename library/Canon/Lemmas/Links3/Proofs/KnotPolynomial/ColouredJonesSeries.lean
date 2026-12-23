import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Other.Proofs.KnotPolynomial.ColoredJonesExpansion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.GrowthBridge
import Canon.Published3.LinkPoly.ColoredJonesSeries

/-!
# The coloured Jones polynomials of a diagram as series and as polynomials in `q`

For a planar code `D : Canon.LinkDiagram` the official coloured Jones polynomials are those of the
code `Diagram.PD.ofUnoriented` with labelled darts read from it.  For a knot diagram they agree with
the polynomials `D.coloredJones`; for a diagram with `k` components they differ by the sign
`(-1)^((N - 1)(k + 1))`.  Hence the expansions in `h` agree for knots, and a family of Laurent
polynomials in `q` is the reduced coloured Jones polynomials of a knot diagram exactly when its
members, at `q = A⁴`, are the official reduced polynomials.

## Main results

* `Published3.Links.ColouredJonesSeries.coloredJonesSeries_eq`, `coloredJonesSeries_eq_of_knot`: the
  series in `h`.
* `Published3.Links.ColouredJonesSeries.isReducedColoredJonesFamily_iff`: the reduced polynomials of
  a knot.
-/

open Diagram.PD LaurentPolynomial

namespace Published3.Links.ColouredJonesSeries

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- A planar code has as many components as the code with labelled darts read from it. -/
theorem card_component :
    Fintype.card (ofUnoriented D.toUnorientedDiagram h).Component = D.numComponents := by
  obtain ⟨e, -, -⟩ := existsUnique_component_equiv_ofUnoriented D.toUnorientedDiagram h
  exact (Fintype.card_congr e).trans D.card_component

/-- The official coloured Jones polynomial of a planar code with `k` components in the colour
`N ≥ 1` is `(-1)^((N - 1)(k + 1))` times that of the code. -/
theorem coloredJones_eq {N : ℕ} (hN : 1 ≤ N) :
    LinkPoly.coloredJones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) N =
      C ((((N : ℤ) - 1) * (D.numComponents + 1)).negOnePow : ℤ) * D.coloredJones N := by
  have key := (LinkPoly.cableBracketsAgree_toLinkDiagram (ofUnoriented D.toUnorientedDiagram h)
    (ofLinkOrientation D h)).coloredJones_eq (writhe_toLinkDiagram _ _).symm hN
  rwa [toLinkDiagram_ofUnoriented, card_component] at key

/-- The official coloured Jones polynomials of a planar code with one component are those of the
code, in every colour. -/
theorem coloredJones_eq_of_knot (hD : D.numComponents = 1) (N : ℕ) :
    LinkPoly.coloredJones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) N =
      D.coloredJones N := by
  have key := LinkPoly.coloredJones_toLinkDiagram (ofUnoriented D.toUnorientedDiagram h)
    (ofLinkOrientation D h) ((card_component D h).trans hD) N
  rw [toLinkDiagram_ofUnoriented] at key
  exact key.symm

/-- The two substitutions of `exp (c h)` for the variable of a Laurent polynomial agree. -/
theorem expSubst_eq (c : ℚ) : Canon.KnotPolynomial.expSubst c = expExpansion c := by
  have hu : Canon.KnotPolynomial.expUnit c = PowerSeries.expUnitB c := Units.ext rfl
  rw [Canon.KnotPolynomial.expSubst, expExpansion, hu]

/-- **The coloured Jones series agree up to a sign.** The official series in `h` of a planar code
with `k` components in the colour `N ≥ 1` is `(-1)^((N - 1)(k + 1))` times that of the code. -/
theorem coloredJonesSeries_eq {N : ℕ} (hN : 1 ≤ N) :
    Published3.coloredJonesSeries (ofUnoriented D.toUnorientedDiagram h)
        (ofLinkOrientation D h) N =
      ((((N : ℤ) - 1) * (D.numComponents + 1)).negOnePow : ℤ) • D.coloredJonesSeries N := by
  rw [Published3.coloredJonesSeries, coloredJones_eq D h hN, map_mul,
    Canon.LinkDiagram.coloredJonesSeries, expSubst_eq, zsmul_eq_mul]
  congr 1
  exact eval₂_C _ _ _

/-- **The coloured Jones series of a knot agree.** The official series in `h` of a planar code with
one component is that of the code, in every colour. -/
theorem coloredJonesSeries_eq_of_knot (hD : D.numComponents = 1) (N : ℕ) :
    Published3.coloredJonesSeries (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) N = D.coloredJonesSeries N := by
  rw [Published3.coloredJonesSeries, coloredJones_eq_of_knot D h hD,
    Canon.LinkDiagram.coloredJonesSeries, expSubst_eq]

/-- **The reduced coloured Jones polynomials of a knot agree.** Laurent polynomials `j N` in `q` are
the reduced coloured Jones polynomials of a planar code with one component exactly when for every
colour `N ≥ 1` the official reduced coloured Jones polynomial, a rational function of `A`, is `j N`
at `q = A⁴`. -/
theorem isReducedColoredJonesFamily_iff (hD : D.numComponents = 1)
    (j : ℕ → LaurentPolynomial ℤ) :
    D.IsReducedColoredJonesFamily j ↔ ∀ N : ℕ, 1 ≤ N →
      LinkPoly.coloredJonesRatio (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) N =
        LinkPoly.toRatFunc (Canon.LinkDiagram.qToBracketVariable (j N)) := by
  refine forall₂_congr fun N hN => ?_
  have hi := Canon.QHolonomicity.intLaurentToRatFunc_injective
  rw [LinkPoly.intLaurentToRatFunc_eq_toRatFunc] at hi
  have h0 : LinkPoly.toRatFunc (Canon.bracketQInt N) ≠ 0 :=
    (map_ne_zero_iff _ hi).2 (Canon.bracketQInt_ne_zero hN)
  rw [LinkPoly.coloredJonesRatio, coloredJones_eq_of_knot D h hD,
    ← LinkPoly.bracketQInt_eq_coloredJones_roundCircle, div_eq_iff h0, ← map_mul, hi.eq_iff,
    mul_comm]

end Published3.Links.ColouredJonesSeries
