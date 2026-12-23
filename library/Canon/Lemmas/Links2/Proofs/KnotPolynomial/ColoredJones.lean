import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Lemmas.LinkPoly.ColoredJones
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.AdequateColoredJones

/-!
# The coloured Jones polynomials of a diagram

The proofs take the coloured Jones polynomials of an oriented code `Canon.LinkDiagram`, for every
integral colour; officially they are `LinkPoly.coloredJones`, for an oriented labelled code and a
colour that is a natural number. For knots the two are equal. For a link of `k` components and the
colour `n` they differ by the sign `(-1) ^ ((n - 1) * (k + 1))`: the official polynomial has the
sign `(-1) ^ (n - 1)` once for each component, that of the proofs has it once. A negative colour
gives `(-1) ^ k` times the polynomial of the opposite colour.

## Main results

* `coloredJones_eq`: planar codes of links and all natural colours.
* `coloredJones_eq_of_isKnotDiagram`: planar codes of knots.
* `coloredJones_neg`: negative colours.
-/

namespace Published2.Links.KnotPolynomial

open _root_.Diagram PD LaurentPolynomial

/-- The official coloured Jones polynomial of an oriented labelled code with `k` components is
`(-1) ^ ((n - 1) * (k + 1))` times the polynomial that the proofs compute from its code. -/
theorem coloredJones_toLinkDiagram (P : PD) (o : P.Orientation) (n : ℕ) :
    LinkPoly.coloredJones P o n =
      C ((((n : ℤ) - 1) * (Fintype.card P.Component + 1)).negOnePow : ℤ) *
        (P.toLinkDiagram o).coloredJones n := by
  have h := LinkPoly.cableBracketsAgree_toLinkDiagram P o
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb := h.multiBracketAt_chebyshev (isUnit_T (R := ℤ) 1).unit fun _ => -1
    rw [LinkPoly.eval₂_T_one_eq_self] at hb
    have hl : LinkPoly.coloredJones P o 0 = (P.toLinkDiagram o).coloredBracket fun _ => -1 := by
      rw [← hb, LinkPoly.coloredJones, LinkPoly.coloredJonesAt_eq_multiBracketAt]
      simp
    rw [hl, Canon.LinkDiagram.coloredJones]
    rcases isEmpty_or_nonempty P.Component with he | ⟨⟨i⟩⟩
    · have hc : IsEmpty (Fin (P.toLinkDiagram o).numCrossings) :=
        ⟨fun c => he.elim (P.componentOf (c, 0))⟩
      have hw : (P.toLinkDiagram o).writhe = 0 := Finset.sum_of_isEmpty _
      simp [hw]
    · have h0 : (P.toLinkDiagram o).coloredBracket (fun _ => -1) = 0 := by
        have he : Fintype.piFinset
            (fun _ : (P.toLinkDiagram o).Component => (∅ : Finset ℕ)) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun m hm => by
            simpa using Fintype.mem_piFinset.1 hm (P.componentEquiv o i)
        simp [Canon.LinkDiagram.coloredBracket, Canon.LinkDiagram.decoratedBracket, he]
      simp [h0]
  · exact h.coloredJones_eq (P.writhe_toLinkDiagram o).symm hn

variable (D : Canon.LinkDiagram)

/-- The labelled code read from a planar code has as many components. -/
theorem card_component_ofUnoriented (h : D.IsPlanar) :
    Fintype.card (ofUnoriented D.toUnorientedDiagram h).Component = D.numComponents := by
  rw [Fintype.card_congr (componentEquiv _ (ofLinkOrientation D h)),
    Published3.Links.toLinkDiagram_ofUnoriented]
  exact Canon.UnorientedDiagram.card_component_eq_numComponents _

/-- **Coloured Jones polynomials of links.** For a planar code with `k` components and a natural
colour `n` the official coloured Jones polynomial of the labelled code read from it is
`(-1) ^ ((n - 1) * (k + 1))` times the polynomial of the proofs. -/
theorem coloredJones_eq (h : D.IsPlanar) (n : ℕ) :
    LinkPoly.coloredJones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) n =
      C ((((n : ℤ) - 1) * (D.numComponents + 1)).negOnePow : ℤ) * D.coloredJones n := by
  rw [coloredJones_toLinkDiagram, card_component_ofUnoriented,
    Published3.Links.toLinkDiagram_ofUnoriented]

/-- **Coloured Jones polynomials of knots.** For a planar code of a knot and every natural colour
the polynomial of the proofs is the official one of the labelled code read from it. -/
theorem coloredJones_eq_of_isKnotDiagram (h : D.IsPlanar) (hD : D.IsKnotDiagram) (n : ℕ) :
    D.coloredJones n =
      LinkPoly.coloredJones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) n := by
  rw [coloredJones_eq, show D.numComponents = 1 from hD,
    Int.negOnePow_even _ ⟨(n : ℤ) - 1, by push_cast; ring⟩]
  simp

/-- The opposite colour gives `(-1) ^ k` times the coloured Jones polynomial of the proofs, `k` the
number of components. -/
theorem coloredJones_neg (z : ℤ) :
    D.coloredJones (-z) = C ((-1) ^ D.numComponents) * D.coloredJones z := by
  have hk : Fintype.card D.Component = D.numComponents :=
    Canon.UnorientedDiagram.card_component_eq_numComponents _
  have hb : (D.coloredBracket fun _ => -(z - 1) - 2) =
      C ((-1) ^ D.numComponents) * D.coloredBracket fun _ => z - 1 := by
    simp only [Canon.LinkDiagram.coloredBracket, Canon.LinkDiagram.decoratedBracket,
      Polynomial.Chebyshev.S_neg_sub_two, Polynomial.support_neg, Polynomial.coeff_neg,
      Finset.prod_neg, Finset.card_univ, hk, map_mul, Finset.mul_sum, mul_assoc]
  have e : ((-z - 1) * (1 + D.writhe)).negOnePow = ((z - 1) * (1 + D.writhe)).negOnePow := by
    rw [show (-z - 1) * (1 + D.writhe) = (z - 1) * (1 + D.writhe) + 2 * (-z * (1 + D.writhe)) by
      ring, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  rw [Canon.LinkDiagram.coloredJones, Canon.LinkDiagram.coloredJones, e, neg_sq,
    show (fun _ : D.Component => -z - 1) = fun _ : D.Component => -(z - 1) - 2 from
      funext fun _ => by ring, hb, mul_left_comm]

end Published2.Links.KnotPolynomial
