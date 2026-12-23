import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Lemmas.Links3.Proofs.Diagram.Cables
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.Bracket

/-!
# Brackets of diagrams with polynomials on the components

`Canon.LinkDiagram.decoratedBracket` takes one polynomial with integer coefficients for each
component of an oriented code; the official multi-bracket `LinkPoly.multiBracket` takes polynomials
over the Laurent polynomials in `A`, one for each component of an official code.  On polynomials
with integer coefficients and planar codes they agree.

## Main results

* `Published3.Links.DecoratedBracket.exists_multiBracket_ofUnoriented`: the brackets agree for the
  official code read from a planar code.
* `Published3.Links.DecoratedBracket.multiBracket_eq_decoratedBracket`: they agree for the code read
  from an oriented official code.
-/

noncomputable section

open LaurentPolynomial

namespace Published3.Links.DecoratedBracket

open Diagram.PD

/-- If all cables have the same brackets, so have the diagrams with the same polynomials with
integer coefficients on the components. -/
theorem multiBracket_map_of_cableBracketsAgree {P : Diagram.PD} {E : Canon.LinkDiagram}
    {e : P.Component ≃ E.Component} (h : LinkPoly.CableBracketsAgree P E e)
    (p : E.Component → Polynomial ℤ) :
    LinkPoly.multiBracket P (fun i => (p (e i)).map (Int.castRingHom ℤ[T;T⁻¹])) =
      E.decoratedBracket p :=
  (h.multiBracketAt_map _ p).trans (LinkPoly.eval₂_T_one_eq_self _)

/-- **The brackets of decorated diagrams agree.**  The components of a planar code correspond to
those of the official code read from it, and for all polynomials with integer coefficients on the
components the official multi-bracket is the decorated bracket. -/
theorem exists_multiBracket_ofUnoriented {D : Canon.LinkDiagram} (h : D.IsPlanar) :
    ∃ κ : (ofUnoriented D.toUnorientedDiagram h).Component ≃ D.Component,
      (∀ x, κ ((ofUnoriented D.toUnorientedDiagram h).componentOf x) = D.componentOf x) ∧
      (∀ k, κ ((ofUnoriented D.toUnorientedDiagram h).loopComponent k) = Sum.inr k) ∧
      ∀ p : D.Component → Polynomial ℤ,
        LinkPoly.multiBracket (ofUnoriented D.toUnorientedDiagram h)
          (fun i => (p (κ i)).map (Int.castRingHom ℤ[T;T⁻¹])) = D.decoratedBracket p := by
  obtain ⟨κ, h₁, h₂, h₃⟩ := LinkDiagram.exists_iso_ofUnoriented_cable h
  refine ⟨κ.symm, fun x => κ.symm_apply_eq.2 (h₁ x).symm, fun k => κ.symm_apply_eq.2 (h₂ k).symm,
    multiBracket_map_of_cableBracketsAgree fun m => ?_⟩
  obtain ⟨hm, hi⟩ := h₃ (m ∘ κ)
  rw [show (m ∘ κ) ∘ κ.symm = m from funext fun i => congrArg m (κ.apply_symm_apply i)] at hi
  exact (LinkPoly.kauffmanBracket_eq_of_iso hi).symm.trans
    (Bracket.kauffmanBracket_ofUnoriented _ hm)

/-- **The brackets of decorated diagrams agree.**  For an oriented official code and polynomials
with integer coefficients on its components, the official multi-bracket is the decorated bracket of
the oriented code read from it. -/
theorem multiBracket_eq_decoratedBracket (P : Diagram.PD) (o : P.Orientation)
    (p : (P.toLinkDiagram o).Component → Polynomial ℤ) :
    LinkPoly.multiBracket P
        (fun i => (p (P.componentEquiv o i)).map (Int.castRingHom ℤ[T;T⁻¹])) =
      (P.toLinkDiagram o).decoratedBracket p :=
  multiBracket_map_of_cableBracketsAgree (LinkPoly.cableBracketsAgree_toLinkDiagram P o) p

end Published3.Links.DecoratedBracket
