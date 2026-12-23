/-
The morphism groups of the split Grothendieck category of the 2-category of Khovanov and Lauda
are free over the Laurent polynomials.
-/
import Canon.Lemmas.KacMoody.Spanning.Adjunction
import Canon.Lemmas.KacMoody.Spanning.BubbleSlide
import Canon.Lemmas.KacMoody.Spanning.ClosedAll
import Canon.Lemmas.KacMoody.Spanning.ClosedLcounit
import Canon.Lemmas.KacMoody.Spanning.Datum
import Canon.Lemmas.KacMoody.Spanning.EndoFDBase
import Canon.Lemmas.KacMoody.Spanning.EndoFDRec
import Canon.Lemmas.KacMoody.Spanning.StarOfClosed

/-!
# Freeness of the split Grothendieck category of `U` over `ℤ[T, T⁻¹]`

Let `Q` be a matrix of polynomials for a Cartan datum `C` that is homogeneous, symmetric,
`Q_ij(u, v) = Q_ji(v, u)`, and such that the coefficient of `u ^ (-a_ij)` in `Q_ij` is a unit.
This file assembles the spanning set of the 2-morphisms of the 2-category `U` of Khovanov and
Lauda.

* `KacMoody.U.star`: every 2-morphism of `U` from a word `F_b E_x` to the empty word is a
  combination of dots and crossings on `E_x`, nested caps, and bubbles at the empty word
  (`KacMoody.Spanning.Star`).
* `KacMoody.U.free_laurent_hom_of_symm`: the morphisms between two objects of the split
  Grothendieck category of the shifted 1-morphisms of `U` form a free module over
  `ℤ[T, T⁻¹]`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- The spanning set of the 2-morphisms of `U` from a word `F_b E_x` to the empty word: each of
them is a combination of 2-morphisms made of dots and crossings on `E_x`, the nested caps `ε'`
and bubbles at the empty word. -/
theorem U.star [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (a : X) :
    Spanning.Star k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a := by
  have hall := Spanning.closed_all (h := h) (c := c)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) hQ0 hQsymm a
    (Spanning.bubbleSlide C hα hQ0 hQsymm hQ ht a)
  exact Spanning.star_of_closed a hall (Spanning.NF.lcounit (h := h) (c := c) a hall)

/-- The morphisms between any two objects of the split Grothendieck category of the shifted
1-morphisms of the 2-category `U` of Khovanov and Lauda over a field form a free module over
`ℤ[T, T⁻¹]`, for a homogeneous symmetric matrix `Q` in which the coefficient of `u ^ (-a_ij)`
of `Q_ij` is a unit. -/
theorem U.free_laurent_hom_of_symm [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (a b : SplitGrothendieck (Shifted (U k α h Q c))) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Module.Free (LaurentPolynomial ℤ) (a ⟶ b) := by
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0 hQ
    (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  exact U.free_laurent_hom C hα hQ0 hQ hfd.1 hfd.2 a b

end KacMoody
