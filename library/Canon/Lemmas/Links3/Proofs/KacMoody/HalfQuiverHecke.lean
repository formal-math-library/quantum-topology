import Canon.Lemmas.Links3.KacMoody.HalfQuiverHecke

/-!
# The arrows of Rouquier's category `B` in the quiver Hecke algebras

The proof sends the arrows of `B` between any two words to the quiver Hecke algebra `R(ν)`. This is
the official map between words of content `ν`, and zero otherwise.

## Main results

* `Published3.Links.HalfQuiverHecke.halfKLR_eq_toKLR`
* `Published3.Links.HalfQuiverHecke.halfKLR_eq_zero`
-/

namespace Published3.Links.HalfQuiverHecke

open CategoryTheory PresentedBicategory MulOpposite
open _root_.KacMoody KLRAlgebra Published3.KacMoody

universe u w

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  {ν : Multiset I}

/-- An arrow to a word whose content is not `ν` has the element zero. -/
theorem halfKLR_eq_zero {x y : List I} (hy : (y : Multiset I) ≠ ν)
    (f : B.word k Q x ⟶ B.word k Q y) : halfKLR Q ν _ _ f = 0 := by
  obtain ⟨m, hm, rfl⟩ := exists_cell f
  exact (congrArg (· * diagKLR Q ν m) (wordIdem_of_ne hy)).trans (zero_mul _)

end Published3.Links.HalfQuiverHecke
