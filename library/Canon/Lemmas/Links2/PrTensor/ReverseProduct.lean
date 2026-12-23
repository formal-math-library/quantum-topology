/-
The product of two braided tensor categories with all braidings reversed.
-/
import Canon.PrTensor.Cells

/-!
# Products with reversed braidings

* `Published2.Links.PrTensor.bopProduct`: a product of the braided tensor categories `A` and `B` is,
  with the braidings reversed, a product of `Aᵇᵒᵖ` and `Bᵇᵒᵖ`.
-/

universe u

namespace Published2.Links.PrTensor

open CategoryTheory MonoidalCategory _root_.PrTensor

variable {k : Type u} [Field k] {A B P : BrTensCat k}

/-- A product of `A` and `B` with all braidings reversed. -/
@[reducible]
def bopProduct (T : BrTensCat.Product A B P) : BrTensCat.Product A.bop B.bop P.bop where
  functor := T.functor
  monoidal := T.monoidal
  isProdBraided X X' Y Y' := by
    have h := T.isProdBraided X' X Y' Y
    refine (Iso.eq_inv_comp (β_ (T.functor.obj (X', Y')) (T.functor.obj (X, Y)))).2 ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans ?_)
    rw [← T.functor.map_comp]
    refine (congrArg (_ ≫ T.functor.map ·) (Prod.ext ?_ ?_)).trans
      ((congrArg (_ ≫ ·) (T.functor.map_id _)).trans (Category.comp_id _))
    · exact (BraidedCategory.braiding (C := A.carrier) X' X).hom_inv_id
    · exact (BraidedCategory.braiding (C := B.carrier) Y' Y).hom_inv_id
  isDeligneKellyProduct := T.isDeligneKellyProduct

end Published2.Links.PrTensor
