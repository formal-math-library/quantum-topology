/-
Strict functors of linear Gray categories in words of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Words

/-!
# Strict functors and the universal monoid of 2-morphisms

Strict functors of linear Gray categories preserve tensor products with objects and interchanges, as
elements of the universal monoids of 2-morphisms.
-/

universe w u

open CategoryTheory HigherFusion

namespace FurtherProofs.Cells

variable {k : Type w} [Field k] {ι ι' : Type} {D : LinearGrayCat.{w, u} k ι}
  {E : LinearGrayCat.{w, u} k ι'} {f : ι → ι'} (Φ : LinearGrayCat.Functor D E f) {i j l : ι}

/-- A strict functor preserves tensor products with an object on the left. -/
theorem mapFun_tensorLeft (a : D.hom i j) (x : Cells (D.hom j l)) :
    mapFun (Φ.fn i l) (tensorLeft D a x) = tensorLeft E (Φ.obj i j a) (mapFun (Φ.fn j l) x) := by
  have h : (mapFun (Φ.fn i l)).comp (tensorLeft D a) =
      (tensorLeft E (Φ.obj i j a)).comp (mapFun (Φ.fn j l)) :=
    hom_ext fun η => cell_of_cell (GrayCategories.cell_fn_left Φ a η)
  exact DFunLike.congr_fun h x

/-- A strict functor preserves tensor products with an object on the right. -/
theorem mapFun_tensorRight (b : D.hom j l) (x : Cells (D.hom i j)) :
    mapFun (Φ.fn i l) (tensorRight D b x) = tensorRight E (Φ.obj j l b) (mapFun (Φ.fn i j) x) := by
  have h : (mapFun (Φ.fn i l)).comp (tensorRight D b) =
      (tensorRight E (Φ.obj j l b)).comp (mapFun (Φ.fn i j)) :=
    hom_ext fun η => cell_of_cell (GrayCategories.cell_fn_right Φ b η)
  exact DFunLike.congr_fun h x

variable {a a' : D.hom i j} {b b' : D.hom j l} (p : a ⟶ a') (q : b ⟶ b')

/-- A strict functor preserves interchanges. -/
theorem mapFun_cross : mapFun (Φ.fn i l) (cross D p q) =
    cross E (((Φ.fn i j).map a a').obj p) (((Φ.fn j l).map b b').obj q) :=
  cell_of_cell (GrayCategories.cell_fn_interchange Φ p q)

/-- A strict functor preserves inverse interchanges. -/
theorem mapFun_crossInv : mapFun (Φ.fn i l) (crossInv D p q) =
    crossInv E (((Φ.fn i j).map a a').obj p) (((Φ.fn j l).map b b').obj q) := by
  refine left_inv_eq_right_inv ?_ (cross_mul_crossInv E _ _)
  rw [← mapFun_cross, ← map_mul, crossInv_mul_cross, map_one]

end FurtherProofs.Cells
