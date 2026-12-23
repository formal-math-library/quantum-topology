import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# The levels of deloopings are Kan complexes

The duals of the objects of a symmetric monoidal n-fold Segal space are read off from spaces of
arrows in its bar construction.  The levels of the simplicial spaces that occur there are Kan
complexes, so that these spaces of arrows are the usual homotopy fibres.

## Main results

* `HigherCat.IsSymmetricMonoidalComplete.kanComplex_cells_deloopingSpace`,
  `HigherCat.IsSymmetricMonoidal.kanComplex_cells_deloopingSpace`: duals of objects.
* `HigherCat.IsSymmetricMonoidalComplete.kanComplex_iteratedDelooping`: all deloopings.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- If all levels of the values of `A` are Kan complexes, so are those of its delooping. -/
theorem kanComplex_delooping (h : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) (m : SegalGamma)
    (k : (Fin n.succ → SimplexCategory)ᵒᵖ) : SSet.KanComplex (((delooping A).obj m).obj k) :=
  h _ _

/-- All levels of the iterated deloopings of a symmetric monoidal complete n-fold Segal space are
Kan complexes. -/
theorem IsSymmetricMonoidalComplete.kanComplex_iteratedDelooping
    (h : IsSymmetricMonoidalComplete A) (j : ℕ) (m : SegalGamma)
    (k : (Fin (n + j) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((iteratedDelooping j A).obj m).obj k) := by
  induction j generalizing m with
  | zero => exact (h.2 m).2.1 k.unop
  | succ j ih => exact kanComplex_delooping ih m k

/-- The levels of the simplicial spaces in which the duals of the objects of a symmetric monoidal
complete n-fold Segal space are read off from spaces of arrows are Kan complexes. -/
theorem IsSymmetricMonoidalComplete.kanComplex_cells_deloopingSpace
    (h : IsSymmetricMonoidalComplete A) (j l m : ℕ) :
    SSet.KanComplex ((((deloopingSpace A).cells j) _⦋l⦌) _⦋m⦌) :=
  (h.2 _).2.1 _

/-- The same holds without completeness, if there is at least one direction. -/
theorem IsSymmetricMonoidal.kanComplex_cells_deloopingSpace
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (h : IsSymmetricMonoidal A) (j l m : ℕ) :
    SSet.KanComplex ((((deloopingSpace A).cells j) _⦋l⦌) _⦋m⦌) :=
  (h.1 _).1.kanComplex_obj 0 _

end HigherCat
