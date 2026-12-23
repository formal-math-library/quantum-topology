import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The levels of a space of arrows are Kan complexes

The levels of the space of arrows between two objects of an (n+1)-uple simplicial space with Kan
levels are Kan complexes: they are homotopy fibre products of Kan complexes.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ}

/-- The levels of the space of arrows between two objects of a diagram with Kan levels are Kan
complexes. -/
theorem kanComplex_homSpace_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((X.homSpace x y).obj K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

end HigherCat
