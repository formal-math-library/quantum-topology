/-
Homotopy limits of towers of simplicial sets.
-/
import Canon.Bridge.Proofs.HigherCat.Tower.Shift
import Canon.HigherCat.LevelwiseHolim

/-!
# Homotopy limits of towers of simplicial sets

The homotopy limit of a tower of `n`-uple simplicial spaces is taken level by level, and each of its
levels is the homotopy limit of a tower of simplicial sets.  A simplicial set is an `n`-uple
simplicial space that is constant in the multi-index; in this way the homotopy limits of the towers
of simplicial sets are special cases of the homotopy limits of `n`-uple simplicial spaces.

## Main results

* `Published2.Links.HigherCat.levelwiseHolim_obj`.
* `Published2.Links.HigherCat.levelwiseHolim_const`.
-/

open CategoryTheory HigherCat HigherCat.Bridge

universe u

namespace Published2.Links.HigherCat

variable {n : ℕ}

/-- **The homotopy limit of a tower of `n`-uple simplicial spaces** has at every multi-index `K` the
homotopy limit of the tower of the simplicial sets at `K`. -/
theorem levelwiseHolim_obj (X : ℕᵒᵖ ⥤ NUpleSimplicialSpace.{u} n)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (levelwiseHolim X).obj K = towerHolim (X ⋙ (evaluation _ _).obj K) :=
  rfl

/-- **The homotopy limit of a tower of simplicial sets**, for every tower: as an `n`-uple simplicial
space that is constant in the multi-index, it is the level by level homotopy limit of the tower of
the constant `n`-uple simplicial spaces. -/
theorem levelwiseHolim_const (X : ℕᵒᵖ ⥤ SSet.{u}) :
    levelwiseHolim (X ⋙ Functor.const _) = NUpleSimplicialSpace.const n (towerHolim X) :=
  rfl

end Published2.Links.HigherCat
