/-
Composition of path components of arrows of a complete fold Segal space.
-/
import Canon.CobordismLurie.FirstHoCat
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent

/-!
# Composition of classes of arrows

The proofs compose two path components of arrows of a complete fold Segal space by choosing the one
path component of composites.  This is the composition of the official homotopy category
`CobordismLurie.FirstHoCat` of the first direction, whose morphisms are the path components.

## Main results

* `Published2.Links.ComponentComposition.componentComp_eq`
-/

open CategoryTheory HigherCat NUpleSimplicialSpace CobordismLurie

universe u

namespace Published2.Links.ComponentComposition

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- **Composition of classes of arrows.**  In a complete fold Segal space the composite of two path
components of arrows, in the sense of the proofs, is their composite in the official homotopy
category of the first direction. -/
theorem componentComp_eq (hX : IsCompleteNFoldSegal X)
    {p q r : FirstHoCat X (isCompleteSegalSpace_zeroSlice hX).1} (u : p ⟶ q) (v : q ⟶ r) :
    componentComp hX u v = u ≫ v :=
  (isComposite_iff_eq_componentComp hX).1 (FirstHoCat.isComposite_comp u v) |>.symm

end Published2.Links.ComponentComposition
