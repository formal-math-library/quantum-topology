/-
Composition of theories with maps of targets: identities, and restriction along maps of sources.
-/
import Canon.HigherCat.InvertibleTheories
import Canon.Bordism.Higher.BoundaryTheory
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Composition of theories with maps of targets

Composition with the identity of a target is the identity, and composition with a map of targets
commutes with restriction along a map of sources.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Composition with the identity of the target is the identity. -/
theorem symmMonoidalFun.postcomp_id (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.postcomp A (𝟙 B) = 𝟙 (symmMonoidalFun A B).core := by
  show coherentNat.postcomp _ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact coherentNat.postcomp_id _ _

/-- Composition with a map of targets commutes with restriction along a map of sources. -/
theorem symmMonoidalFun.postcomp_precomp {A A' B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : A ⟶ A') (f : B ⟶ B') :
    symmMonoidalFun.postcomp A' f ≫ (symmMonoidalFun.precomp ι B').app (op (zeroIndex n)) =
      (symmMonoidalFun.precomp ι B).app (op (zeroIndex n)) ≫ symmMonoidalFun.postcomp A f :=
  coherentNat.precomp_postcomp _ _

end HigherCat
