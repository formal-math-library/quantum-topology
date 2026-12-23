/-
The Satake category of a torus and the representations of the dual torus.
-/
import Canon.Lemmas.LanglandsSatake.GradedRepresentations
import Canon.Lemmas.LanglandsStatement.Torus.GradedVecEquivalence

/-!
# The Satake category of a torus and the representations of the dual torus

For a torus with character lattice `M` the dual torus has coordinate ring `k[Λ]`, `Λ = M →+ ℤ`.
The stalks at the points `t^λ`, with their coaction by `λ`, form an equivalence
of the Satake category of the torus with the finite-dimensional comodules of `k[Λ]` that takes
the delta module at `t^λ` to the character `λ` and de Rham cohomology to the forgetful functor.

## Main definitions

* `LanglandsSatake.toDualTorusRep`: the functor, with its monoidal structure.
* `LanglandsSatake.toDualTorusRepEquivalence`: the equivalence.
* `LanglandsSatake.toDualTorusRepDeltaIso`: its value on a delta module.
* `LanglandsSatake.deRhamForgetIso`: de Rham cohomology forgets the coaction.
-/

noncomputable section

set_option maxSynthPendingDepth 4

universe u

open CategoryTheory MonoidalCategory
open LanglandsStatement (TorusSatakeCat cocharacterPoint)

namespace LanglandsSatake

open scoped Classical

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M]

/-- The stalks at the points `t^λ` as a representation of the dual torus. -/
def toDualTorusRep : TorusSatakeCat k M ⥤ FDComod k (AddMonoidAlgebra k (M →+ ℤ)) :=
  TorusSatakeCat.toGradedVec ⋙ FDComod.ofFamily k (M →+ ℤ)

/-- The functor to the representations of the dual torus is monoidal. -/
instance : (toDualTorusRep k M).Monoidal :=
  inferInstanceAs (TorusSatakeCat.toGradedVec ⋙ FDComod.ofFamily k (M →+ ℤ)).Monoidal

/-- The functor to the representations of the dual torus is an equivalence. -/
instance : (toDualTorusRep k M).IsEquivalence :=
  haveI := FDComod.ofFamily.isEquivalence k (M →+ ℤ)
  inferInstanceAs (TorusSatakeCat.toGradedVec ⋙ FDComod.ofFamily k (M →+ ℤ)).IsEquivalence

/-- The Satake category of a torus is equivalent to the representations of the dual torus. -/
def toDualTorusRepEquivalence :
    TorusSatakeCat k M ≌ FDComod k (AddMonoidAlgebra k (M →+ ℤ)) :=
  (toDualTorusRep k M).asEquivalence

variable {k M}

/-- The delta module at `t^λ` goes to the character `λ`. -/
def toDualTorusRepDeltaIso (lam : M →+ ℤ) :
    (toDualTorusRep k M).obj (TorusSatakeCat.delta (cocharacterPoint k lam)) ≅
      FDComod.character k lam :=
  (FDComod.ofFamily k (M →+ ℤ)).mapIso (TorusSatakeCat.toGradedVecDeltaIso lam) ≪≫
    gradedRepCharacterIso lam

variable (k M)

/-- De Rham cohomology goes to the forgetful functor. -/
def deRhamForgetIso :
    TorusSatakeCat.deRhamCohomology (k := k) (M := M) ≅
      toDualTorusRep k M ⋙ FDComod.forgetModule :=
  TorusSatakeCat.deRhamIso ≪≫
    Functor.isoWhiskerLeft TorusSatakeCat.toGradedVec gradedRepForgetIso ≪≫
      (Functor.associator _ _ _).symm

end LanglandsSatake

end
