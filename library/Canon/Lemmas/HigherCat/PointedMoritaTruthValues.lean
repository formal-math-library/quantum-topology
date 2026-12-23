import Canon.HigherCat.PointedMorita
import Canon.Lemmas.HigherCat.AlgGammaTruthValues
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.MoritaRows
import Canon.Lemmas.InfinityCat.PointedObjects

/-!
# A pointed Morita category of the truth values

The truth values with disjunction are their own pointed objects, and the `Γ`-object of families
of chains of composite monotone predicates is their `Γ`-object of composite algebras.  For one
tensor product its underlying 2-fold Segal spaces are complete, so they form a pointed Morita
category of the symmetric monoidal category of truth values.

## Main results

* `HigherCat.isPointedMoritaGamma_chainGamma_one`
* `HigherCat.exists_isPointedMoritaRows_truthValues_one`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

/-- The 2-fold Segal spaces underlying the families of chains of composite monotone predicates
form a pointed Morita `Γ`-object, with one tensor product, of the rows constant at the truth
values with disjunction. -/
theorem isPointedMoritaRows_chainGamma_one :
    IsPointedMoritaRows (constRows 0 PropFam.proj.{u}) (constRows 0 PropFam.proj.{u}) (𝟙 _) 1
      (PropFam.chainGamma.{u} 1 ⋙ underlyingSegal 2) :=
  ⟨fun _ => PropFam.isPointedObjects_id,
    fun _ _ hr => PropFam.hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hr,
    PropFam.chainGamma 1, 𝟙 _,
    (isAlgRows_constRows_zero_iff _ _ _).2 (PropFam.isAlgGamma_chainGamma 1),
    fun k => isCompletion_id_hom
      (PropFam.isCompleteNFoldSegal_underlyingSegal_chainGamma_one k)⟩

/-- The same 2-fold Segal spaces form a pointed Morita category, with one tensor product, of
the symmetric monoidal category that the rows constant at the truth values present. -/
theorem isPointedMoritaGamma_chainGamma_one :
    IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace) 1
      (PropFam.chainGamma.{u} 1 ⋙ underlyingSegal 2) :=
  ⟨_, _, _, _, _, isRowPresentation_of_isAlgRows
    (fun _ => PropFam.isSymmetricMonoidal_proj)
    ((isAlgRows_constRows_zero_iff _ _ _).2
      (isAlgGamma_discreteSpace_deltaPower PropFam.proj.{u}
        PropFam.exists_partialOrder_iso_deltaPower_proj)), isPointedMoritaRows_chainGamma_one⟩

/-- The truth values with disjunction have a pointed Morita `Γ`-object with one tensor product,
both for their constant rows and for the symmetric monoidal category these rows present. -/
theorem exists_isPointedMoritaRows_truthValues_one :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      IsPointedMoritaRows (constRows 0 PropFam.proj.{u}) (constRows 0 PropFam.proj.{u}) (𝟙 _)
          1 B ∧
        IsPointedMoritaGamma (m := 0) (deltaPowerFunctor PropFam.proj.{u} 0 ⋙ discreteSpace)
          1 B :=
  ⟨_, isPointedMoritaRows_chainGamma_one, isPointedMoritaGamma_chainGamma_one⟩

end HigherCat
