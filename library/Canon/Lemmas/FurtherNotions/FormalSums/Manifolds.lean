import Canon.Lemmas.FurtherNotions.FormalSums.Monoidal
import Canon.Lemmas.FurtherNotions.SingularChains
import Canon.Lemmas.FurtherNotions.UnderlyingSpaces.Functor

/-!
# Chains on manifolds

The formal sums of the singular simplices of a manifold are a Kan complex whose homotopy groups are
the homology groups of the manifold.  They are a symmetric monoidal functor from manifolds to
infinity-categories under product.

## Main definitions and results

* `FurtherNotions.FormalSums.chains B P`: the functor.
* `FurtherNotions.FormalSums.isSymMonFunctor_chains`
* `FurtherNotions.FormalSums.isColimitCocone_chainsCat`: colimits of chains among spaces are colimits
  among infinity-categories.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory Topology

noncomputable section

namespace FurtherNotions.FormalSums

open CoherentNerve InfinityCat BManifold UnderlyingSpaces
open Limits (Cocone)

/-- The families of infinity-categories with one member. -/
def singleCat : SimplicialNerve CatObj.{0} ≅ (underlying CatInftyTimes.proj.{0} : SSet.{1}) :=
  CartesianTuples.tupled.underlyingIso CatFamily.isConstantOnEdges_indexFunctor

/-- The infinity-category of chains on a space. -/
def chainsCat : nerve TopCat.{0} ⟶ (underlying CatInftyTimes.proj.{0} : SSet.{1}) :=
  (nerveMap chainsKan ≫ ofNerve Kan.{0}) ≫ mapOfEnriched SpacesInCat.kanToCat ≫ singleCat.hom

/-- The functor that sends a manifold to the formal sums of its singular simplices. -/
def chains (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤) :
    mfldTensor B P ⟶ CatInftyTimes.{0} :=
  alongMembers.toBase _ _ _ ≫ ofTensorNerve ≫ ofSpaces

/-- On families with one member the functor is the formal sums of simplices. -/
theorem underlying_single_comp_ofFamilies :
    underlying (ObjectFam.single.comp SSet ofFamilies) =
      (ObjectProperty.ι _ ⋙ freeKan) ⋙ underlying ((SpacesInCat.kanToCat.comp SSet
        ObjectTuple.ofObject).comp SSet (CartesianTuples.fam 1)) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun K L f => heq_of_eq ?_
  refine (underlying_map (ObjectFam.single.comp SSet ofFamilies) f).trans (Eq.trans (congrArg _ ?_)
    (underlying_map ((SpacesInCat.kanToCat.comp SSet ObjectTuple.ofObject).comp SSet
      (CartesianTuples.fam 1)) (freeKan.map f.hom)).symm)
  refine CatFamily.mapObj_ext (s := sumsMap (d := op ⦋0⦌)
    ((ObjectFam.single.map K L).app _ (homEquiv' K L f))) rfl fun j c φ x => ?_
  exact addImages_eq (d := op ⦋0⦌) ((ObjectFam.single.map K L).app _ (homEquiv' K L f))
    ⟨j, rfl⟩ (fun _ => Option.some.inj) φ x

/-- On families with one space the functor is the formal sums of simplices. -/
theorem ofNerve_comp_ofSpaces : ofNerve Kan.{0} ≫ mapOfEnriched ObjectFam.single ≫ ofSpaces =
    nerveMap (ObjectProperty.ι _ ⋙ freeKan) ≫ ofNerve Kan.{0} ≫
      mapOfEnriched SpacesInCat.kanToCat ≫ singleCat.hom ≫
        (underlying CatInftyTimes.proj.{0}).ι := by
  have h₁ : singleCat.hom ≫ (underlying CatInftyTimes.proj.{0}).ι =
      mapOfEnriched (ObjectTuple.ofObject.comp SSet (CartesianTuples.fam 1)) :=
    CartesianTuples.tupled.underlyingIso_hom_ι CatFamily.isConstantOnEdges_indexFunctor
  have h₂ := ofNerve_comp_mapOfEnriched (ObjectFam.single.comp SSet ofFamilies)
  have h₃ := ofNerve_comp_mapOfEnriched ((SpacesInCat.kanToCat.comp SSet
    ObjectTuple.ofObject).comp SSet (CartesianTuples.fam 1))
  rw [h₁]
  refine h₂.trans ?_
  rw [underlying_single_comp_ofFamilies]
  exact (congrArg (fun t => nerveMap (ObjectProperty.ι _ ⋙ freeKan) ≫ t) h₃).symm

/-- On families with one member the functor is the chains on the space. -/
theorem nerveMap_single_comp_ofSpaces :
    nerveMap OneMember.single ≫ ofNerve SnglrFam ≫ ofTensorNerve ≫ ofSpaces =
      nerveMap OneMember.space ≫ chainsCat ≫ (underlying CatInftyTimes.proj.{0}).ι := by
  refine (congrArg (fun t => t ≫ ofSpaces) nerveMap_single_comp_ofTensorNerve).trans ?_
  refine (congrArg (fun t => nerveMap (OneMember.space ⋙ singularKan) ≫ ofNerve Kan.{0} ≫ t ≫
    ofSpaces) (objectFamNerve.underlyingIso_hom_ι Kan.{0})).trans ?_
  exact congrArg (fun t => nerveMap (OneMember.space ⋙ singularKan) ≫ t) ofNerve_comp_ofSpaces

/-- Colimits of chains among spaces are colimits among infinity-categories. -/
theorem isColimitCocone_chainsCat {J : Type 1} [Category.{0} J] {D : J ⥤ TopCat.{0}} {c : Cocone D}
    (hc : IsColimitCocone (nerveCocone (chainsKan.mapCocone c) ≫ ofNerve Kan.{0})
      (vertexOf (chainsKan.obj c.pt))) :
    IsColimitCocone (nerveCocone c ≫ chainsCat) (chainsCat.app _ (nerveEquiv.symm c.pt)) := by
  have h := (SpacesInCat.isColimitCocone_comp hc).comp_iso singleCat
  have e : (nerveMap chainsKan).app (op ⦋0⦌) (nerveEquiv.symm c.pt) =
    nerveEquiv.symm (chainsKan.obj c.pt) := ComposableArrows.ext₀ rfl
  rw [← nerveCocone_comp_nerveMap] at h
  exact (congrArg (fun y => IsColimitCocone (nerveCocone c ≫ chainsCat) (singleCat.hom.app _
    ((mapOfEnriched SpacesInCat.kanToCat).app _ ((ofNerve Kan.{0}).app _ y)))) e).mpr h

/-- Chains are a symmetric monoidal functor. -/
theorem isSymMonFunctor_chains (B : CategoryOfBasics)
    (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤) [IsManifoldProperty P] :
    IsSymMonFunctor (mfldTensor.proj B P) CatInftyTimes.proj.{0} (chains B P) := by
  have h := isSymMonFunctor_ofMfld B P
  exact ⟨(congrArg (fun t => ofMfld B P ≫ t) isSymMonFunctor_ofSpaces.1).trans h.1,
    fun e he => isSymMonFunctor_ofSpaces.2 _ (h.2 e he)⟩

end FurtherNotions.FormalSums

end
