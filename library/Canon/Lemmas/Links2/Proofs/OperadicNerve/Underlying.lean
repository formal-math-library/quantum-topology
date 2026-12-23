/-
The underlying ∞-category of an operadic nerve, in the proofs and as an official notion.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.UnderlyingNerve
import Canon.Lemmas.Links2.OperadicNerve.OneMember
import Canon.Published2.OperadicNerve.Underlying

/-!
# The homotopy coherent nerve in the operadic nerve

The map `InfinityCat.OperadicNerve.toUnderlying` of the homotopy coherent nerve of a topological
category to the underlying ∞-category of its operadic nerve is the one of the families with one
member, and an isomorphism.  The operadic nerve is the one of a simplicial coloured operad, the
families of morphisms with disjoint images, and the map is the official isomorphism
`Published2.OperadicNerve.underlyingIso` of this operad.

## Main results

* `Published2.Links.OperadicNerve.isIso_toUnderlying`
* `Published2.Links.OperadicNerve.toUnderlying_comp_ι_eq`
-/

universe u

open CategoryTheory InfinityCat Simplicial

namespace Published2.Links.OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

variable (hC) in
/-- The homotopy coherent nerves of a topological category are equal by definition. -/
theorem simplicialNerve_eq :
    letI := EnrichedCategory.ofContinuousComp C hC
    SimplicialNerve (InfinityCat.OperadicNerve.Objects hC) = topCoherentNerve C :=
  rfl

variable (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- The morphism of one-member families of a morphism. -/
theorem singleHom_eq {X Y : C} (f : X ⟶ Y) :
    InfinityCat.OperadicNerve.singleHom (hC := hC) U (fun f => hinj f) (X := X) (Y := Y) f =
      (InfinityCat.OperadicNerve.Fam.single hinj).map f := by
  refine Subtype.ext (funext fun (i : Fin 1) => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- The simplicial functors of one-member families are equal. -/
theorem single_eq :
    letI := EnrichedCategory.ofContinuousComp C hC
    letI := EnrichedCategory.ofContinuousComp (InfinityCat.OperadicNerve.Fam U hC)
      InfinityCat.OperadicNerve.Fam.continuous_comp_hom
    InfinityCat.OperadicNerve.single (hC := hC) U (fun f => hinj f) =
      (EnrichedFunctor.ofContinuousMap hC InfinityCat.OperadicNerve.Fam.continuous_comp_hom
        (InfinityCat.OperadicNerve.Fam.single hinj)
          (Published2.OperadicNerve.continuous_single_map hinj)).transport TopCat.toSSet := by
  have h : (InfinityCat.OperadicNerve.single (hC := hC) U (fun f => hinj f)).map = fun X Y =>
      TopCat.toSSet.map (TopCat.ofHom
        ⟨_, Published2.OperadicNerve.continuous_single_map (hC := hC) hinj X Y⟩) :=
    funext fun X => funext fun Y => congrArg TopCat.toSSet.map
      (TopCat.hom_ext (ContinuousMap.ext fun f => singleHom_eq hinj f))
  exact Published2.OperadicNerve.enrichedFunctor_mk_congr h _ _ _ _

/-- The map of the proofs is the one of the families with one member. -/
theorem toUnderlying_eq :
    letI := EnrichedCategory.ofContinuousComp C hC
    InfinityCat.OperadicNerve.toUnderlying (hC := hC) U (fun f => hinj f) =
      SSet.Subcomplex.lift (Published2.OperadicNerve.ofCoherentNerve hinj) (range_le_fibre _ _ _
        (Published2.OperadicNerve.ofCoherentNerve_comp_proj (hC := hC) hinj)) := by
  let _ := EnrichedCategory.ofContinuousComp C hC
  refine (cancel_mono (underlying (InfinityCat.OperadicNerve.proj U hC)).ι).1 ?_
  exact congrArg CoherentNerve.mapOfEnriched (single_eq hinj)

/-- **The map of the proofs is an isomorphism.** -/
theorem isIso_toUnderlying :
    letI := EnrichedCategory.ofContinuousComp C hC
    IsIso (InfinityCat.OperadicNerve.toUnderlying (hC := hC) U (fun f => hinj f)) := by
  let _ := EnrichedCategory.ofContinuousComp C hC
  rw [toUnderlying_eq]
  exact Published2.OperadicNerve.isIso_lift_ofCoherentNerve hinj

open Published2.OperadicNerve in
/-- **The map of the proofs is the official isomorphism of the simplicial operad of families of
morphisms with disjoint images.** -/
theorem toUnderlying_comp_ι_eq :
    letI := EnrichedCategory.ofContinuousComp C hC
    InfinityCat.OperadicNerve.toUnderlying (hC := hC) U (fun f => hinj f) ≫
        (underlying (InfinityCat.OperadicNerve.proj U hC)).ι =
      CoherentNerve.mapOfEnriched (oneMemberFunctor hC hinj) ≫ (underlyingIso (operad U hC)).hom ≫
        (underlying (FurtherNotions.SimplicialOperad.operadicNerveProj (operad U hC))).ι ≫
          (nerveIso U hC).hom := by
  rw [toUnderlying_eq]
  exact (map_comp_ofUnderlyingNerve_comp_nerveIso hinj).symm

end Published2.Links.OperadicNerve
