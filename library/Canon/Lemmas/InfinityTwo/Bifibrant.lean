import Canon.CategoryTheory.InfinityTwo.Functor.Replacement
import Canon.Lemmas.Checks.FunctorSpace.PowerComplete
import Canon.Lemmas.InfinityTwo.CornerExtension

/-!
# Simplicial objects in simplicial sets that are fibrant in both directions

For a simplicial object `H` in simplicial sets, the maps from a simplicial set `K` to `H` form a
simplicial set. When restriction of these maps along monomorphisms is an isofibration, `H` is Reedy
fibrant for the Joyal model structure. When in addition restriction along trivial cofibrations is a
trivial fibration, `H` is fibrant in both directions, and so is every internal hom to `H`.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.IsReedyFibrant`, `AdditionalLemmas.InfinityTwo.IsBifibrant`
* `AdditionalLemmas.InfinityTwo.isReedyFibrant_iff`: Reedy fibrancy is a lifting property.
* `AdditionalLemmas.InfinityTwo.IsBifibrant.internalHom`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion FoundationalLemmas.Joyal

namespace AdditionalLemmas.InfinityTwo

variable {H : SimplicialObject SSet.{u}}

/-- Restriction of the maps out of simplicial sets along monomorphisms is an isofibration of
quasicategories: the simplicial object is Reedy fibrant for the Joyal model structure. -/
structure IsReedyFibrant (H : SimplicialObject SSet.{u}) : Prop where
  isIsofibration {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    InfinityCat.IsIsofibration (shapeSpace.res i H)

/-- A simplicial object in simplicial sets is *fibrant in both directions* when it is Reedy fibrant
and restriction along the trivial cofibrations of the Joyal model structure is a trivial
fibration. -/
structure IsBifibrant (H : SimplicialObject SSet.{u}) : Prop extends IsReedyFibrant H where
  rlp {K L : SSet.{u}} (i : K ⟶ L) [Mono i] : RestrictionBijective i →
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res i H)

/-- Bijective restriction passes to isomorphic maps. -/
theorem restrictionBijective_of_arrow_iso {A B A' B' : SSet.{u}} {i : A ⟶ B} {i' : A' ⟶ B'}
    (e : Arrow.mk i ≅ Arrow.mk i') (h : RestrictionBijective i) : RestrictionBijective i' := by
  rw [Arrow.iso_w' e]
  exact (restrictionBijective_of_isIso _).comp (h.comp (restrictionBijective_of_isIso _))

/-- A monomorphism is isomorphic to the inclusion of its range. -/
noncomputable def rangeIso {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    Arrow.mk j ≅ Arrow.mk (Subcomplex.range j).ι :=
  Arrow.isoMk (asIso (Subcomplex.toRange j)) (Iso.refl _) (by simp)

/-- Isomorphic shapes have isomorphic simplicial sets of maps. -/
def shapeIso {K L : SSet.{u}} (e : K ≅ L) (H : SimplicialObject SSet.{u}) :
    shapeSpace L H ≅ shapeSpace K H where
  hom := shapeSpace.res e.hom H
  inv := shapeSpace.res e.inv H
  hom_inv_id := by rw [← shapeSpace.res_comp, e.inv_hom_id, shapeSpace.res_id]
  inv_hom_id := by rw [← shapeSpace.res_comp, e.hom_inv_id, shapeSpace.res_id]

/-- Restrictions along isomorphic maps of shapes are isomorphic. -/
def resIso {K L K' L' : SSet.{u}} {i : K ⟶ L} {i' : K' ⟶ L'}
    (e : Arrow.mk i ≅ Arrow.mk i') (H : SimplicialObject SSet.{u}) :
    Arrow.mk (shapeSpace.res i' H) ≅ Arrow.mk (shapeSpace.res i H) :=
  Arrow.isoMk (shapeIso (Arrow.rightFunc.mapIso e) H) (shapeIso (Arrow.leftFunc.mapIso e) H)
    ((shapeSpace.res_comp _ _).symm.trans
      ((congrArg (shapeSpace.res · H) (Arrow.w e.hom).symm).trans (shapeSpace.res_comp _ _)))

/-- Lifting against the restriction of maps out of shapes is extension from a corner. -/
theorem hasLiftingProperty_res_iff_range {K L A B : SSet.{u}} (i : K ⟶ L) [Mono i] (j : A ⟶ B)
    [Mono j] : HasLiftingProperty j (shapeSpace.res i H) ↔
      ExtendsFromCorner (Functor.uncurry.obj H) (Subcomplex.range i) (Subcomplex.range j) := by
  rw [← hasLiftingProperty_res_iff_extendsFromCorner,
    HasLiftingProperty.iff_of_arrow_iso_left (rangeIso j),
    HasLiftingProperty.iff_of_arrow_iso_right _ (resIso (rangeIso i) H)]

/-- A map of quasicategories that lifts against the trivial cofibrations of the Joyal model
structure is an isofibration. -/
theorem isIsofibration_of_hasLiftingProperty {X Y : SSet.{u}} (q : X ⟶ Y) [Quasicategory X]
    [Quasicategory Y] (h : ∀ {A B : SSet.{u}} (j : A ⟶ B) [Mono j], RestrictionBijective j →
      HasLiftingProperty j q) : InfinityCat.IsIsofibration q := by
  refine (SSet.isIsofibration_iff_infinityCat _).1 ((fibrations_iff_isIsofibration q).1 ?_)
  rintro A B j ⟨hj, hj'⟩
  have : Mono j := hj
  exact h j (weakCategoricalEquivalences_iff_restrictionBijective.1 hj')

/-- Inner horn inclusions have bijective restriction. -/
theorem restrictionBijective_of_innerHornInclusions {A B : SSet.{u}} {j : A ⟶ B}
    (hj : innerHornInclusions j) : RestrictionBijective j :=
  restrictionBijective_of_llp fun _ _ _ hq => hq.2.2.1.mem _ hj

/-- Reedy fibrancy is a lifting property. -/
theorem isReedyFibrant_iff : IsReedyFibrant H ↔ ∀ {K L A B : SSet.{u}} (i : K ⟶ L) [Mono i]
    (j : A ⟶ B) [Mono j], RestrictionBijective j → HasLiftingProperty j (shapeSpace.res i H) := by
  refine ⟨fun h K L A B i _ j _ hj => hj.hasLiftingProperty (h.isIsofibration i),
    fun h => ⟨fun {K L} i _ => ?_⟩⟩
  have hq : ∀ K : SSet.{u}, Quasicategory (shapeSpace K H) := fun K => by
    refine (SSet.quasicategory_iff_of_isTerminal (shapeSpace.res (⊥ : K.Subcomplex).ι H)
      (Checks.FunctorSpace.isTerminalMaps SSet.Subcomplex.isInitialBot H.flip)).2 ⟨?_⟩
    intro A B j hj
    have : Mono j := by
      obtain ⟨k, h₀, hn⟩ := hj
      infer_instance
    exact h _ j (restrictionBijective_of_innerHornInclusions hj)
  have := hq K
  have := hq L
  exact isIsofibration_of_hasLiftingProperty _ fun j _ hj => h i j hj

/-- **The internal hom into a simplicial object that is fibrant in both directions is so too.** -/
theorem IsBifibrant.internalHom {P : SimplicialObject SSet.{u}} (hP : IsBifibrant P)
    (S : SimplicialObject SSet.{u}) : IsBifibrant (internalHom S P) := by
  have key : ∀ {K L A B : SSet.{u}} (i : K ⟶ L) [Mono i] (j : A ⟶ B) [Mono j],
      (∀ k m : ℕ, HasLiftingProperty (∂Δ[m].unionProd (Subcomplex.range j)).ι
        (shapeSpace.res (∂Δ[k].unionProd (Subcomplex.range i)).ι P)) →
      HasLiftingProperty j (shapeSpace.res i (AdditionalLemmas.InfinityTwo.internalHom S P)) := by
    intro K L A B i _ j _ h
    rw [hasLiftingProperty_res_iff_range]
    have e : Functor.uncurry.obj (AdditionalLemmas.InfinityTwo.internalHom S P) =
      (Functor.uncurry.obj S).functorHom (Functor.uncurry.obj P) := Functor.uncurry_obj_curry_obj _
    rw [e]
    exact extendsFromCorner_functorHom _ _ _ _ fun k m =>
      hasLiftingProperty_res_iff_extendsFromCorner _ _ |>.1 (h k m)
  have bij : ∀ {A B : SSet.{u}} (j : A ⟶ B) [Mono j] (m : ℕ), RestrictionBijective j →
      RestrictionBijective (∂Δ[m].unionProd (Subcomplex.range j)).ι := fun j _ m hj =>
    restrictionBijective_of_arrow_iso (Subcomplex.unionProd.ιIso _ _).symm
      ((restrictionBijective_of_arrow_iso (rangeIso j) hj).pushoutProduct_right _)
  refine ⟨isReedyFibrant_iff.2 fun i _ j _ hj => key i j fun k m =>
    isReedyFibrant_iff.1 hP.toIsReedyFibrant _ _ (bij j m hj), fun i _ hi A B j hj => ?_⟩
  have : Mono j := hj
  exact key i j fun k m => hP.rlp _ (bij i k hi) _ (MorphismProperty.monomorphisms.infer_property _)

end AdditionalLemmas.InfinityTwo
