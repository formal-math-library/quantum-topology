import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.LocalizationDeformation

/-!
# Equivalent categories have the same maps into complete Segal spaces

Restriction along an equivalence of categories is bijective on natural equivalence classes of maps
into quasicategories.  So the nerve of an equivalence, read in one direction, restricts the maps
into a complete n-fold Segal space by a weak equivalence.

## Main results

* `FurtherNotions.FreeTangles.isWeakEquivalence_precomp_nerveMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  FoundationalLemmas.Joyal Checks.FunctorSpace
open CobordismGeneral.Localisation (natEquiv_symm natEquiv_trans natEquiv_comp_left)
open SSet (NatEquiv Quasicategory)

namespace FurtherNotions.FreeTangles

section Nerves

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

/-- Naturally isomorphic functors have naturally equivalent composites with every map into a
quasicategory. -/
theorem natEquiv_nerveMap_comp_of_iso {F G : C ⥤ D} (e : F ≅ G) {Z : SSet.{u}} [Quasicategory Z]
    (b : nerve D ⟶ Z) : NatEquiv (nerveMap F ≫ b) (nerveMap G ≫ b) :=
  InfinityCat.natEquiv_nerveMap_comp_of_app (T := MorphismProperty.isomorphisms D)
    (fun f hf => by
      have : IsIso (f : ComposableArrows D 1).hom := hf
      obtain ⟨I⟩ := SSet.isInvertibleEdge_nerve_mk₁ (f : ComposableArrows D 1).hom
      rw [← ComposableArrows.mk₁_hom (f : ComposableArrows D 1)]
      exact ⟨(I.map b).ofEq rfl⟩) e.hom fun c => inferInstanceAs (IsIso (e.hom.app c))

/-- Restriction along an equivalence of categories is bijective on the natural equivalence classes
of maps into every quasicategory. -/
theorem restrictionBijective_nerveMap (F : C ⥤ D) [F.IsEquivalence] :
    RestrictionBijective (nerveMap F) := by
  let E := F.asEquivalence
  refine fun Z _ => ⟨fun a => ⟨nerveMap E.inverse ≫ a, ?_⟩, fun b b' h => ?_⟩
  · exact natEquiv_nerveMap_comp_of_iso E.unitIso.symm a
  · have key : ∀ c : nerve D ⟶ Z, NatEquiv (nerveMap E.inverse ≫ nerveMap F ≫ c) c := fun c =>
      natEquiv_nerveMap_comp_of_iso E.counitIso c
    exact natEquiv_trans (natEquiv_symm (key b))
      (natEquiv_trans (natEquiv_comp_left (nerveMap E.inverse) h) (key b'))

end Nerves

section Lift

variable {C D : Type} [SmallCategory C] [SmallCategory D]

variable (C) in
/-- The nerve of a category in a larger universe is the lifted nerve. -/
def nerveUlift : nerve (AsSmall.{u} C) ≅ nerve C ⋙ uliftFunctor.{u, 0} :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ULift.up (x ⋙ AsSmall.down)
      invFun := fun x => x.down ⋙ AsSmall.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

/-- A faithful functor that is injective on objects is a monomorphism of nerves. -/
theorem mono_nerveMap (F : C ⥤ D) [F.Faithful] (hF : Function.Injective F.obj) :
    Mono (Functor.whiskerRight (nerveMap F) uliftFunctor.{u, 0}) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun x y h => ?_
  have e : x.down ⋙ F = y.down ⋙ F := congrArg ULift.down h
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun i => hF (Functor.congr_obj e i))
    fun i j f => F.map_injective ?_)
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom e f

/-- The nerve of an equivalence that is injective on objects lifts against isofibrations. -/
theorem llp_isofibrations_nerveMap (F : C ⥤ D) [F.IsEquivalence] (hF : Function.Injective F.obj) :
    isofibrations.llp (Functor.whiskerRight (nerveMap F) uliftFunctor.{u, 0}) := by
  intro Z W q hq
  have := mono_nerveMap.{u} F hF
  let F' : AsSmall.{u} C ⥤ AsSmall.{u} D := AsSmall.down ⋙ F ⋙ AsSmall.up
  let e : Arrow.mk (nerveMap F') ≅
      Arrow.mk (Functor.whiskerRight (nerveMap F) uliftFunctor.{u, 0}) :=
    Arrow.isoMk (nerveUlift C) (nerveUlift D) rfl
  have : Mono (nerveMap F') := (MorphismProperty.monomorphisms SSet.{u}).arrow_mk_iso_iff e |>.2
    (MorphismProperty.monomorphisms.infer_property _)
  have : F'.IsEquivalence := by
    have : (AsSmall.down : AsSmall.{u} C ⥤ C).IsEquivalence :=
      inferInstanceAs AsSmall.equiv.inverse.IsEquivalence
    have : (AsSmall.up : D ⥤ AsSmall.{u} D).IsEquivalence :=
      inferInstanceAs AsSmall.equiv.functor.IsEquivalence
    infer_instance
  have := (restrictionBijective_nerveMap F').hasLiftingProperty hq
  exact HasLiftingProperty.of_arrow_iso_left e q

end Lift

section Direction

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- A simplicial object read in the direction `i` of the multi-indices. -/
abbrev readIn (i : Fin n) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
  (Pi.eval (fun _ : Fin n => SimplexCategory) i).op

/-- Maps into a complete n-fold Segal space form a complete Segal space in every direction. -/
theorem isCompleteSegalSpace_maps (hX : IsCompleteNFoldSegal X) (i : Fin n)
    (F : NUpleSimplicialSpace.{u} n) : IsCompleteSegalSpace (directionSpace (readIn i) F X) := by
  let p : Discrete PUnit.{1} × (Fin n → SimplexCategory)ᵒᵖ ⥤ (Fin n → SimplexCategory)ᵒᵖ :=
    CategoryTheory.Prod.snd _ _
  let s : (Fin n → SimplexCategory)ᵒᵖ ⥤ Discrete PUnit.{1} × (Fin n → SimplexCategory)ᵒᵖ :=
    CategoryTheory.Prod.sectR ⟨⟨⟩⟩ _
  have h := isCompleteSegalSpace_directionSpace (G := p ⋙ X) (fun d => hX.2.1 d.2.unop) i
    (fun _ l => isCompleteSegalSpace_slice hX i l) (p ⋙ F)
  let e : directionSpace (direction (Discrete PUnit.{1}) i) (p ⋙ F) (p ⋙ X) ≅
      directionSpace (readIn i) F X := NatIso.ofComponents (fun c =>
    { hom := coherentNat.reindex s ((p ⋙ F) ⊗ (direction _ i ⋙ corepresented.{u} c ⋙ discrete))
        (p ⋙ X)
      inv := coherentNat.reindex p (F ⊗ (readIn i ⋙ corepresented.{u} c ⋙ discrete)) X
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl
  exact h.of_iso e

/-- Restriction of the maps into a complete n-fold Segal space is a weak equivalence along every
monomorphism of simplicial sets that lifts against isofibrations, read in one direction. -/
theorem isWeakEquivalence_precomp_of_llp (hX : IsCompleteNFoldSegal X) (i : Fin n) {S T : SSet.{u}}
    (α : S ⟶ T) (hα : isofibrations.llp α) : IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft (readIn i) (Functor.whiskerRight α discrete)) X) := by
  have hK : ∀ d, SSet.KanComplex (X.obj d) := fun d => hX.2.1 d.unop
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (shapeSpace.res α (directionSpace (readIn i) (𝟙_ _) X)) := fun _ _ j hj => by
    have : Mono j := hj
    exact (hasLiftingProperty_res_iff α j).2 (hα _ (isIsofibration_whiskerLeft
      (hasFibrantRestrictions_directionSpace hK) (isCompleteSegalSpace_maps hX i _) j))
  have hr : IsWeakEquivalence (directionRes (readIn i) (𝟙_ _) X α) := by
    refine IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_of_isIso (shapeDirectionIso (readIn i) (𝟙_ _) X T).hom) ?_
    rw [← res_comp_shapeDirectionIso]
    exact (isWeakEquivalence_of_rlp_monomorphisms h).comp (isWeakEquivalence_of_isIso _)
  rw [id_whiskerLeft_symm (Functor.whiskerLeft _ _), coherentNat.precomp_comp,
    coherentNat.precomp_comp]
  exact ((isWeakEquivalence_of_isIso _).comp hr).comp (isWeakEquivalence_of_isIso _)

section Cylinder

variable {C D : Type} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)

/-- The objects of two categories joined by a functor, with the morphisms of the target. -/
abbrev Cylinder : Type :=
  InducedCategory D (Sum.elim F.obj id)

/-- The source in the cylinder of a functor. -/
def Cylinder.inl : C ⥤ Cylinder F where
  obj := Sum.inl
  map f := InducedCategory.homMk (F.map f)

/-- The target in the cylinder of a functor. -/
def Cylinder.inr : D ⥤ Cylinder F where
  obj := Sum.inr
  map f := InducedCategory.homMk f

/-- The retraction of the cylinder of a functor onto its target. -/
abbrev Cylinder.proj : Cylinder F ⥤ D :=
  inducedFunctor _

instance : (Cylinder.proj F).IsEquivalence where
  essSurj := ⟨fun d => ⟨Sum.inr d, ⟨Iso.refl d⟩⟩⟩

instance : (Cylinder.inr F).IsEquivalence :=
  have : (Cylinder.inr F ⋙ Cylinder.proj F).IsEquivalence :=
    inferInstanceAs (𝟭 D).IsEquivalence
  Functor.isEquivalence_of_comp_right _ (Cylinder.proj F)

instance [F.IsEquivalence] : (Cylinder.inl F).IsEquivalence :=
  have : (Cylinder.inl F ⋙ Cylinder.proj F).IsEquivalence := ‹_›
  Functor.isEquivalence_of_comp_right _ (Cylinder.proj F)

end Cylinder

variable {C D : Type} [SmallCategory C] [SmallCategory D]

/-- The nerve of a category, read in one direction, as a multi-simplicial space with discrete
levels. -/
abbrev nerveIn (i : Fin n) (C : Type) [SmallCategory C] : NUpleSimplicialSpace.{0} n :=
  readIn i ⋙ nerve C ⋙ discrete

/-- The map of nerves of a functor. -/
abbrev nerveInMap (i : Fin n) (F : C ⥤ D) : nerveIn i C ⟶ nerveIn i D :=
  Functor.whiskerLeft (readIn i) (Functor.whiskerRight (nerveMap F) discrete)

/-- **Equivalent categories have the same maps into complete Segal spaces.** The nerve of an
equivalence of categories, read in one direction, restricts the maps into a complete n-fold Segal
space of any universe by a weak equivalence. -/
theorem isWeakEquivalence_precomp_nerveMap (hX : IsCompleteNFoldSegal X) (i : Fin n) (F : C ⥤ D)
    [F.IsEquivalence] : IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerRight (nerveInMap i F) SSet.uliftFunctor.{u, 0}) X) := by
  have key : ∀ {D' : Type} [SmallCategory D'] {C' : Type} [SmallCategory C'] (G : C' ⥤ D')
      [G.IsEquivalence], Function.Injective G.obj → IsWeakEquivalence (coherentNat.precomp
        (Functor.whiskerRight (nerveInMap i G) SSet.uliftFunctor.{u, 0}) X) := fun G _ hG =>
    isWeakEquivalence_precomp_of_llp hX i _ (llp_isofibrations_nerveMap.{u} G hG)
  have hp : IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerRight (nerveInMap i (Cylinder.proj F)) SSet.uliftFunctor.{u, 0}) X) := by
    refine IsWeakEquivalence.of_comp_right (key (Cylinder.inr F) Sum.inr_injective) ?_
    rw [← coherentNat.precomp_comp]
    exact (congrArg IsWeakEquivalence (coherentNat.precomp_id _ _)).mpr (isWeakEquivalence_id _)
  have h := hp.comp (key (Cylinder.inl F) Sum.inl_injective)
  rwa [← coherentNat.precomp_comp] at h

end Direction

end FurtherNotions.FreeTangles
