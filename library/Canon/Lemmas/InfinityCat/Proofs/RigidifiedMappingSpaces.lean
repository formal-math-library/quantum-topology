import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FullyFaithfulTransport
import Canon.Bridge.Proofs.InfinityCat.Presheaves.InitialUniversal
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.IndEquivalence.NerveEmbedding
import Canon.Lemmas.InfinityCat.SectionsRestrictionMaps
import Canon.Lemmas.FurtherNotions.YonedaRigid.LargeRigidification
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.FreeAgreement
import Canon.Lemmas.FurtherNotions.YonedaRigid.RealisedCategory

/-!
# Fully faithful maps of simplicial sets through their simplicial categories

A map `F : C ⟶ D` of simplicial sets gives a simplicial functor `ℭ[C] ⟶ ℭ[D]`.  Its mapping objects
are the mapping spaces of the homotopy categories of `C` and `D`, enriched in the homotopy category
of spaces.  So `F` is fully faithful exactly when this functor is a weak homotopy equivalence on
mapping objects.

For the proof let `C ⟶ K` be an inner anodyne map into a quasicategory.  Its extension from `K` to
the coherent nerve of a fibrant replacement of `ℭ[C]` is fully faithful, since the identity of an
object is a universal element of the maps out of it, on the nerve as on `K`.

See more: Lurie, *Higher topos theory*, Definitions 1.1.5.14 and 1.2.10.1.

## Main results

* `FurtherNotions.YonedaRigid.isFullyFaithful_of_isFree`: a quasicategory under a simplicial set, in the
  coherent nerve of its simplicial category.
* `InfinityCat.isFullyFaithful_iff_isWeakEquivalence_rigidification`
-/

universe v u' u w

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite CoherentNerve
open SSet hiding Kan
open InfinityCat hiding Kan
open InfinityCat.SpacesProduct (Kan edgeOfHom)
open InfinityCat.DiscretePoints (ptKan)

noncomputable section

namespace FurtherNotions.YonedaRigid

section Realised

attribute [local instance] monoidalSingular

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type u'} [Category.{v} D]
  [SimplicialCategory D]

/-- The action of a simplicial functor on the singular complexes of the realisations. -/
def realisedMap (F : EnrichedFunctor SSet.{v} C D) :
    EnrichedFunctor SSet.{v} (Realised C) (Realised D) where
  obj X := (toRealised D).obj (F.obj X)
  map X Y := singular.map (F.map X Y)
  map_id X := by
    refine (Category.assoc _ _ _).trans (congrArg (Functor.LaxMonoidal.ε singular ≫ ·) ?_)
    exact (singular.map_comp _ _).symm.trans (congrArg singular.map (F.map_id _))
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Functor.LaxMonoidal.μ singular _ _ ≫ ·)
      ((singular.map_comp _ _).symm.trans ((congrArg singular.map (F.map_comp _ _ _)).trans
        (singular.map_comp _ _)))).trans ?_
    exact (Functor.LaxMonoidal.μ_natural_assoc singular _ _ _).symm

/-- The unit is natural in simplicial functors. -/
theorem comp_toRealised (F : EnrichedFunctor SSet.{v} C D) :
    F.comp SSet.{v} (toRealised D) = (toRealised C).comp SSet.{v} (realisedMap F) :=
  EnrichedFunctor.ext SSet.{v} (fun _ => rfl) fun X Y =>
    (Category.comp_id _).trans (sSetTopAdj.unit.naturality (F.map X Y))

end Realised

section

variable {A B : Type w} [Category.{w} A] [SimplicialCategory A] [Category.{w} B]
  [SimplicialCategory B]

/-- A simplicial functor in the larger universe. -/
def largeMap (F : EnrichedFunctor SSet.{w} A B) : EnrichedFunctor SSet.{w} (Large A) (Large B) :=
  ((Reindexed.value _).comp SSet.{w} F).comp SSet.{w} (raise B)

end

/-- The map from a simplicial set to the coherent nerve of its simplicial category is natural. -/
theorem largeUnit_comp_largeMap {X Y : SSet.{w}} (f : X ⟶ Y) (R : Rigidification X)
    (S : Rigidification Y) : largeUnit R ≫ mapOfEnriched (largeMap (Rigidification.map f R S)) =
      SSet.uliftFunctor.{w + 1}.map f ≫ largeUnit S := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine (comp_raise_comp_value (R.unit.app d s.down) (Rigidification.map f R S) (raise _)).trans ?_
  exact congrArg (fun z : EnrichedFunctor SSet.{w} _ S.carrier => z.comp SSet.{w} (raise S.carrier))
    (R.fac (f ≫ S.unit) d s.down)

variable {C D : Type (w + 1)} [Category.{w} C] [SimplicialCategory C] [Category.{w} D]
  [SimplicialCategory D] [∀ X Y : D, KanComplex (sHom X Y)]

/-- Let `f : S ⟶ K` be an inner anodyne map into a quasicategory and `C` free on `S`.  A functor
from `K` to the coherent nerve of a simplicial category with Kan mapping objects is fully faithful
if it extends a simplicial functor on `C` that is a weak equivalence on mapping objects. -/
theorem isFullyFaithful_of_isFree {S K : SSet.{w + 1}} {f : S ⟶ K}
    (hf : innerAnodyneExtensions f) [Quasicategory K] (hK : HasSmallSimplices.{w} K)
    {u : S ⟶ SimplicialNerve C} (hu : IsFree u) (φ : EnrichedFunctor SSet.{w} C D)
    (hφ : ∀ x y, HigherCat.IsWeakEquivalence (φ.map x y)) {v : K ⟶ SimplicialNerve D}
    (hv : f ≫ v = u ≫ mapOfEnriched φ) : InfinityCat.IsFullyFaithful v := by
  have : Quasicategory (SimplicialNerve D) := quasicategory_simplicialNerve
  have : Quasicategory kanComplexNerve.{w} := quasicategory_infinityCategoryOfSpaces
  refine isFullyFaithful_iff.2 fun k k' => ?_
  obtain ⟨s, rfl⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hf k
  obtain ⟨x, hx⟩ := CoherentNerve.exists_eq_vertexOf (u.app _ s)
  replace hx : u.app _ s = objVertex x := hx
  have hV : CoherentNerve.vertexOf (φ.obj x) = v.app _ (f.app _ s) :=
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hv _) s).trans
      ((congrArg ((mapOfEnriched φ).app _) hx).trans (map_app_objVertex φ x))).symm
  obtain ⟨e, he, heu⟩ := exists_isUniversalArrow_identityEdge (φ.obj x)
  have h := heu.of_endpoints_eq rfl hV (e.ofEq rfl (congrArg _ hV)) rfl
  refine h.isHomotopyEquivalence_mapSpaceMap (η' := e.ofEq rfl (congrArg _ hV)) rfl ?_ k'
  exact isUniversalArrow_of_isFree_of_innerAnodyne hf hK hu (φ.comp SSet.{w}
    (mapsOutFunctor (φ.obj x))) (by rw [reassoc_of% hv, mapOfEnriched_comp]) hx
      (t := mapsOutPoint (φ.obj x) ptKan) (fun y => isWeakEquivalence_orbit_mapsOutPoint (hφ x y))
      _ he

end FurtherNotions.YonedaRigid

namespace InfinityCat

open FurtherNotions.YonedaRigid FurtherTheory.AnimatedEquivalence

/-- A map whose lift to a larger universe is an equivalence on spaces of maps is one. -/
theorem isHomEquivalence_of_ulift {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : IsHomEquivalence (SSet.uliftFunctor.{v}.map f)) : IsHomEquivalence f := fun x y => by
  obtain ⟨a, rfl⟩ : ∃ a, x = SSet.const a :=
    ⟨yonedaEquiv x, (yonedaEquiv.symm_apply_apply x).symm.trans
      (InfinityCat.altSliceOver.yonedaEquiv_symm_eq_const _)⟩
  have e : SSet.uliftFunctor.{v}.map (SSet.fibreMap f (SSet.const a) y) =
      (uliftVertexFibreIso (SSet.const a) y _ fun _ ↦ rfl).hom ≫
        SSet.fibreMap (SSet.uliftFunctor.{v}.map f)
          (SSet.const (Y := SSet.uliftFunctor.{v}.obj X) (ULift.up a)) (ULift.up y) ≫
          (uliftVertexFibreIso (SSet.const a ≫ f) (f.app _ y) _ fun _ ↦ rfl).inv :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have h : Canon.IsWeakEquivalence
      (SSet.uliftFunctor.{v}.map (SSet.fibreMap f (SSet.const a) y)) := by
    rw [e]
    exact (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom _)).comp
      ((hf _ _).comp (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_inv _)))
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← Ulift.isWeakEquivalence_iff_higherCat,
    Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat,
    ← HigherCat.Bridge.isWeakEquivalence_iff] at h
  exact h

/-- A functor of quasicategories is fully faithful exactly when its lift to a larger universe is. -/
theorem isFullyFaithful_ulift_iff {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {f : C ⟶ D} : IsFullyFaithful (SSet.uliftFunctor.{v}.map f) ↔ IsFullyFaithful f :=
  ⟨fun h => isFullyFaithful_iff_isHomEquivalence.2
    (isHomEquivalence_of_ulift (isFullyFaithful_iff_isHomEquivalence.1 h)), isFullyFaithful_ulift⟩

/-- A simplicial functor between simplicial categories with Kan mapping objects is a homotopy
equivalence on the mapping space of two objects of the coherent nerve exactly when it is a weak
equivalence on their mapping object. -/
theorem isHomotopyEquivalence_mapSpaceMap_mapOfEnriched_iff {C D : Type u} [Category.{v} C]
    [SimplicialCategory C] [Category.{v} D] [SimplicialCategory D]
    [∀ X Y : C, KanComplex (sHom X Y)] [∀ X Y : D, KanComplex (sHom X Y)]
    (F : EnrichedFunctor SSet.{v} C D) {X Y : C} {a b : (SimplicialNerve C) _⦋0⦌}
    (ha : a = CoherentNerve.vertexOf X) (hb : b = CoherentNerve.vertexOf Y) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (mapOfEnriched F) a b) ↔
      HigherCat.IsWeakEquivalence (F.map X Y) := by
  subst ha hb
  have : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve D) := quasicategory_simplicialNerve
  have hp : ∀ {a b : (SimplicialNerve C) _⦋0⦌} {a' b' : (SimplicialNerve D) _⦋0⦌}
      (ha : (mapOfEnriched F).app _ a = a') (hb : (mapOfEnriched F).app _ b = b'),
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (mapOfEnriched F) a b) ↔
        HigherCat.IsWeakEquivalence (push (mapOfEnriched F) ha hb) := by
    rintro a b _ _ rfl rfl
    rw [show push (mapOfEnriched F) rfl rfl = mapSpaceMap (mapOfEnriched F) a b from
      MapSpace.hom_ext_family (by
        rw [← Category.id_comp (push _ rfl rfl), family_push, MapSpace.family_id]
        exact (whiskerRight_mapSpaceMap_comp_eval _ _ _).symm)]
    exact ⟨IsHomotopyEquivalence.isWeakEquivalence,
      MapSpace.isHomotopyEquivalence_of_isWeakEquivalence⟩
  have h := mappingUnit_push F X Y
  have hX := isWeakEquivalence_mappingUnit X Y
  have hF := isWeakEquivalence_mappingUnit (F.obj X) (F.obj Y)
  rw [hp (mapOfEnriched_vertexOf F X) (mapOfEnriched_vertexOf F Y),
    ← SSet.Ulift.isWeakEquivalence_iff_higherCat (F.map X Y),
    ← SSet.Ulift.isWeakEquivalence_map_iff.{u}, SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact ⟨fun hw => hF.of_comp_right (h ▸ hX.comp hw), fun hw => hX.of_comp_left (h ▸ hw.comp hF)⟩

/-- Every simplicial set has an inner anodyne map into a quasicategory. -/
theorem exists_quasicategory_of_innerAnodyne (C : SSet.{u}) :
    ∃ (K : SSet.{u}) (i : C ⟶ K), Quasicategory K ∧ innerAnodyneExtensions i := by
  let φ := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.{u}.rlp (Limits.terminal.from C)
  have : InnerFibration φ.p := ⟨φ.hp⟩
  exact ⟨φ.Z, φ.i, (quasicategory_iff_of_isTerminal φ.p Limits.terminalIsTerminal).2 this, φ.hi⟩

/-- A map into a quasicategory extends along an inner anodyne map. -/
theorem exists_comp_eq_of_innerAnodyne {A B D : SSet.{u}} [Quasicategory D] {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) (f : A ⟶ D) : ∃ g : B ⟶ D, i ≫ g = f := by
  have := hi _ (mem_innerFibrations (Limits.terminal.from D))
  have sq : CommSq f i (Limits.terminal.from D) (Limits.terminal.from B) :=
    ⟨Limits.terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- An inner anodyne map into a quasicategory does not change whether a functor is fully
faithful. -/
theorem isFullyFaithful_innerAnodyne_comp_iff {A B D : SSet.{u}} [Quasicategory B] [Quasicategory D]
    {i : A ⟶ B} (hi : innerAnodyneExtensions i) {g : B ⟶ D} :
    IsFullyFaithful (i ≫ g) ↔ IsFullyFaithful g := by
  refine (isFullyFaithful_iff_of_innerAnodyne hi (MorphismProperty.id_mem _ D)
    (Category.comp_id _).symm).trans ⟨fun h => isFullyFaithful_iff.2 fun k k' => ?_,
      fun h x y => isFullyFaithful_iff.1 h _ _⟩
  obtain ⟨x, rfl⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hi k
  obtain ⟨y, rfl⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hi k'
  exact h x y

/-- A simplicial functor is a weak equivalence on a mapping object exactly when it is one on the
singular complex of its realisation. -/
theorem isWeakEquivalence_realisedMap_iff {C D : Type u} [Category.{v} C] [SimplicialCategory C]
    [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D) (X Y : C) :
    HigherCat.IsWeakEquivalence ((realisedMap F).map ((toRealised C).obj X)
      ((toRealised C).obj Y)) ↔ HigherCat.IsWeakEquivalence (F.map X Y) := by
  have h : F.map X Y ≫ (toRealised D).map (F.obj X) (F.obj Y) = (toRealised C).map X Y ≫
      (realisedMap F).map ((toRealised C).obj X) ((toRealised C).obj Y) :=
    sSetTopAdj.unit.naturality (F.map X Y)
  have hC := isWeakEquivalence_toRealised_map C X Y
  have hD := isWeakEquivalence_toRealised_map D (F.obj X) (F.obj Y)
  exact ⟨fun hw => hD.of_comp_right (h ▸ hC.comp hw), fun hw => hC.of_comp_left (h ▸ hw.comp hD)⟩

/-- **Fully faithful maps of simplicial sets through their simplicial categories.**  A map
`F : C ⟶ D` is fully faithful exactly when `ℭ[C] ⟶ ℭ[D]` is a weak homotopy equivalence on the
mapping objects of any two vertices of `C`: when the functor of homotopy categories enriched in
spaces is fully faithful. -/
theorem isFullyFaithful_iff_isWeakEquivalence_rigidification {C D : SSet.{w}} (F : C ⟶ D)
    (R : Rigidification C) (S : Rigidification D) :
    IsFullyFaithful F ↔ ∀ x y : C _⦋0⦌,
      HigherCat.IsWeakEquivalence ((Rigidification.map F R S).map (R.obj x) (R.obj y)) := by
  obtain ⟨K, i, _, hi⟩ := exists_quasicategory_of_innerAnodyne C
  obtain ⟨L, j, _, hj⟩ := exists_quasicategory_of_innerAnodyne D
  obtain ⟨F', hF'⟩ := exists_comp_eq_of_innerAnodyne hi (F ≫ j)
  have : Quasicategory (SimplicialNerve (Realised (Large R.carrier))) :=
    quasicategory_simplicialNerve
  have : Quasicategory (SimplicialNerve (Realised (Large S.carrier))) :=
    quasicategory_simplicialNerve
  have hi' := FurtherTheory.innerAnodyneExtensions_ulift.{w + 1} hi
  have hj' := FurtherTheory.innerAnodyneExtensions_ulift.{w + 1} hj
  obtain ⟨v, hv⟩ := exists_comp_eq_of_innerAnodyne hi'
    (largeUnit R ≫ mapOfEnriched (toRealised (Large R.carrier)))
  obtain ⟨v', hv'⟩ := exists_comp_eq_of_innerAnodyne hj'
    (largeUnit S ≫ mapOfEnriched (toRealised (Large S.carrier)))
  have hK : HasSmallSimplices.{w} K := fun _ _ => inferInstance
  have hL : HasSmallSimplices.{w} L := fun _ _ => inferInstance
  have hvf := isFullyFaithful_of_isFree hi' hK.ulift (isFree_largeUnit R) _
    (isWeakEquivalence_toRealised_map (Large R.carrier)) hv
  have hvf' := isFullyFaithful_of_isFree hj' hL.ulift (isFree_largeUnit S) _
    (isWeakEquivalence_toRealised_map (Large S.carrier)) hv'
  let Ψ := realisedMap (largeMap (Rigidification.map F R S))
  have key : SSet.uliftFunctor.{w + 1}.map i ≫ SSet.uliftFunctor.{w + 1}.map F' ≫ v' =
      SSet.uliftFunctor.{w + 1}.map i ≫ v ≫ mapOfEnriched Ψ := by
    rw [reassoc_of% hv, ← mapOfEnriched_comp, ← comp_toRealised, mapOfEnriched_comp,
      ← Category.assoc (largeUnit R), largeUnit_comp_largeMap, Category.assoc, ← hv',
      ← Functor.map_comp_assoc, hF', Functor.map_comp, Category.assoc]
  have hvert : ∀ x : C _⦋0⦌, v.app _ ((SSet.uliftFunctor.{w + 1}.map i).app _ ⟨x⟩) =
      CoherentNerve.vertexOf ((toRealised _).obj ((raise _).obj (R.obj x))) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hv _) ⟨x⟩).trans
      (CoherentNerve.eq_vertexOf_obj _)
  have hmap : ∀ x y : C _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (v ≫ mapOfEnriched Ψ) ((SSet.uliftFunctor.{w + 1}.map i).app _ ⟨x⟩)
        ((SSet.uliftFunctor.{w + 1}.map i).app _ ⟨y⟩)) ↔
      HigherCat.IsWeakEquivalence ((Rigidification.map F R S).map (R.obj x) (R.obj y)) := by
    intro x y
    have hxy := IsHomotopyEquivalence.isWeakEquivalence (isFullyFaithful_iff.1 hvf
      ((SSet.uliftFunctor.{w + 1}.map i).app _ ⟨x⟩) ((SSet.uliftFunctor.{w + 1}.map i).app _ ⟨y⟩))
    have h := (isHomotopyEquivalence_mapSpaceMap_mapOfEnriched_iff Ψ (hvert x) (hvert y)).trans
      (isWeakEquivalence_realisedMap_iff (largeMap (Rigidification.map F R S)) _ _)
    have h' : (largeMap (Rigidification.map F R S)).map ((raise _).obj (R.obj x))
        ((raise _).obj (R.obj y)) = (Rigidification.map F R S).map (R.obj x) (R.obj y) :=
      (Category.comp_id _).trans (Category.id_comp _)
    refine Iff.trans ?_ (h.trans (Iff.of_eq (congrArg HigherCat.IsWeakEquivalence h')))
    refine (Iff.of_eq (congrArg InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap_comp v (mapOfEnriched Ψ) _ _))).trans ?_
    exact ⟨fun hw => MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
      (hxy.of_comp_left (IsHomotopyEquivalence.isWeakEquivalence hw)),
        fun hw => MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
          (hxy.comp (IsHomotopyEquivalence.isWeakEquivalence hw))⟩
  calc IsFullyFaithful F
    _ ↔ IsFullyFaithful F' := (isFullyFaithful_iff_of_innerAnodyne hi hj hF').trans
      ((isFullyFaithful_iff_of_innerAnodyne hi (MorphismProperty.id_mem _ L)
        (Category.comp_id _).symm).symm.trans (isFullyFaithful_innerAnodyne_comp_iff hi))
    _ ↔ IsFullyFaithful (SSet.uliftFunctor.{w + 1}.map F') := isFullyFaithful_ulift_iff.symm
    _ ↔ IsFullyFaithful (SSet.uliftFunctor.{w + 1}.map F' ≫ v') :=
      ⟨fun h => isFullyFaithful_comp_of_quasicategory h hvf', isFullyFaithful_of_comp_right hvf'⟩
    _ ↔ IsFullyFaithful (v ≫ mapOfEnriched Ψ) := by
      rw [← isFullyFaithful_innerAnodyne_comp_iff hi', key,
        isFullyFaithful_innerAnodyne_comp_iff hi']
    _ ↔ _ := by
      refine isFullyFaithful_iff.trans ⟨fun h x y => (hmap x y).1 (h _ _), fun h k k' => ?_⟩
      obtain ⟨⟨x⟩, rfl⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hi' k
      obtain ⟨⟨y⟩, rfl⟩ := RelativeLocalization.surjective_app_of_innerAnodyne hi' k'
      exact (hmap x y).2 (h x y)

end InfinityCat
