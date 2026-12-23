import Canon.Bridge.Proofs.InfinityCat.CatLimits.SpacesDeduction
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Bridge.Proofs.InfinityCat.Presheaves.UnderObjectsFibre
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.Proofs.SpaceElements.PointFamily
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# The elements of a diagram of spaces are classified by it

The left fibration of a diagram of spaces `p` has two models: the elements of `p`, and the base
change along `p` of the slice of spaces under the point.  The arrows from the point to the values of
`p` that the elements carry give a map from the first to the second.  On the fibre over a vertex it
sends the points of the value to the maps from the point to the value, so it is an equivalence.

See more: Lurie, *Higher topos theory*, Corollary 3.3.2.7, for the opposite fibration.

## Main definitions and results

* `InfinityCat.SpaceElements.comparison`: the map.
* `InfinityCat.SpaceElements.isEquivalenceOver_comparison`: it is an equivalence over the base.
* `InfinityCat.SpaceElements.isClassifiedBySpaces_proj`: the diagram classifies its elements.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite Limits SSet CoherentNerve
open InfinityCat.DiscretePoints (ptKan)
open FurtherTheory.AnimatedEquivalence (bottomFamily isConstantAtZero_const sigma_sComp_leg)

noncomputable section

namespace InfinityCat.SpaceElements

variable {B : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ infinityCategoryOfSpaces.{u})
  (k : B _⦋0⦌)

/-- The value of a diagram of spaces at a vertex, as an object. -/
abbrev valueObj : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}) :=
  (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) _ from
    p.app _ ⟨k⟩).obj ⟨⟨0⟩⟩

/-- The simplices of a value as maps from the point. -/
def valuePoints : SSet.uliftFunctor.{u + 1, u}.obj (Spaces.space (p.app _ ⟨k⟩)) ⟶
    liftedHom ptKan (valueObj p k) where
  app d := ↾fun x => ⟨pointSimplex (Z := ptKan.obj) (X := (valueObj p k).obj) x.down⟩
  naturality d d' θ := by
    ext x
    exact ULift.ext _ _ (pointSimplex_map (Z := ptKan.obj) (X := (valueObj p k).obj) θ x.down).symm

/-- The points of the element of a simplex of a value are its simplices. -/
theorem sigma_stagePoint_ofValue
    (s : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u})))
    {d : SimplexCategoryᵒᵖ} (x : (kanForget.obj (s.obj ⟨⟨0⟩⟩)).obj d)
    {σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}))}
    (hσ : σ = (SimplicialThickening.functor
      (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _ : d.unop ⟶ ⦋0⦌).toOrderHom.uliftMap).comp SSet s)
    (c : ElementCone kanForget σ) (hc : HEq c (ElementCone.ofValue (F := kanForget) s x))
    (t : ULift.{u} (Fin (d.unop.len + 1)) →o Fin 2) {a b : ULift.{u} (Fin (d.unop.len + 1))}
    (ha : t a = 0) {d' : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d') :
    (⟨ptKan, σ.obj ⟨b⟩, stagePoint c t ha w⟩ :
      Σ X Y : ObjectProperty.FullSubcategory (KanComplex : ObjectProperty SSet.{u}),
        (sHom X Y).obj d') =
      ⟨ptKan, s.obj ⟨⟨0⟩⟩, pointSimplex (Z := ptKan.obj) ((kanForget.obj (s.obj ⟨⟨0⟩⟩)).map
        (ElementCone.indexMap (m := d') (lastStages t ha w ⋙ Stage.startMap)).op x)⟩ := by
  subst hσ
  obtain rfl := eq_of_heq hc
  rfl

/-- On a value the family consists of the simplices of the value as maps from the point. -/
theorem inclusion_pointFamily :
    SSet.uliftFunctor.{u + 1, u}.map (spaceElements.inclusion p k) ▷ Δ[1] ≫ pointFamily p =
      bottomFamily (valuePoints p k) := by
  refine (BottomAction.nerveMap_eq _ _ _ (fun d x hx => ?_) (fun d x hx => ?_) ?_).symm
  · exact pointFamily_app_of_zero p _ hx
  · refine Eq.trans ?_ (pointFamily_app_of_one p _ hx).symm
    refine Eq.trans ?_ (NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩).symm
    exact congrArg (infinityCategoryOfSpaces.map (d.unop.const ⦋0⦌ 0).op)
      (CoherentNerve.eq_vertexOf_obj (p.app _ ⟨k⟩)).symm
  · intro d x a b ha hb d' w
    refine (sigma_sComp_leg (L := SSet.uliftFunctor.{u + 1, u}.obj (Spaces.space (p.app _ ⟨k⟩)))
      x a b ha hb w _).trans ?_
    refine Eq.trans ?_ ((functor_sigma _ (thr (snd _ _) x) a b ((thr _ x).monotone
      (SimplicialThickening.Path.le ((w : ComposableArrows _ _).obj 0))) w).trans
        ((BottomTransfer.self ptKan).sigma_bottomApp_zero_one ha hb _ _ _)).symm
    refine Eq.trans ?_ (sigma_stagePoint_ofValue (p.app _ ⟨k⟩) x.1.down
      (NatTrans.naturality_apply p (d.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op ⟨k⟩) _ (eqRec_heq _ _)
        (thr (snd _ _) x) ha w).symm
    rfl

/-- A map to the mapping space out of the point whose family consists of the simplices of a value is
a weak equivalence. -/
theorem isWeakEquivalence_of_family {s z : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (hs : CoherentNerve.vertexOf ptKan = s) (hz : CoherentNerve.vertexOf (valueObj p k) = z)
    (θ : SSet.uliftFunctor.{u + 1, u}.obj (Spaces.space (p.app _ ⟨k⟩)) ⟶
      SSet.mapSpace infinityCategoryOfSpaces.{u} s z)
    (hθ : MapSpace.family θ = bottomFamily (valuePoints p k)) : HigherCat.IsWeakEquivalence θ := by
  subst hs hz
  have := KanNerveConstColimit.kanComplex_sHom.{u}
  have : ∀ c, Unique (ptKan.{u}.obj.obj c) := fun _ => SSet.stdSimplex.objEquiv.unique
  have : IsIso (valuePoints p k) := (NatTrans.isIso_iff_isIso_app _).2 fun d =>
    (isIso_iff_bijective _).2 ⟨fun x y h => ULift.ext _ _
      ((pointValue_pointSimplex (Z := ptKan.obj) _).symm.trans
        ((congrArg (fun w => pointValue w.down) h).trans (pointValue_pointSimplex _))),
      fun w => ⟨⟨pointValue w.down⟩, ULift.ext _ _ (pointSimplex_pointValue w.down)⟩⟩
  obtain rfl : θ = valuePoints p k ≫ FurtherTheory.AnimatedEquivalence.mappingUnit _ _ :=
    MapSpace.hom_ext_family
      (hθ.trans (FurtherTheory.AnimatedEquivalence.family_mappingUnit _).symm)
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (FurtherTheory.AnimatedEquivalence.isWeakEquivalence_mappingUnit _ _)

/-- A left fibration lifts to a left fibration in a larger universe. -/
theorem leftFibrations_uliftFunctor_map {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SSet.leftFibrations f) :
    SSet.leftFibrations (SSet.uliftFunctor.{v, u}.map f) := by
  rintro _ _ _ ⟨i, hi⟩
  rename_i n
  suffices h : HasLiftingProperty (SSet.uliftFunctor.{v, u}.map Λ[n + 1, i].ι)
      (SSet.uliftFunctor.{v, u}.map f) from
    HasLiftingProperty.of_arrow_iso_left (SSet.Ulift.hornArrowIso.{v} i) _
  have := hf _ ⟨i, hi⟩
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.Ulift.fullyFaithful.{v}.map_surjective a
  obtain ⟨b, rfl⟩ := SSet.Ulift.fullyFaithful.{v}.map_surjective b
  have sq' : CommSq a Λ[n + 1, i].ι f b := ⟨SSet.Ulift.fullyFaithful.{v}.map_injective (by
    simpa only [Functor.map_comp] using sq.w)⟩
  exact ⟨⟨⟨SSet.uliftFunctor.{v, u}.map sq'.lift, by rw [← Functor.map_comp, sq'.fac_left],
    by rw [← Functor.map_comp, sq'.fac_right]⟩⟩⟩

/-- The comparison map from a value to the fibre is an equivalence. -/
theorem exists_isEquivalence_inclusion :
    ∃ φ : Spaces.space (p.app _ ⟨k⟩) ⟶ (fibre (spaceElements.proj p) k : SSet.{u}),
      φ ≫ (fibre (spaceElements.proj p) k).ι = spaceElements.inclusion p k ∧ IsEquivalence φ := by
  have hp := leftFibrations_spaceElementsProj p
  have := hp.innerFibration
  have := innerFibration_catElementsProj (p ≫ spacesToCat)
  have he : IsEquivalenceOver (catElements.proj (p ≫ spacesToCat)) (spaceElements.proj p)
      (spaceElementsIso p).inv := by
    simpa only [Category.comp_id] using (isClassifyingEquivalence_of_spaces
      ⟨hp, CatTransfer.isEquivalenceOver_refl (spaceElements.proj p)⟩).2
  refine ⟨elements.fibreInclusion CatObj.forget (p ≫ spacesToCat) k ≫ fibreMap _ he.1 k, ?_,
    (isEquivalence_fibreInclusion (p ≫ spacesToCat) k).comp (he.isEquivalence_fibreMap k)⟩
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Straightening.fibreMap_ι _ he.1 k)).trans
    (Category.assoc _ _ _).symm)).trans (catElements_inclusion_spaceElementsIso_inv k)

open InfinityFoundations in
/-- The elements of a diagram of spaces map to the base change of the spaces under the point: an
element of a value goes to the arrow from the point to this value. -/
def comparison : SSet.uliftFunctor.{u + 1, u}.obj (spaceElements p) ⟶ classifiedFibration p :=
  pullback.lift _ (altSliceUnder.mk (pointFamily p) (ι₀_pointFamily p))
    ((ι₁_pointFamily p).symm.trans (altSliceUnder.mk_forget _ (ι₀_pointFamily p)).symm)

open InfinityFoundations in
/-- The comparison of the elements with the base change is an equivalence over the base. -/
theorem isEquivalenceOver_comparison :
    IsEquivalenceOver (SSet.uliftFunctor.{u + 1, u}.map (spaceElements.proj p))
      (classifiedFibration.proj p) (comparison p) := by
  have : Quasicategory kanComplexNerve.{u} := quasicategory_infinityCategoryOfSpaces
  let L := SSet.uliftFunctor.{u + 1, u}
  let π : altSliceUnder kanComplexNerve.point.{u} ⟶ kanComplexNerve.{u} := pointedSpacesProjection
  let q : classifiedFibration p ⟶ L.obj B := classifiedFibration.proj p
  have hχ : comparison p ≫ q = L.map (spaceElements.proj p) := pullback.lift_fst _ _ _
  refine (leftFibrations_uliftFunctor_map
    (leftFibrations_spaceElementsProj p)).isEquivalenceOver_of_fibrewise
      (InfinityFoundations.leftFibrations_classifiedFibration_proj p) _ hχ fun b => ?_
  obtain ⟨k⟩ := b
  let s : Δ[0] ⟶ L.obj B := SSet.const ⟨k⟩
  let m : pullback (L.map (spaceElements.proj p)) s ⟶ pullback q s :=
    pullback.map _ _ _ _ (comparison p) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hχ.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  change HigherCat.IsWeakEquivalence m
  -- the fibre of the spaces under the point
  let r : classifiedFibration p ⟶ altSliceUnder kanComplexNerve.point.{u} := pullback.snd p π
  let i : pullback q s ⟶ altSliceUnder kanComplexNerve.point.{u} := pullback.fst q s ≫ r
  have hs : s ≫ p = SSet.const (p.app _ ⟨k⟩) := SSet.const_comp _ _
  have sq₂ : IsPullback i (pullback.snd q s) π (SSet.const (p.app _ ⟨k⟩)) :=
    hs ▸ (IsPullback.of_hasPullback q s).paste_horiz (IsPullback.of_hasPullback p π).flip
  obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq i
  obtain ⟨θ, hθ, hθG⟩ := altSliceUnder.exists_isIso_fibre sq₂ G hG₀ hG
  -- the fibre of the elements
  obtain ⟨φ, hφ, hφe⟩ := exists_isEquivalence_inclusion p k
  have sq₁ : IsPullback (L.map (fibre (spaceElements.proj p) k).ι)
      (stdSimplex.isTerminalObj₀.from _) (L.map (spaceElements.proj p)) s :=
    ((isPullback_fibre (spaceElements.proj p) k).map SSet.uliftFunctor.{u + 1, u}).of_iso
      (Iso.refl _) (Iso.refl _) (SSet.Ulift.simplexIso ⦋0⦌) (Iso.refl _) (by simp [L])
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [L])
      ((Category.comp_id _).trans (SSet.comp_const _ _).symm)
  let ψ := L.map φ ≫ sq₁.isoPullback.hom
  have hψ : HigherCat.IsWeakEquivalence ψ :=
    (SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map hφe.isWeakEquivalence).comp
      (HigherCat.isWeakEquivalence_of_isIso _)
  have hψi : (ψ ≫ m) ≫ i = L.map (spaceElements.inclusion p k) ≫
      altSliceUnder.mk (pointFamily p) (ι₀_pointFamily p) := by
    have h₁ : m ≫ pullback.fst q s = pullback.fst _ _ ≫ comparison p := pullback.lift_fst _ _ _
    have h₂ : comparison p ≫ r = altSliceUnder.mk (pointFamily p) (ι₀_pointFamily p) :=
      pullback.lift_snd _ _ _
    rw [← hφ, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, reassoc_of% h₁, h₂,
      sq₁.isoPullback_hom_fst_assoc]
  have hfam : MapSpace.family (ψ ≫ m ≫ θ) = bottomFamily (valuePoints p k) := by
    rw [← inclusion_pointFamily, ← Category.assoc, MapSpace.family_comp, hθG]
    refine altSliceUnder.mk_injective (x := kanComplexNerve.point) (h := ?_) (h' := ?_) ?_
    · rw [SSet.ι₀_comp_assoc, hG₀, SSet.comp_const]
    · rw [SSet.ι₀_comp_assoc, ι₀_pointFamily, SSet.comp_const]
    · rw [← altSliceUnder.comp_mk _ G hG₀, hG, hψi, altSliceUnder.comp_mk]
  have key : HigherCat.IsWeakEquivalence (ψ ≫ m ≫ θ) :=
    isWeakEquivalence_of_family p k (CoherentNerve.eq_vertexOf_obj _).symm
      (CoherentNerve.eq_vertexOf_obj _).symm _ hfam
  exact (HigherCat.isWeakEquivalence_of_isIso θ).of_comp_right (hψ.of_comp_left key)

/-- **The elements of a diagram of spaces are classified by it**: they are the base change along the
diagram of the spaces under the point. -/
theorem isClassifiedBySpaces_proj : InfinityFoundations.IsClassifiedBySpaces
    (SSet.uliftFunctor.{u + 1, u}.map (spaceElements.proj p)) p :=
  ⟨leftFibrations_uliftFunctor_map (leftFibrations_spaceElementsProj p), comparison p,
    isEquivalenceOver_comparison p⟩

end InfinityCat.SpaceElements
