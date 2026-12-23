import Canon.Lemmas.InfinityCat.CartesianSquareReplace
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.RelativeNerveReindex
import Canon.Lemmas.InfinityCat.SpanDiagram.Sections
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Sections over diagrams of correspondences as a functor of the simplex

Restriction along a simplex operator sends marked sections over a diagram of correspondences to
marked sections over the restricted diagram, strictly functorially.  So the sections form a
functor on the simplices of the simplicial set of admissible diagrams, with quasicategories as
values, which sends the operators that fix the first vertex to equivalences.

## Main definitions and results

* `InfinityCat.spanDiagrams.sectionsFunctor`: the functor.
* `InfinityCat.spanDiagrams.isEquivalence_sectionsFunctor_map`: it inverts the operators that
  fix first vertices.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat.Monadicity

noncomputable section

namespace InfinityCat

namespace RelativeNerve

open Export (relativeNerve)

variable {I J L : Type u} [SmallCategory I] [SmallCategory J] [SmallCategory L] (π : I ⥤ J)
  (ρ : J ⥤ L) (F : L ⥤ SSet.{u})

/-- Reindexing along a composite is the composite of the reindexings. -/
theorem reindex_comp :
    reindex (π ⋙ ρ) F = reindex π (ρ ⋙ F) ≫ reindex ρ F := by
  let p := Export.relativeNerve.proj (π ⋙ ρ ⋙ F)
  have h₁ : reindex π (ρ ⋙ F) ≫ Export.relativeNerve.proj (ρ ⋙ F) = p ≫ nerveMap π :=
    reindex_proj π (ρ ⋙ F)
  have h₂ : (reindex π (ρ ⋙ F) ≫ reindex ρ F) ≫ Export.relativeNerve.proj F =
      (p ≫ nerveMap π) ≫ nerveMap ρ := by
    rw [Category.assoc, reindex_proj, reassoc_of% h₁, Category.assoc]
  refine Monadicity.hom_ext (b := (p ≫ nerveMap π) ≫ nerveMap ρ)
    ((reindex_proj (π ⋙ ρ) F).trans rfl) h₂ fun k a => ?_
  refine Eq.trans ?_ (ofHom_comp_reindex ρ F (reindex π (ρ ⋙ F)) h₁ h₂ k a).symm
  refine Eq.trans ?_ (congrArg (fun φ : Family _ (ρ ⋙ F) => φ.val k a)
    (Family.ofHom_toHom _)).symm
  exact congrArg (fun φ : Family _ F => φ.val k a) (Family.ofHom_toHom _)

/-- Reindexing along the identity is the identity. -/
theorem reindex_id : reindex (𝟭 L) F = 𝟙 _ := by
  refine Monadicity.hom_ext (b := Export.relativeNerve.proj F)
    ((reindex_proj (𝟭 L) F).trans (Category.comp_id _)) (Category.id_comp _) fun k a => ?_
  exact congrArg (fun φ : Family _ F => φ.val k a) (Family.ofHom_toHom _)

/-- Reindexing moves included values. -/
theorem valueIncl_reindex (X : I) (G : J ⥤ SSet.{u}) :
    valueIncl (π ⋙ G) X ≫ reindex π G = valueIncl G (π.obj X) := by
  have h : (valueIncl (π ⋙ G) X ≫ reindex π G) ≫ Export.relativeNerve.proj G =
      SSet.const (objVertex X) ≫ nerveMap π := by
    rw [Category.assoc, reindex_proj, reassoc_of% (valueIncl_proj (F := π ⋙ G) X)]
  have hv : SSet.const (objVertex X) ≫ nerveMap π =
      (SSet.const (objVertex (π.obj X)) : G.obj (π.obj X) ⟶ nerve J) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  refine Monadicity.hom_ext (b := SSet.const (objVertex X) ≫ nerveMap π) h
    ((valueIncl_proj (π.obj X)).trans hv.symm) fun k a => ?_
  refine (ofHom_comp_reindex π G (valueIncl (π ⋙ G) X) (valueIncl_proj X) h k a).trans ?_
  refine (congrArg (fun φ : Family _ (π ⋙ G) => φ.val k a)
    (constFamily (π ⋙ G) X).ofHom_toHom).trans ?_
  refine Eq.trans ?_ (Family.ofHom_congr (valueIncl G (π.obj X)) (valueIncl_proj (π.obj X))
    ((valueIncl_proj (π.obj X)).trans hv.symm) k a).symm
  refine Eq.trans ?_ (congrArg ((G.map (eqToHom _)).app (op k))
    (congrArg (fun φ : Family _ G => φ.val k a) (constFamily G (π.obj X)).ofHom_toHom)).symm
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (π.obj X)) _) a).symm

end RelativeNerve

namespace SpanShape

open Export (relativeNerve)

variable {O : Type (u + 1)} [Category.{u} O] {F : O ⥤ SSet.{u}} {l m n : SimplexCategory}
  {D : SpanShape.{u} n.len ⥤ O}

/-- The map of the values of a restricted diagram to the values of the diagram. -/
def reindexTo (π : SpanShape.{u} m.len ⥤ SpanShape.{u} n.len) (D : SpanShape.{u} n.len ⥤ O)
    {D' : SpanShape.{u} m.len ⥤ O} (h : π ⋙ D = D') :
    relativeNerve (D' ⋙ F) ⟶ relativeNerve (D ⋙ F) :=
  eqToHom (by subst h; rfl) ≫ RelativeNerve.reindex π (D ⋙ F)

/-- The values of a restricted diagram are the base change. -/
theorem isPullback_reindexTo (π : SpanShape.{u} m.len ⥤ SpanShape.{u} n.len)
    {D' : SpanShape.{u} m.len ⥤ O} (h : π ⋙ D = D') :
    IsPullback (reindexTo π D h) (valueProj F D') (valueProj F D) (nerveMap π) := by
  subst h
  rw [reindexTo, eqToHom_refl, Category.id_comp]
  exact RelativeNerve.isPullback_reindex π (D ⋙ F)

variable (θ : m ⟶ n) {D' : SpanShape.{u} m.len ⥤ O} (h : map θ ⋙ D = D')

variable (F) in
/-- The family of the sections over a diagram, over the restricted diagram. -/
def restrictFamily : nerve (SpanShape.{u} m.len) ⊗ (sections F D : SSet.{u}) ⟶
    relativeNerve (D' ⋙ F) :=
  (isPullback_reindexTo (map θ) h).lift
    (nerveMap (map θ) ▷ _ ≫ MonoidalClosed.uncurry (sections F D).ι) (fst _ _) (by
      have e := uncurry_proj (𝟙 (sections F D : SSet.{u}))
      rw [Category.id_comp] at e
      rw [Category.assoc, e, whiskerRight_fst])

/-- The restricted family is marked. -/
theorem isMarked_restrictFamily (a : (sections F D : SSet.{u}) _⦋0⦌) :
    IsMarked F D' (lift (𝟙 _) (const a) ≫ restrictFamily F θ h) := by
  intro x y hxy
  have hm := isMarked_uncurry (𝟙 (sections F D : SSet.{u})) a ((map θ).map (homOfLE hxy)).le
  rw [Category.id_comp] at hm
  have hsq := isPullback_reindexTo (F := F) (map θ) h
  have hval : (reindexTo (map θ) D h).app (op ⦋1⦌) ((lift (𝟙 _) (const a) ≫ restrictFamily F θ
      h).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (homOfLE hxy))) =
      (lift (𝟙 _) (const a) ≫ MonoidalClosed.uncurry (sections F D).ι).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfLE ((map θ).map (homOfLE hxy)).le)) := by
    have e : (lift (𝟙 _) (const a) ≫ restrictFamily F θ h) ≫ reindexTo (map θ) D h =
        nerveMap (map θ) ≫ lift (𝟙 _) (const a) ≫ MonoidalClosed.uncurry (sections F D).ι := by
      rw [Category.assoc, restrictFamily, IsPullback.lift_fst, ← Category.assoc, lift_whiskerRight,
        Category.id_comp]
      simp only [comp_lift_assoc, Category.comp_id, comp_const]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
      (ComposableArrows.mk₁ (homOfLE hxy))).trans ?_
    exact congrArg (ConcreteCategory.hom ((lift (𝟙 _) (const a) ≫
      MonoidalClosed.uncurry (sections F D).ι).app _)) (nerve_ext_of_thin fun i => by
        fin_cases i <;> rfl)
  exact ⟨fun e => IsCartesianEdge.of_isPullback hsq (hval ▸ hm.1 (congrArg θ.toOrderHom e)),
    fun e => IsCoCartesianEdge.of_isPullback hsq (hval ▸ hm.2 (congrArg θ.toOrderHom e))⟩

variable (F) in
/-- Restriction of sections along a simplex operator. -/
def restrictSections : (sections F D : SSet.{u}) ⟶ (sections F D' : SSet.{u}) :=
  (exists_hom_sections (restrictFamily F θ h) (by rw [restrictFamily, IsPullback.lift_snd])
    (isMarked_restrictFamily θ h)).choose

/-- The family of the restricted sections. -/
theorem uncurry_restrictSections :
    MonoidalClosed.uncurry (restrictSections F θ h ≫ (sections F D').ι) ≫
        reindexTo (map θ) D h =
      nerveMap (map θ) ▷ _ ≫ MonoidalClosed.uncurry (sections F D).ι := by
  rw [restrictSections, (exists_hom_sections (restrictFamily F θ h) (by rw [restrictFamily,
      IsPullback.lift_snd])
    (isMarked_restrictFamily θ h)).choose_spec,
    restrictFamily, IsPullback.lift_fst]

/-- A map to the sections over the restricted diagram is determined by its family in the values
of the diagram. -/
theorem sections_hom_ext {K : SSet.{u}} (π : SpanShape.{u} m.len ⥤ SpanShape.{u} n.len)
    {D' : SpanShape.{u} m.len ⥤ O} (h : π ⋙ D = D') {r r' : K ⟶ (sections F D' : SSet.{u})}
    (e : MonoidalClosed.uncurry (r ≫ (sections F D').ι) ≫ reindexTo π D h =
      MonoidalClosed.uncurry (r' ≫ (sections F D').ι) ≫ reindexTo π D h) : r = r' := by
  rw [← cancel_mono (sections F D').ι]
  refine MonoidalClosed.uncurry_injective ((isPullback_reindexTo π h).hom_ext e ?_)
  rw [uncurry_proj, uncurry_proj]

/-- Restriction along the identity. -/
theorem restrictSections_id (h : map (𝟙 n) ⋙ D = D) : restrictSections F (𝟙 n) h = 𝟙 _ := by
  refine sections_hom_ext (map (𝟙 n)) h ?_
  have hr : reindexTo (F := F) (map (𝟙 n)) D h = 𝟙 _ := by
    exact (Category.id_comp _).trans (RelativeNerve.reindex_id (D ⋙ F))
  rw [uncurry_restrictSections, hr, Category.comp_id, Category.id_comp,
    show nerveMap (map (𝟙 n)) = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp]

/-- Restrictions compose. -/
theorem restrictSections_comp (ψ : l ⟶ m) {D'' : SpanShape.{u} l.len ⥤ O}
    (h' : map ψ ⋙ D' = D'') (h'' : map (ψ ≫ θ) ⋙ D = D'') :
    restrictSections F (ψ ≫ θ) h'' = restrictSections F θ h ≫ restrictSections F ψ h' := by
  refine sections_hom_ext (map (ψ ≫ θ)) h'' ?_
  have hr : reindexTo (F := F) (map (ψ ≫ θ)) D h'' =
      reindexTo (map ψ) D' h' ≫ reindexTo (map θ) D h := by
    subst h h'
    refine ((Category.id_comp _).trans (RelativeNerve.reindex_comp (map ψ) (map θ) (D ⋙
        F))).trans ?_
    exact congrArg₂ (· ≫ ·) (Category.id_comp _).symm (Category.id_comp _).symm
  rw [uncurry_restrictSections, hr, Category.assoc, MonoidalClosed.uncurry_natural_left,
    Category.assoc, reassoc_of% (uncurry_restrictSections (F := F) ψ h'),
    whisker_exchange_assoc, ← Category.assoc _ _ (reindexTo (map θ) D h),
    ← MonoidalClosed.uncurry_natural_left, uncurry_restrictSections, ← comp_whiskerRight_assoc]
  rfl

/-- The value at the first point of a restriction that fixes it. -/
theorem restrictSections_evaluation (h₀ : θ.toOrderHom 0 = 0) :
    ∃ e : D.obj firstPoint = D'.obj firstPoint,
      restrictSections F θ h ≫ evaluation F D' = evaluation F D ≫ F.map (eqToHom e) := by
  subst h
  have hp : (map θ).obj (firstPoint : SpanShape.{u} m.len) = firstPoint := SpanShape.ext h₀ h₀
  refine ⟨congrArg D.obj hp.symm, ?_⟩
  have : Mono (valueIncl (D ⋙ F) ((map θ).obj firstPoint)) := by
    obtain ⟨Φ, hΦ⟩ := RelativeNerve.exists_fibreIso (D ⋙ F)
      ((map θ).obj (firstPoint : SpanShape.{u} m.len))
    rw [← hΦ]
    infer_instance
  have hcast : ∀ (x : SpanShape.{u} n.len) (hx : x = firstPoint),
      F.map (eqToHom (congrArg D.obj hx.symm)) ≫ valueIncl (D ⋙ F) x =
        valueIncl (D ⋙ F) firstPoint := by
    rintro _ rfl
    rw [eqToHom_refl, F.map_id]
    exact Category.id_comp _
  rw [← cancel_mono (valueIncl (D ⋙ F) ((map θ).obj firstPoint)), Category.assoc, Category.assoc]
  refine Eq.trans ?_ (congrArg (evaluation F D ≫ ·) (hcast _ hp)).symm
  rw [← RelativeNerve.valueIncl_reindex (map θ) firstPoint (D ⋙ F)]
  refine (congrArg (restrictSections F θ rfl ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ RelativeNerve.reindex (map θ) (D ⋙ F))
      (evaluation_valueIncl (F := F) (D := map θ ⋙ D))))).trans ?_
  have hr : RelativeNerve.reindex (map θ) (D ⋙ F) = reindexTo (map θ) D rfl := by
    rw [reindexTo, eqToHom_refl, Category.id_comp]
  rw [hr, Category.assoc, comp_lift_const_assoc,
    ← Category.assoc _ _ (reindexTo (map θ) D rfl), ← MonoidalClosed.uncurry_natural_left,
    uncurry_restrictSections, evaluation_valueIncl, lift_whiskerRight_assoc]
  refine congrArg (fun z => lift z _ ≫ _) ((SSet.const_comp _ _).trans (congrArg SSet.const ?_))
  exact ComposableArrows.ext₀ hp

end SpanShape

namespace spanDiagrams

variable {O : Type (u + 1)} [Category.{u} O] (F : O ⥤ SSet.{u})

/-- The marked sections, as a functor of the admissible diagram. -/
def sectionsFunctor : (spanDiagrams F).Elements ⥤ SSet.{u} where
  obj x := SpanShape.sections F x.2.1
  map f := SpanShape.restrictSections F f.1.unop (congrArg Subtype.val f.2)
  map_id _ := SpanShape.restrictSections_id _
  map_comp f g := SpanShape.restrictSections_comp f.1.unop (congrArg Subtype.val f.2) g.1.unop
    (congrArg Subtype.val g.2) _

variable {F} (hF : ∀ X, Quasicategory (F.obj X))
include hF

/-- The sections over an admissible diagram form a quasicategory. -/
theorem quasicategory_sectionsFunctor (x : (spanDiagrams F).Elements) :
    Quasicategory ((sectionsFunctor F).obj x) := by
  have := hF (x.2.1.obj SpanShape.firstPoint)
  exact quasicategory_of_rlp (SpanShape.evaluation_rlp hF x.2.2)

/-- Evaluation at the first point is an equivalence. -/
theorem isEquivalence_evaluation (x : (spanDiagrams F).Elements) :
    IsEquivalence (SpanShape.evaluation F x.2.1) := by
  have := hF (x.2.1.obj SpanShape.firstPoint)
  have : Quasicategory (SpanShape.sections F x.2.1 : SSet.{u}) :=
    quasicategory_sectionsFunctor hF x
  exact isEquivalence_of_trivialFibration _ fun k =>
    SpanShape.evaluation_rlp hF x.2.2 _ (MorphismProperty.monomorphisms.infer_property _)

/-- **The operators that fix first vertices go to equivalences.** -/
theorem isEquivalence_sectionsFunctor_map {x y : (spanDiagrams F).Elements} (f : x ⟶ y)
    (hf : f.1.unop.toOrderHom 0 = 0) : IsEquivalence ((sectionsFunctor F).map f) := by
  obtain ⟨e, he⟩ := SpanShape.restrictSections_evaluation (F := F) f.1.unop
    (congrArg Subtype.val f.2) hf
  have hev := isEquivalence_evaluation hF x
  have hcomp : IsEquivalence ((sectionsFunctor F).map f ≫ SpanShape.evaluation F y.2.1) := by
    change IsEquivalence (SpanShape.restrictSections F _ _ ≫ _)
    rw [he]
    exact hev.comp (@isEquivalence_of_isIso _ _ (F.map (eqToHom e)) inferInstance (hF _))
  exact (isEquivalence_evaluation hF y).of_comp_right hcomp

end spanDiagrams

end InfinityCat
