import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SectionsFunctor.Basic
import Canon.Lemmas.InfinityCat.SectionsFunctor.Families

/-!
# CoCartesian sections over left fibrations are a right adjoint

For a coCartesian fibration `q : X ⟶ S ⊗ T` and a vertex `v` of `T`, the coCartesian sections
over the left fibrations of `S` at `v` are, as a simplicial functor of the left fibration, right
adjoint to the marked families: both triangle equalities hold strictly, with unit and counit the
evaluations.  So this functor preserves small limits.

## Main results

* `InfinityCat.SectionsFunctor.leftFibrationSections`: the functor.
* `InfinityCat.SectionsFunctor.preservesSmallLimits_mapOfEnriched`: it preserves small limits.
-/

universe w' w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory (sHom)
open CoherentNerve (IsNatural)

noncomputable section

namespace InfinityCat.SectionsFunctor

variable {S T X : SSet.{w}} [Quasicategory (S ⊗ T)] {q : X ⟶ S ⊗ T}
  (hq : IsCoCartesianFibration q) (v : T _⦋0⦌)

variable (S) in
/-- The total space of a left fibration, as a simplicial functor. -/
abbrev leftForget : EnrichedFunctor SSet.{w} (LFib S) SSet.{w} where
  obj Y := Y.obj.left
  map Y Z := (overSHomFibre Y.obj Z.obj).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The map of the total space to the base, with the parameters. -/
abbrev overBase (T : SSet.{w}) (Y : LFib S) : Y.obj.left ⊗ T ⟶ S ⊗ T :=
  Y.obj.hom ▷ T

omit [Quasicategory (S ⊗ T)] in
theorem isInvariant_overBase : IsInvariant (leftForget S) (overBase T) :=
  fun _ _ _ σ m f z _ => Prod.ext (ConcreteCategory.congr_hom (σ.2 m f) z :) rfl

instance (Y Z : LFib S) : KanComplex (sHom Y Z) :=
  SSet.kanComplex_overSHom Y.obj Z.obj Z.property

omit [Quasicategory (S ⊗ T)] in
/-- The sections over a left fibration form a quasicategory. -/
theorem quasicategory_sectionsAt (hq : IsCoCartesianFibration q) (v : T _⦋0⦌) (Y : LFib S) :
    Quasicategory (sectionsAt (leftForget S) q (overBase T) v Y : SSet.{w}) := by
  have := innerFibration_familiesProj (g := overBase T Y) hq.1
  exact quasicategory_fibre _ v

/-- CoCartesian sections as a functor of the left fibration. -/
abbrev leftFibrationSections : EnrichedFunctor SSet.{w} (LFib S)ᵒᵖ CatObj.{w} :=
  sectionsFunctor q v isInvariant_overBase (quasicategory_sectionsAt hq v)

/-- The sections over the families of a shape, evaluated at an object of the shape. -/
def familiesEval (C : CatObj.{w}) :
    C.carrier ⟶ (ihom (familiesAt q v C.carrier : SSet.{w})).obj X :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ markedFamiliesMap (𝟙 _))

/-- Evaluation at the objects of a shape gives coCartesian sections over its families. -/
theorem range_unit_le (C : CatObj.{w}) :
    Subcomplex.range (lift (familiesEval v C) (SSet.const v)) ≤
      coCartesianSections q (overBase T (familiesObj v hq C)) := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (q := q)
    (g := overBase T (familiesObj v hq C))
    ((β_ _ _).hom ≫ markedFamiliesMap (𝟙 (familiesAt q v C.carrier : SSet.{w})))
    (SSet.const v : C.carrier ⟶ T)
    (by
      rw [Category.assoc, markedFamiliesMap_comp]
      ext n x <;> rfl)
    (fun e y => isCoCartesianEdge_markedFamiliesMap (𝟙 _) y e)
  have : lift (familiesEval v C) (SSet.const v) = h ≫ (coCartesianSections q _).ι := by
    refine (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [lift_fst, Category.assoc]
      exact MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_curry _).trans h₁.symm)
    · rw [lift_snd, Category.assoc]
      exact h₂.symm
  rw [this]
  rintro d _ ⟨x, rfl⟩
  exact (h.app d x).2

/-- The unit: an object of a shape goes to the evaluation of the families at it. -/
def unitMap (C : CatObj.{w}) :
    C ⟶ (leftFibrationSections hq v).obj ((familiesFunctor v hq).obj C) :=
  show C.carrier ⟶ _ from
    Subcomplex.lift (Subcomplex.lift (lift (familiesEval v C) (SSet.const v))
      (range_unit_le hq v C)) (range_le_fibre _ _ _ rfl)

/-- The sections at a point of a left fibration, evaluated at it. -/
def sectionsEval (Y : LFib S) :
    Y.obj.left ⟶ (ihom (sectionsAt (leftForget S) q (overBase T) v Y : SSet.{w})).obj X :=
  MonoidalClosed.curry ((β_ _ _).hom ≫ MonoidalClosed.uncurry
    ((sectionsAt (leftForget S) q (overBase T) v Y).ι ≫
      (coCartesianSections q (overBase T Y)).ι ≫ fst _ _))

omit [Quasicategory (S ⊗ T)] in
/-- Evaluation at the points of a left fibration gives marked families of its sections. -/
theorem range_counit_le (Y : LFib S) :
    Subcomplex.range (lift (sectionsEval (q := q) v Y) Y.obj.hom) ≤
      familiesAt q v (sectionsAt (leftForget S) q (overBase T) v Y : SSet.{w}) := by
  let P := sectionsAt (leftForget S) q (overBase T) v Y
  obtain ⟨h, h₁, h₂⟩ := exists_hom_markedFamilies (q := q) (χ := baseAt v)
    ((β_ _ _).hom ≫ MonoidalClosed.uncurry
      (P.ι ≫ (coCartesianSections q (overBase T Y)).ι ≫ fst _ _))
    Y.obj.hom
    (by
      rw [Category.assoc, uncurry_coCartesianSections_comp,
        show P.ι ≫ (coCartesianSections q (overBase T Y)).ι ≫ snd _ _ = SSet.const v from
          fibre_ι_comp _ v]
      ext n x <;> rfl)
    (fun t e => isCoCartesianEdge_uncurry_coCartesianSections P.ι e t)
  have : lift (sectionsEval (q := q) v Y) Y.obj.hom = h ≫ (familiesAt q v _).ι := by
    refine (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [lift_fst, Category.assoc, sectionsEval, ← h₁, markedFamiliesMap,
        MonoidalClosed.curry_uncurry]
    · rw [lift_snd, Category.assoc]
      exact h₂.symm
  rw [this]
  rintro d _ ⟨x, rfl⟩
  exact (h.app d x).2

/-- The counit: a point of a left fibration goes to the evaluation of the sections at it. -/
def counitMap (Y : (LFib S)ᵒᵖ) :
    (familiesFunctor v hq).obj ((leftFibrationSections hq v).obj Y) ⟶ Y :=
  Quiver.Hom.op (show Y.unop ⟶ familiesObj v hq ((leftFibrationSections hq v).obj Y) from
    ObjectProperty.homMk (Over.homMk (Subcomplex.lift (lift (sectionsEval (q := q) v Y.unop)
      Y.unop.obj.hom) (range_counit_le v Y.unop)) rfl))

theorem isNatural_unitMap :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{w} CatObj.{w})
      (F₁ := (familiesFunctor v hq).comp SSet (leftFibrationSections hq v)) (unitMap hq v) := by
  intro C D d x
  apply Subtype.ext
  apply Functor.functorHom_ext
  intro m f
  ext c
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))
  apply Functor.functorHom_ext
  intro m' f'
  ext z
  exact congrArg (Functor.HomObj.app z.1.1 m' (𝟙 m'))
    (ConcreteCategory.congr_hom (x.1.naturality f' f) c)

theorem isNatural_counitMap :
    IsNatural (F₀ := (leftFibrationSections hq v).comp SSet (familiesFunctor v hq))
      (F₁ := EnrichedFunctor.id SSet.{w} (LFib S)ᵒᵖ) (counitMap hq v) := by
  intro Y Z d x
  apply Subtype.ext
  apply Functor.functorHom_ext
  intro m f
  ext c
  refine Subtype.ext (Prod.ext ?_ ?_)
  · apply Functor.functorHom_ext
    intro m' f'
    ext z
    exact congrArg (Functor.HomObj.app z.1.1.1 m' (𝟙 m'))
      (ConcreteCategory.congr_hom (x.1.naturality f' f) c).symm
  · exact ConcreteCategory.congr_hom (x.2 m f) c

theorem triangle_left (C : CatObj.{w}) :
    (CoherentNerve.underlying (familiesFunctor v hq)).map (unitMap hq v C) ≫
      counitMap hq v ((familiesFunctor v hq).obj C) = 𝟙 _ := by
  rw [CoherentNerve.underlying_map]
  apply Quiver.Hom.unop_inj
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  ext m c
  refine Subtype.ext (Prod.ext ?_ rfl)
  apply Functor.functorHom_ext
  intro m' f'
  ext z
  refine Eq.trans (b := Functor.HomObj.app c.1.1 m' ((f' ≫ 𝟙 m') ≫ 𝟙 m')
    (C.carrier.map (𝟙 m') z)) rfl ?_
  rw [Category.comp_id, Category.comp_id, CategoryTheory.Functor.map_id]
  rfl

theorem triangle_right (Y : (LFib S)ᵒᵖ) :
    unitMap hq v ((leftFibrationSections hq v).obj Y) ≫
      (CoherentNerve.underlying (leftFibrationSections hq v)).map (counitMap hq v Y) = 𝟙 _ := by
  rw [CoherentNerve.underlying_map]
  apply NatTrans.ext
  funext m
  ext c
  refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
  swap
  · have h := ConcreteCategory.congr_hom (congr_app (fibre_ι_comp (coCartesianSectionsProj q
      (overBase T Y.unop)) v) m) c
    exact h.symm
  apply Functor.functorHom_ext
  intro m' f'
  ext z
  refine Eq.trans (b := Functor.HomObj.app c.1.1.1 m' ((f' ≫ 𝟙 m') ≫ 𝟙 m')
    (Y.unop.obj.left.map (𝟙 m') z)) rfl ?_
  rw [Category.comp_id, Category.comp_id, CategoryTheory.Functor.map_id]
  rfl

/-- **CoCartesian sections over left fibrations preserve small limits.** -/
theorem preservesSmallLimits_mapOfEnriched :
    PreservesSmallLimits.{w'} (CoherentNerve.mapOfEnriched (leftFibrationSections hq v)) := by
  have : ∀ A B : CatObj.{w}, KanComplex (sHom A B) := Straightening.kanComplex_mappingSpace
  have : ∀ Y Z : (LFib S)ᵒᵖ, KanComplex (sHom Y Z) := fun Y Z =>
    inferInstanceAs (KanComplex (sHom Z.unop Y.unop))
  obtain ⟨adj⟩ := CoherentNerve.exists_adjunction (familiesFunctor v hq)
    (leftFibrationSections hq v) (unitMap hq v) (isNatural_unitMap hq v) (counitMap hq v)
    (isNatural_counitMap hq v) (triangle_left hq v) (triangle_right hq v)
  exact adj.preservesSmallLimits

end InfinityCat.SectionsFunctor
