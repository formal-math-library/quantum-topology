/-
The points of a chart generate its de Rham prestack.
-/
import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.RestrictedPoints
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.NerveElementsPullback
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.PointCategory
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Rigidification

/-!
# The points of a chart in its de Rham prestack

The points of finite type of the de Rham prestack of a functor of points with a coordinate are the
nerve of the category of points of the line, up to an equivalence over the discrete algebras. So
left fibrations that are local along the points over algebras of finite type are local along the
points of the line.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.pointsMap`

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.isLocalAlong_pointsMap`
* `DerivedGeometry.DeRhamLine.LinePoint.pointsMap_natural`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] (T : C ⥤ D)
  (F : D ⥤ Type u)

/-- Elements of a composite, as elements. -/
def elementsPre : (T ⋙ F).Elements ⥤ F.Elements where
  obj a := ⟨T.obj a.1, a.2⟩
  map f := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩ (T.map f.1) f.2
  map_id _ := Subtype.ext (T.map_id _)
  map_comp _ _ := Subtype.ext (T.map_comp _ _)

/-- The square of elements of a composite commutes. -/
theorem nerveMap_elementsPre_π :
    nerveMap (elementsPre T F) ≫ nerveMap (CategoryOfElements.π F) =
      nerveMap (CategoryOfElements.π (T ⋙ F)) ≫ nerveMap T :=
  rfl

/-- A chain of elements of a composite is determined by its two chains. -/
theorem chain_elementsPre_ext {n : ℕ} {a b : ComposableArrows (T ⋙ F).Elements n}
    (h₁ : a ⋙ elementsPre T F = b ⋙ elementsPre T F)
    (h₂ : a ⋙ CategoryOfElements.π (T ⋙ F) = b ⋙ CategoryOfElements.π (T ⋙ F)) : a = b := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j g ↦
    (CategoryOfElements.π (T ⋙ F)).map_injective ?_
  · have e₁ := CategoryTheory.Functor.congr_obj h₁ i
    have e₂ := CategoryTheory.Functor.congr_obj h₂ i
    change (⟨T.obj (a.obj i).1, (a.obj i).2⟩ : F.Elements) = ⟨T.obj (b.obj i).1, (b.obj i).2⟩ at e₁
    change (a.obj i).1 = (b.obj i).1 at e₂
    generalize a.obj i = x, b.obj i = y at e₁ e₂
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    obtain rfl : x₁ = y₁ := e₂
    exact congrArg (Sigma.mk x₁) (eq_of_heq (Sigma.mk.inj_iff.1 e₁).2)
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact CategoryTheory.Functor.congr_hom h₂ g

/-- An element moved along an equality of its object. -/
theorem elements_ext_of_eqToHom (x : F.Elements) {d : D} (h : x.1 = d) :
    (⟨d, F.map (eqToHom h) x.2⟩ : F.Elements) = x := by
  subst h
  exact congrArg (Sigma.mk x.1) (by simp)

/-- The map to elements of the composite of a pair gives the chain of elements back. -/
theorem chainOfPair_elementsPre {n : ℕ} (a : ComposableArrows C n)
    (b : ComposableArrows F.Elements n) (h : a ⋙ T = b ⋙ CategoryOfElements.π F) :
    chainOfPair T a b h ⋙ elementsPre T F = b :=
  LanglandsStatement.elements_functor_ext
    (fun i ↦ elements_ext_of_eqToHom F (b.obj i) (Functor.congr_obj h i).symm) h

/-- **Elements of a composite are a pullback.** -/
theorem isPullback_nerveMap_elementsPre :
    IsPullback (nerveMap (elementsPre T F)) (nerveMap (CategoryOfElements.π (T ⋙ F)))
      (nerveMap (CategoryOfElements.π F)) (nerveMap T) := by
  refine ⟨⟨nerveMap_elementsPre_π T F⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ nerveElementsOfPair T s.snd s.fst s.condition.symm) (fun s ↦ ?_) (fun s ↦ ?_)
    fun s m h₁ h₂ ↦ ?_⟩⟩
  · ext n x
    exact chainOfPair_elementsPre T F (s.snd.app n x) (s.fst.app n x)
      (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition.symm n) x)
  · exact nerveElementsOfPair_π T s.snd s.fst s.condition.symm
  · ext n x
    refine chain_elementsPre_ext T F ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) x).trans
        (chainOfPair_elementsPre T F (s.snd.app n x) (s.fst.app n x)
          (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition.symm n) x)).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) x).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          (nerveElementsOfPair_π T s.snd s.fst s.condition.symm) n) x).symm

/-- An isomorphism of functors gives an equivalence of categories of elements. -/
theorem isEquivalence_elementsMap {G G' : D ⥤ Type u} (α : G ⟶ G') [IsIso α] :
    (CategoryOfElements.map α).IsEquivalence where
  faithful := ⟨fun h ↦ Subtype.ext (congrArg (fun g ↦ g.1) h)⟩
  full := ⟨fun {a b} g ↦ ⟨⟨g.1, (isIso_iff_bijective (α.app b.1)).1 inferInstance |>.1
    ((NatTrans.naturality_apply α g.1 a.2).trans g.2)⟩, Subtype.ext rfl⟩⟩
  essSurj := ⟨fun b ↦ by
    obtain ⟨x, hx⟩ := ((isIso_iff_bijective (α.app b.1)).1 inferInstance).2 b.2
    exact ⟨⟨b.1, x⟩, ⟨eqToIso (congrArg (Sigma.mk b.1) hx)⟩⟩⟩

end InfinityCat

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [CommRing k] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)

variable (E) in
/-- The algebra of finite type of a point, among discrete animated algebras. -/
abbrev pointsOver : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (nerveMap (E.ι ⋙ forgetAlg) ≫ animatedAlgebras.ofAlgebraFunctor k)

/-- The points of `E` as elements of `F`. -/
def toElements : E.FullSubcategory ⥤ F.Elements :=
  (toReducedElements hc ⋙ CategoryOfElements.map
      (Functor.whiskerLeft finiteTypeProp.ι (Functor.whiskerRight e.inv F))) ⋙
    elementsPre (finiteTypeProp.ι ⋙ Ψ) F

variable (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)

include hΨ in
/-- Their reduced algebras are those of their algebras. -/
theorem nerveMap_toElements_π :
    nerveMap (toElements hc e) ≫ (ClassicalPrestack.ofFunctor F).pointsProjection =
      (pointsOver E).hom ≫ animatedAlgebras.reducedPiZero k := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  rw [hΨ]
  rfl

include hΨ in
/-- The elements and algebras of the points are points of the de Rham prestack. -/
theorem range_pointsMap_le :
    SSet.Subcomplex.range (lift (nerveMap (toElements hc e)) (pointsOver E).hom) ≤
      fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k) := by
  rintro n _ ⟨a, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (nerveMap_toElements_π hc e hΨ) n) a

/-- **The points of a chart in its de Rham prestack.** -/
def pointsMap : pointsOver E ⟶ (ClassicalPrestack.ofFunctor F).deRham.obj :=
  Over.homMk
    (SSet.Subcomplex.lift (lift (nerveMap (toElements hc e)) (pointsOver E).hom)
      (range_pointsMap_le hc e hΨ))
    ((SSet.Subcomplex.lift_ι_assoc _ _ _).trans (lift_snd _ _))

/-- The element of `F` of a point of its de Rham prestack. -/
abbrev deRhamElement (F : CommAlgCat.{u} k ⥤ Type u) :
    (ClassicalPrestack.ofFunctor F).deRham.obj.left ⟶ nerve F.Elements :=
  (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _

/-- Maps into a de Rham prestack over animated algebras are given by their elements. -/
theorem deRham_hom_ext {P : Over (animatedAlgebras k : SSet.{u + 1})}
    {f g : P ⟶ (ClassicalPrestack.ofFunctor F).deRham.obj}
    (h : f.left ≫ deRhamElement F = g.left ≫ deRhamElement F) : f = g := by
  refine Over.OverMorphism.ext ((cancel_mono (fibreProduct
    (ClassicalPrestack.ofFunctor F).pointsProjection (animatedAlgebras.reducedPiZero k)).ι).1 ?_)
  exact CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
    (((Category.assoc _ _ _).trans (Over.w f)).trans ((Category.assoc _ _ _).trans (Over.w g)).symm)

/-- The elements of the points of `E`. -/
theorem pointsMap_element :
    (pointsMap hc e hΨ).left ≫ deRhamElement F = nerveMap (toElements hc e) :=
  (SSet.Subcomplex.lift_ι_assoc _ (range_pointsMap_le hc e hΨ) _).trans (lift_fst _ _)

/-- A map of functors of points moves the elements of a de Rham prestack. -/
theorem deRhamMap_element {F' : CommAlgCat.{u} k ⥤ Type u} (α : F' ⟶ F) :
    (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α)).hom.left ≫ deRhamElement F =
      deRhamElement F' ≫ nerveMap (CategoryOfElements.map α) :=
  (SSet.Subcomplex.lift_ι_assoc _
      (ClassicalPrestack.range_deRhamMap_le (ClassicalPrestack.ofFunctorMap α)) _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans
      (Category.assoc _ _ _).symm))

/-- **Locality.** A left fibration that is local along the points over algebras of finite type is
local along the points of the chart. -/
theorem isLocalAlong_pointsMap {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom)
    (h : let i := nerveMap finiteTypeProp.ι ≫ animatedAlgebras.ofAlgebraFunctor k
      let N := (ClassicalPrestack.ofFunctor F).deRham
      SSet.IsLocalAlong (Over.homMk (Prestack.restrictedPoints.point N i)
          (Prestack.restrictedPoints.point_proj N i) :
        Over.mk (Prestack.restrictedPoints.base N i ≫ i) ⟶ N.obj) W) :
    SSet.IsLocalAlong (pointsMap hc e hΨ) W := by
  have := animatedAlgebras.quasicategory k
  let i := nerveMap finiteTypeProp.ι ≫ animatedAlgebras.ofAlgebraFunctor k
  let N := (ClassicalPrestack.ofFunctor F).deRham
  let T := finiteTypeProp.ι ⋙ Ψ
  have hi : i ≫ animatedAlgebras.reducedPiZero k = nerveMap T := by
    rw [Category.assoc, hΨ]
    rfl
  have sq := (isPullback_fibreProduct N.proj i).flip.paste_vert
    (isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.reducedPiZero k)).flip
  rw [hi] at sq
  let j := (isPullback_nerveMap_elementsPre T F).flip.isoIsPullback _ _ sq
  let L := toReducedElements hc ⋙ CategoryOfElements.map
    (Functor.whiskerLeft finiteTypeProp.ι (Functor.whiskerRight e.inv F))
  let φ : pointsOver E ⟶ Over.mk (Prestack.restrictedPoints.base N i ≫ i) :=
    Over.homMk (nerveMap L ≫ j.hom) (by
      refine (Category.assoc _ _ _).trans ((congrArg (nerveMap L ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ i)
          (IsPullback.isoIsPullback_hom_fst _ _ _ _)))).trans ?_)
      rfl)
  have hφ : InfinityCat.IsEquivalence φ.left := by
    have : (CategoryOfElements.map (Functor.whiskerLeft finiteTypeProp.ι
        (Functor.whiskerRight e.inv F))).IsEquivalence := isEquivalence_elementsMap _
    have : L.IsEquivalence := inferInstance
    have h' := InfinityCat.IsEquivalence.iso_comp_iso
      (CoherentNerve.isEquivalence_nerveMap L.asEquivalence) (Iso.refl _) j
    rw [Iso.refl_hom, Category.id_comp] at h'
    exact h'
  have hu : pointsMap hc e hΨ = φ ≫ (Over.homMk (Prestack.restrictedPoints.point N i)
      (Prestack.restrictedPoints.point_proj N i) :
        Over.mk (Prestack.restrictedPoints.base N i ≫ i) ⟶ N.obj) := by
    refine deRham_hom_ext ((pointsMap_element hc e hΨ).trans ?_)
    refine ((show nerveMap (toElements hc e) = nerveMap L ≫ nerveMap (elementsPre T F) from rfl).trans
      ((congrArg (nerveMap L ≫ ·) (IsPullback.isoIsPullback_hom_snd _ _
        (isPullback_nerveMap_elementsPre T F).flip sq).symm).trans ?_))
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  rw [hu]
  exact SSet.IsLocalAlong.comp (SSet.isLocalAlong_of_isEquivalence φ hφ hW) h

omit hΨ in
/-- A functor that keeps the algebras is a map over animated algebras. -/
theorem nerveMap_comp_pointsOver {E' : ObjectProperty (LinePoint k)}
    {J : E'.FullSubcategory ⥤ E.FullSubcategory}
    (hJ : J ⋙ E.ι ⋙ forgetAlg = E'.ι ⋙ forgetAlg) :
    nerveMap J ≫ (pointsOver E).hom = (pointsOver E').hom := by
  have hm : nerveMap J ≫ nerveMap (E.ι ⋙ forgetAlg) = nerveMap (E'.ι ⋙ forgetAlg) := by
    rw [← hJ]
    rfl
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) hm)

/-- **Naturality in the chart.** -/
theorem pointsMap_natural {E' : ObjectProperty (LinePoint k)} {F' : CommAlgCat.{u} k ⥤ Type u}
    {c' : ∀ R : CommAlgCat.{u} k, F'.obj R → R} (hc' : IsReducedCoordinate E' F' c')
    (α : F' ⟶ F) (J : E'.FullSubcategory ⥤ E.FullSubcategory)
    (hJ : J ⋙ E.ι ⋙ forgetAlg = E'.ι ⋙ forgetAlg)
    (h : ∀ z, (toElements hc' e ⋙ CategoryOfElements.map α).obj z = (J ⋙ toElements hc e).obj z) :
    pointsMap hc' e hΨ ≫ (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap α)).hom =
      (Over.homMk (nerveMap J) (nerveMap_comp_pointsOver hJ) :
        pointsOver E' ⟶ pointsOver E) ≫
        pointsMap hc e hΨ := by
  have hF : toElements hc' e ⋙ CategoryOfElements.map α = J ⋙ toElements hc e :=
    LanglandsStatement.elements_functor_ext h (congrArg (· ⋙ Ψ) hJ.symm)
  have hl : nerveMap (toElements hc' e) ≫ nerveMap (CategoryOfElements.map α) =
      nerveMap J ≫ nerveMap (toElements hc e) := congrArg nerveMap hF
  refine deRham_hom_ext ?_
  rw [Over.comp_left, Over.comp_left]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (nerveMap J ≫ ·) (pointsMap_element hc e hΨ))).symm)
  exact (congrArg (_ ≫ ·) (deRhamMap_element α)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap (CategoryOfElements.map α)) (pointsMap_element hc' e hΨ)).trans hl))

end DerivedGeometry.DeRhamLine.LinePoint

end
