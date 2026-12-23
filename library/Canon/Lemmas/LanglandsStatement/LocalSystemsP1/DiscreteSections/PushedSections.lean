/-
Sections over the pushed points of a chart.
-/
import Canon.Lemmas.DerivedGeometry.MappingPrestack.DiscreteTriples
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreExchange
import Canon.Lemmas.DerivedGeometry.MappingPrestack.PushedPairs
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TransformationTriples
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.DeRhamPoints
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Evaluation

/-!
# Maps out of a chart are sections over the pushed points

Let `R` be an algebra.  A point of a chart over an algebra `B` gives one over `R ⊗ B` with an arrow
out of `R`.  So a map out of the de Rham prestack of a chart over the fibre at `R` restricts to the
values in `R` of the points of the chart of finite type, and this is a weak equivalence when maps
into the mapping object of the arrows out of `R` are local along these points.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.pushBoth`: pushing points to tensor products.
* `DerivedGeometry.DeRhamLine.LinePoint.pushedTriple`: the triples of the values of a diagram.
* `DerivedGeometry.DeRhamLine.LinePoint.pushedSections`: the comparison at `R`.

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.isWeakEquivalence_pushedSections`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [Field k] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)

/-- The points of the de Rham prestack over ordinary algebras. -/
abbrev DeRhamElements (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) (F : CommAlgCat.{u} k ⥤ Type u) :
    Type (u + 1) :=
  (Ψ ⋙ F).Elements

variable (F) in
/-- The algebra of such a point. -/
abbrev deRhamBase (Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k) :
    DeRhamElements Ψ F ⥤ CommAlgCat.{u} k :=
  CategoryOfElements.π _

/-- The points of the chart among those over ordinary algebras. -/
def chartPoints : E.FullSubcategory ⥤ DeRhamElements Ψ F :=
  toReducedElements hc ⋙ CategoryOfElements.map
      (Functor.whiskerLeft finiteTypeProp.ι (Functor.whiskerRight e.inv F)) ⋙
    elementsPre finiteTypeProp.ι (Ψ ⋙ F)

/-- They keep the algebras. -/
theorem chartPoints_comp_deRhamBase : chartPoints hc e ⋙ deRhamBase F Ψ = E.ι ⋙ forgetAlg :=
  rfl

/-- Pushing a point over `B` and an algebra `R` to a point over `R ⊗ B`. -/
def pushBoth : CommAlgCat.{u} k × DeRhamElements Ψ F ⥤ DeRhamElements Ψ F where
  obj a := ⟨CommAlgCat.of k (a.1 ⊗[k] a.2.1), (Ψ ⋙ F).map
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : a.2.1 →ₐ[k] a.1 ⊗[k] a.2.1)) a.2.2⟩
  map f := CategoryOfElements.homMk ⟨_, _⟩ ⟨_, _⟩
    (CommAlgCat.ofHom (Algebra.TensorProduct.map f.1.hom f.2.1.hom)) (by
      refine ((Ψ ⋙ F).map_comp_apply _ _ _).symm.trans (Eq.trans ?_
        (((Ψ ⋙ F).map_comp_apply _ _ _).trans (congrArg _ f.2.2)))
      refine congrArg (fun g ↦ (Ψ ⋙ F).map g _) (CommAlgCat.hom_ext (AlgHom.ext fun x ↦ ?_))
      exact congrArg (· ⊗ₜ[k] f.2.1.hom x) (map_one f.1.hom))
  map_id a := Subtype.ext (CommAlgCat.hom_ext Algebra.TensorProduct.map_id)
  map_comp f g := Subtype.ext (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))

/-- The point pushed along the inclusion of its algebra. -/
def pushUnit : CategoryTheory.Prod.snd (CommAlgCat.{u} k) (DeRhamElements Ψ F) ⟶ pushBoth where
  app a := CategoryOfElements.homMk a.2 _
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : a.2.1 →ₐ[k] a.1 ⊗[k] a.2.1)) rfl
  naturality _ _ f := Subtype.ext <| CommAlgCat.hom_ext <| AlgHom.ext fun x ↦
    (congrArg (· ⊗ₜ[k] f.2.1.hom x) (map_one f.1.hom)).symm

/-- The arrows out of the algebra to the pushed points. -/
def pushArrow :
    CategoryTheory.Prod.fst (CommAlgCat.{u} k) (DeRhamElements Ψ F) ⟶ pushBoth ⋙ deRhamBase F Ψ where
  app a := CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : a.1 →ₐ[k] a.1 ⊗[k] a.2.1)
  naturality _ _ f := CommAlgCat.hom_ext <| AlgHom.ext fun r ↦
    (congrArg (f.1.hom r ⊗ₜ[k] ·) (map_one f.2.1.hom)).symm

variable (A : CommAlgCat.{u} k)

/-- Pushing points to the tensor products with `A`, with the arrows out of `A`. -/
def pushUnder : DeRhamElements Ψ F ⥤ ArrowsUnder (deRhamBase F Ψ) A where
  obj x := ⟨pushBoth.obj (A, x), ⟨pushArrow.app (A, x)⟩⟩
  map {x y} f :=
    ⟨pushBoth.map ((𝟙 A, f) : (A, x) ⟶ (A, y)), by
      refine ULift.ext _ _ ?_
      show pushArrow.app (A, x) ≫ (deRhamBase F Ψ).map (pushBoth.map _) = pushArrow.app (A, y)
      exact ((pushArrow.naturality ((𝟙 A, f) : (A, x) ⟶ (A, y))).symm.trans
        (Category.id_comp _))⟩
  map_id x := Subtype.ext (Subtype.ext (CommAlgCat.hom_ext Algebra.TensorProduct.map_id))
  map_comp f g := Subtype.ext (Subtype.ext
    (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)))

/-- The units of pushing. -/
def pushUnderUnit : 𝟭 (DeRhamElements Ψ F) ⟶ pushUnder A ⋙ arrowsUnderπ (deRhamBase F Ψ) A where
  app x := pushUnit.app (A, x)
  naturality x y f := pushUnit.naturality ((𝟙 A, f) : (A, x) ⟶ (A, y))

variable (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)

include hΨ in
/-- Elements and algebras are points of the de Rham prestack. -/
theorem range_elementPoints_le :
    SSet.Subcomplex.range (lift (nerveMap (elementsPre Ψ F))
        (nerveMap (deRhamBase F Ψ) ≫ animatedAlgebras.ofAlgebraFunctor k)) ≤
      fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.reducedPiZero k) := by
  rintro n _ ⟨a, rfl⟩
  refine ConcreteCategory.congr_hom (NatTrans.congr_app
    (?_ : nerveMap (elementsPre Ψ F) ≫ (ClassicalPrestack.ofFunctor F).pointsProjection =
      (nerveMap (deRhamBase F Ψ) ≫ animatedAlgebras.ofAlgebraFunctor k) ≫
        animatedAlgebras.reducedPiZero k) n) a
  rw [Category.assoc, hΨ]
  rfl

/-- The points over ordinary algebras in the de Rham prestack. -/
def elementPoints : nerve (DeRhamElements Ψ F) ⟶
    (ClassicalPrestack.ofFunctor F).deRham.obj.left :=
  SSet.Subcomplex.lift (lift (nerveMap (elementsPre Ψ F))
      (nerveMap (deRhamBase F Ψ) ≫ animatedAlgebras.ofAlgebraFunctor k))
    (range_elementPoints_le hΨ)

/-- They lie over their algebras. -/
theorem elementPoints_hom :
    elementPoints (F := F) hΨ ≫ (ClassicalPrestack.ofFunctor F).deRham.obj.hom =
      nerveMap (deRhamBase F Ψ) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  (SSet.Subcomplex.lift_ι_assoc _ (range_elementPoints_le hΨ) _).trans (lift_snd _ _)

/-- The points of the chart are among them. -/
theorem chartPoints_comp_elementPoints :
    nerveMap (chartPoints hc e) ≫ elementPoints hΨ = (pointsMap hc e hΨ).left := by
  refine (cancel_mono (fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (nerveMap (chartPoints hc e) ≫ ·)
    (SSet.Subcomplex.lift_ι _ (range_elementPoints_le hΨ))).trans ?_)
  refine Eq.trans ?_ (SSet.Subcomplex.lift_ι _ (range_pointsMap_le hc e hΨ)).symm
  rw [comp_lift]
  rfl

/-- The pushed points of a chart under a diagram of algebras. -/
abbrev pushedPoints {J : Type (u + 1)} [Category.{u} J] (r : J ⥤ CommAlgCat.{u} k) :
    J × E.FullSubcategory ⥤ DeRhamElements Ψ F :=
  r.prod (chartPoints hc e) ⋙ pushBoth

/-- The values of the points under a diagram of algebras. -/
abbrev diagramValues {J : Type (u + 1)} [Category.{u} J] (r : J ⥤ CommAlgCat.{u} k) :
    J × E.FullSubcategory ⥤ CommAlgCat.{u} k :=
  pushedPoints hc e r ⋙ deRhamBase F Ψ

variable {J : Type (u + 1)} [Category.{u} J] (r : J ⥤ CommAlgCat.{u} k)

/-- The arrows from the algebras of a diagram to the values. -/
def valueArrow : CategoryTheory.Prod.fst J E.FullSubcategory ⋙ r ⟶ diagramValues hc e r :=
  Functor.whiskerLeft (r.prod (chartPoints hc e)) pushArrow

/-- **The triples of the values of a diagram.** -/
def pushedTriple : nerve (J × E.FullSubcategory) ⟶
    arrowTriples (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k)
      (ClassicalPrestack.ofFunctor F).deRham.obj.hom :=
  triplesLift _ _ (nerveMap (CategoryTheory.Prod.fst J E.FullSubcategory))
    (toArrows (nerveHomotopy (valueArrow hc e r) ≫ animatedAlgebras.ofAlgebraFunctor k))
    (nerveMap (pushedPoints hc e r) ≫ elementPoints hΨ)
    ((comp_source _).trans ((congrArg (SSet.ι₀ ≫ ·) (toHomotopy_toArrows _)).trans
      ((ι₀_nerveHomotopy_assoc (valueArrow hc e r) _).trans (Category.assoc
        (nerveMap (CategoryTheory.Prod.fst J E.FullSubcategory)) (nerveMap r) _)))).symm
    (((comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) (toHomotopy_toArrows _)).trans
      ((ι₁_nerveHomotopy_assoc (valueArrow hc e r) _).trans rfl))).trans
        ((Category.assoc _ _ _).trans (congrArg (nerveMap (pushedPoints hc e r) ≫ ·)
          (elementPoints_hom hΨ))).symm)

/-- It lies over the values. -/
theorem pushedTriple_hom :
    pushedTriple hc e hΨ r ≫ arrowTriples.hom _ _ =
      nerveMap (diagramValues hc e r) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (triplesLift_end _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (nerveMap (pushedPoints hc e r) ≫ ·) (elementPoints_hom hΨ)

/-- The pairs at `A` of the pushed points of the chart lie over the values. -/
theorem pointPairs_pushUnder_hom :
    (nerveMap (chartPoints hc e ⋙ pushUnder A) ≫
          pointPairs (deRhamBase F Ψ) (animatedAlgebras.ofAlgebraFunctor k) (elementPoints hΨ)
            (elementPoints_hom hΨ) A) ≫
        pullback.snd _ _ ≫ sliceEnd _ =
      nerveMap (chartPoints hc e ⋙ pushUnder A ⋙ arrowsUnderπ _ A ⋙ deRhamBase F Ψ) ≫
        animatedAlgebras.ofAlgebraFunctor k :=
  (Category.assoc _ _ _).trans (congrArg (nerveMap (chartPoints hc e ⋙ pushUnder A) ≫ ·)
    (pointPairs_hom (deRhamBase F Ψ) (animatedAlgebras.ofAlgebraFunctor k) (elementPoints hΨ)
      (elementPoints_hom hΨ) A))

variable (W : Over (animatedAlgebras k : SSet.{u + 1}))

/-- **The comparison at an algebra**: the maps out of the chart as sections over the values. -/
def pushedSections :
    pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
        (SSet.const (X := Δ[0])
          ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) ⟶
      mapOver (nerveMap (chartPoints hc e ⋙ pushUnder A ⋙ arrowsUnderπ _ A ⋙ deRhamBase F Ψ) ≫
        animatedAlgebras.ofAlgebraFunctor k) W.hom :=
  fibrePairs _ ≫ mapOver.precomp _ (pointPairs_pushUnder_hom hc e A hΨ) W.hom

variable [CharZero k]

/-- **Maps out of a chart at an algebra are sections over the values**, when maps into the mapping
object of the arrows out of it are local along the points of finite type. -/
theorem isWeakEquivalence_pushedSections (hE : InfinityCat.IsEquivalence (toAnimated k))
    (hW : SSet.leftFibrations W.hom)
    (hloc : SSet.IsLocalAlong (pointsMap hc e hΨ) (mappingFibration (Over.mk (sliceEnd
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (nerveEquiv.symm A)))) W)) :
    HigherCat.IsWeakEquivalence (pushedSections hc e A hΨ W) := by
  have := animatedAlgebras.quasicategory k
  refine (HigherCat.isWeakEquivalence_of_isIso (fibrePairs _)).comp ?_
  refine isWeakEquivalence_precomp_pushedPairs (deRhamBase F Ψ)
    (animatedAlgebras.ofAlgebraFunctor k) (elementPoints hΨ) (elementPoints_hom hΨ)
    (ClassicalPrestack.ofFunctor F).deRham.property hW (pushUnder A) (pushUnderUnit A)
    (fun v ↦ isInitialOver_tripleOfNatTrans _ _ _ hE (fun _ ↦ inferInstance) (fun x ↦ ?_) v)
    (chartPoints hc e) ?_ _
  · exact ⟨CommAlgCat.isoMk (Algebra.TensorProduct.comm k x.1 A),
      CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl), CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)⟩
  · have h : (Over.homMk (nerveMap (chartPoints hc e) ≫ elementPoints hΨ)
        ((Category.assoc _ _ _).trans
          (congrArg (nerveMap (chartPoints hc e) ≫ ·) (elementPoints_hom hΨ))) :
        Over.mk (nerveMap (chartPoints hc e) ≫ nerveMap (deRhamBase F Ψ) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ _) = pointsMap hc e hΨ :=
      Over.OverMorphism.ext (chartPoints_comp_elementPoints hc e hΨ)
    exact h ▸ hloc

end DerivedGeometry.DeRhamLine.LinePoint
