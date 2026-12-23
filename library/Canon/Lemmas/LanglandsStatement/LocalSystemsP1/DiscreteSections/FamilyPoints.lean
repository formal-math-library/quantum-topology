/-
Families of torsors as sections over the values of the points of a chart.
-/
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Sections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.FamilySections
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.TorsorValues

/-!
# Families of torsors among the sections

Families of torsors over the values in an algebra `A` of the points of a chart are, by their
sections, the maps of these values into the classifying stack.  For a family of maps out of the
chart over a diagram of algebras, the sections at one of them are the restriction of the adjunct on
the pushed points of the whole diagram.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.familyPoints`

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.isWeakEquivalence_familyPoints`
* `DerivedGeometry.DeRhamLine.LinePoint.pushedSections_app_of_family`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open DerivedGeometry.TorsorValues LanglandsStatement.ProjectiveLine

noncomputable section

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  (A : CommAlgCat.{u} k) {BG : Prestack k}
  (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)

/-- **Families of torsors as sections over the values.** -/
def familyPoints : nerve (TorsorFamily H A E) ⟶
    mapOver (nerveMap (chartValues hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) BG.obj.hom :=
  nerveMap (TorsorFamily.toSmallSection H A E) ≫ toMapOver (chartValues hc e A) ψ

/-- **They are all of them**, when torsors are the points of the stack over algebras. -/
theorem isWeakEquivalence_familyPoints
    (hψ : ∀ A : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
      (pullback.map (ClassicalPrestack.torsors k H).pointsProjection
        (SSet.const (X := Δ[0]) (nerveEquiv.symm A)) BG.obj.hom
        (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))
        ψ.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w ψ).symm
        ((SSet.const_comp _ _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (familyPoints hc e A ψ) :=
  (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence _).comp
    (isWeakEquivalence_toMapOver _ ψ hψ)

variable {J : Type (u + 1)} [Category.{u} J] {r : J ⥤ CommAlgCat.{u} k}
  {W : Over (animatedAlgebras k : SSet.{u + 1})}
  (G : Over.mk (nerveMap r ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W)

/-- Over a constant functor the cylinder takes valued triples to the pushed triples. -/
theorem valuedTriple_cylinderTriple_const {C : Type (u + 1)} [Category.{u} C] (j : J)
    (hx : nerveMap ((Functor.const C).obj j ⋙ r) ≫ animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j)))) :
    (valuedTriple hc e hΨ (r.obj j) ▷ nerve C) ≫
      cylinderTriple (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _
          (nerveEquiv.symm (r.obj j))) : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom (nerve C) ≫
      arrowTriplesMap (fibreCylinder (r.obj j) r ((Functor.const C).obj j) hx).left
        (Over.w (fibreCylinder (r.obj j) r ((Functor.const C).obj j) hx))
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom =
      fst _ _ ≫ nerveMap (CategoryTheory.Prod.sectR j E.FullSubcategory) ≫
        pushedTriple hc e hΨ r := by
  refine triples_ext ?_ ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_point _ _ _ _ _ _ _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (fibreCylinder (r.obj j) r ((Functor.const C).obj j) hx).left)
          (cylinderTriple_point _ _ _))))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (triplesLift_point _ _ _ _ _ _ _))))).symm
    change _ ≫ lift _ (snd _ _) ≫ snd _ _ ≫ nerveMap ((Functor.const C).obj j) = _
    rw [lift_snd_assoc, whiskerRight_snd_assoc]
    change snd _ _ ≫ nerveMap ((Functor.const C).obj j) =
      fst _ _ ≫ nerveMap ((Functor.const E.FullSubcategory).obj j)
    rw [nerveMap_const, nerveMap_const]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_arrow _ _ _ _ _ _ _)).trans
        (cylinderTriple_arrow _ _ _))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (triplesLift_arrow _ _ _ _ _ _ _))))).symm
    rw [whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) ((valuedTriple_arrow hc e hΨ (r.obj j)).trans ?_)
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows, ← Category.assoc,
      whiskerRight_nerveMap_comp_nerveHomotopy]
    refine congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) (nerveHomotopy_congr ?_ ?_ ?_)
    · exact CategoryTheory.Functor.ext
        (F := (Functor.const E.FullSubcategory).obj (r.obj j))
        (G := CategoryTheory.Prod.sectR j E.FullSubcategory ⋙
          CategoryTheory.Prod.fst J E.FullSubcategory ⋙ r)
        (fun _ ↦ rfl) fun _ _ _ ↦
          (r.map_id j).symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
    · refine CategoryTheory.Functor.ext
        (F := chartValues hc e (r.obj j))
        (G := CategoryTheory.Prod.sectR j E.FullSubcategory ⋙ diagramValues hc e r)
        (fun _ ↦ rfl) fun z w f ↦
          Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine congrArg (fun t ↦ (deRhamBase F Ψ).map (pushBoth.map t)) (Prod.ext ?_ rfl)
      exact (r.map_id j).symm
    · exact fun _ ↦ HEq.rfl
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (triplesLift_end _ _ _ _ _ _ _)).trans
        (cylinderTriple_end _ _ _))))).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (triplesLift_end _ _ _ _ _ _ _))))).symm
    rw [whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) ((valuedTriple_end hc e hΨ (r.obj j)).trans
      (Eq.trans ?_ (Category.assoc _ _ _)))
    refine congrArg (· ≫ elementPoints hΨ) (congrArg nerveMap
      (CategoryTheory.Functor.ext (F := valuedPoints hc e (r.obj j))
        (G := CategoryTheory.Prod.sectR j E.FullSubcategory ⋙ pushedPoints hc e r)
        (fun _ ↦ rfl) fun z w f ↦
          Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm))
    refine congrArg (fun t ↦ pushBoth.map t) (Prod.ext ?_ rfl)
    exact (r.map_id j).symm

/-- The sections of a family on a category of points over one object, evaluated. -/
theorem whiskerLeft_pushedSections_ev_const {C : Type (u + 1)} [Category.{u} C] (j : J)
    (hx : nerveMap ((Functor.const C).obj j ⋙ r) ≫ animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j)))) :
    (nerve E.FullSubcategory ◁
        (fibreFamily (r.obj j) r ((Functor.const C).obj j) (𝟙 _) hx ≫
          SSet.overFibreMap G ((animatedAlgebras.ofAlgebraFunctor k).app _
            (nerveEquiv.symm (r.obj j))) ≫ pushedSections hc e (r.obj j) hΨ W)) ≫
      mapOver.ev (nerveMap (chartValues hc e (r.obj j)) ≫ animatedAlgebras.ofAlgebraFunctor k)
        W.hom =
      fst (nerve E.FullSubcategory) (nerve C) ≫
        nerveMap (CategoryTheory.Prod.sectR j E.FullSubcategory) ≫
          pushedTriple hc e hΨ r ≫ adjunctMap G := by
  rw [fibreFamily_pushedSections hc e hΨ (r.obj j) r ((Functor.const C).obj j) (𝟙 _) hx G]
  refine (whiskerRight_whiskerLeft_ev _ _ _).symm.trans ?_
  refine (congrArg (_ ≫ ·)
    (cylinderAdjunct_fibreCylinder (r.obj j) r ((Functor.const C).obj j) (𝟙 _) hx G).symm).trans ?_
  rw [Category.id_comp]
  exact (congrArg (· ≫ adjunctMap G) (valuedTriple_cylinderTriple_const hc e hΨ j hx)).trans
    (by simp only [Category.assoc])

/-- The sections at an object of a family, read off a category of points over it. -/
theorem pushedSections_app_of_const {C : Type (u + 1)} [Category.{u} C] (c₀ : C) (j : J)
    (hx : nerveMap ((Functor.const C).obj j ⋙ r) ≫ animatedAlgebras.ofAlgebraFunctor k =
      SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j))))
    (y : (pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j))))) _⦋0⦌)
    (hy : (pullback.fst (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j))))).app _ y =
      G.left.app (op ⦋0⦌) (nerveEquiv.symm j)) :
    ((pushedSections hc e (r.obj j) hΨ W).app _ y).1 =
      fst _ _ ≫ nerveMap (CategoryTheory.Prod.sectR j E.FullSubcategory) ≫
        pushedTriple hc e hΨ r ≫ adjunctMap G := by
  let pt : (nerve C) _⦋0⦌ := nerveEquiv.symm c₀
  let g := fibreFamily (r.obj j) r ((Functor.const C).obj j) (𝟙 _) hx ≫
    SSet.overFibreMap G ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j)))
  have hyg : g.app _ pt = y := by
    refine fibre_point_ext ?_
    refine (fst_app_overFibreMap G _).trans (Eq.trans ?_ hy.symm)
    refine congrArg (G.left.app _) ?_
    have h₁ : fibreFamily (r.obj j) r ((Functor.const C).obj j) (𝟙 (Over.mk (nerveMap r ≫
        animatedAlgebras.ofAlgebraFunctor k))) hx ≫ pullback.fst _ _ =
          nerveMap ((Functor.const C).obj j) ≫ 𝟙 _ :=
      pullback.lift_fst _ _ _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) pt).trans
      (nerveMap_app_mk₀ ((Functor.const C).obj j) c₀)
  rw [← hyg, ← NatTrans.comp_app_apply, ← mapOver.whiskerLeft_yonedaEquiv_symm_ev,
    ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) ?_).trans (whiskerLeft_fst_assoc _ _ _)
  exact (congrArg (fun t ↦ (nerve E.FullSubcategory ◁ t) ≫ mapOver.ev _ W.hom)
    (Category.assoc _ _ _)).trans (whiskerLeft_pushedSections_ev_const hc e hΨ G j hx)

/-- **The sections at an object of a family** are the adjunct at the pushed points over it. -/
theorem pushedSections_app_of_family (j : J)
    (y : (pullback (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j))))) _⦋0⦌)
    (hy : (pullback.fst (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
      (SSet.const (X := Δ[0])
        ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm (r.obj j))))).app _ y =
      G.left.app (op ⦋0⦌) (nerveEquiv.symm j)) :
    ((pushedSections hc e (r.obj j) hΨ W).app _ y).1 =
      fst _ _ ≫ nerveMap (CategoryTheory.Prod.sectR j E.FullSubcategory) ≫
        pushedTriple hc e hΨ r ≫ adjunctMap G := by
  let C : Type (u + 1) :=
    ULiftHom.{u} (InducedCategory (Fin 1) (ULift.down.{u + 1, 0} (α := Fin 1)))
  refine pushedSections_app_of_const hc e hΨ G (C := C)
    (ULiftHom.up.obj (ULift.up 0 : InducedCategory (Fin 1) (ULift.down.{u + 1, 0} (α := Fin 1))))
    j ?_ y hy
  refine Eq.trans ?_ (SSet.const_comp _ _)
  refine congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ((congrArg nerveMap ?_).trans
    (nerveMap_const (r.obj j)))
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp

end DerivedGeometry.DeRhamLine.LinePoint

end
