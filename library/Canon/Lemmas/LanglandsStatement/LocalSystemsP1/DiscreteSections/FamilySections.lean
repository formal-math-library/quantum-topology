/-
Families of maps out of a chart on the pushed points.
-/
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.PushedSections

/-!
# The sections of a family

A family of maps out of a chart given on the points of a category over animated algebras has, on a
category of points over one algebra `A`, sections over the values in `A` of the points of the chart.
Up to homotopy over the base these are its adjunct at the points pushed to the values.

## Main results

* `DerivedGeometry.DeRhamLine.LinePoint.exists_homotopy_pushedSections`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction

noncomputable section

namespace DerivedGeometry.DeRhamLine.LinePoint

/-- Maps into sections evaluated along a map over the base are those composed with restriction. -/
theorem whiskerRight_whiskerLeft_ev {B K L S Y : SSet.{u}} {r : L ⟶ B} {r' : K ⟶ B}
    {q : Y ⟶ B}
    (τ : K ⟶ L) (hτ : τ ≫ r = r') (g : S ⟶ mapOver r q) :
    (τ ▷ S) ≫ (L ◁ g) ≫ mapOver.ev r q =
      (K ◁ (g ≫ mapOver.precomp τ hτ q)) ≫ mapOver.ev r' q := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc]

variable {k : Type u} [Field k] {E : ObjectProperty (LinePoint k)}
  {F : CommAlgCat.{u} k ⥤ Type u} {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hc : IsReducedCoordinate E F c) {Ψ : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k}
  (e : Ψ ≅ CommAlgCat.nilradicalReduction k)
  (hΨ : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k = nerveMap Ψ)
  (A : CommAlgCat.{u} k)

/-- The points of the chart pushed to the values in `A`. -/
abbrev valuedPoints : E.FullSubcategory ⥤ DeRhamElements Ψ F :=
  chartPoints hc e ⋙ pushUnder A ⋙ arrowsUnderπ (deRhamBase F Ψ) A

/-- The values in `A` of the points of the chart. -/
abbrev chartValues : E.FullSubcategory ⥤ CommAlgCat.{u} k :=
  chartPoints hc e ⋙ pushUnder A ⋙ arrowsUnderπ (deRhamBase F Ψ) A ⋙ deRhamBase F Ψ

/-- The arrows out of `A` to the values. -/
abbrev chartArrow :
    (Functor.const E.FullSubcategory).obj A ⟶ chartValues hc e A :=
  Functor.whiskerLeft (chartPoints hc e ⋙ pushUnder A) (arrowsUnderHom (deRhamBase F Ψ) A)

/-- The triple of a valued point and the arrow out of `A`. -/
def valuedTriple : nerve E.FullSubcategory ⟶
    arrowTriples (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) :
        (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
      (ClassicalPrestack.ofFunctor F).deRham.obj.hom :=
  (nerveMap (chartPoints hc e ⋙ pushUnder A) ≫
    pointPairs (deRhamBase F Ψ) (animatedAlgebras.ofAlgebraFunctor k) (elementPoints hΨ)
      (elementPoints_hom hΨ) A) ≫ (pairsSliceIso _ _).hom

/-- The arrow of a valued triple. -/
theorem valuedTriple_arrow :
    valuedTriple hc e hΨ A ≫ tripleArrow _ _ =
      toArrows (nerveHomotopy (chartArrow hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k) := by
  have h₁ : pointPairs (deRhamBase F Ψ) (animatedAlgebras.ofAlgebraFunctor k) (elementPoints hΨ)
      (elementPoints_hom hΨ) A ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      toArrows (nerveHomotopy (arrowsUnderHom (deRhamBase F Ψ) A) ≫
        animatedAlgebras.ofAlgebraFunctor k) :=
    (Category.assoc _ _ _).trans ((congrArg (slicePairs (deRhamBase F Ψ) _ A ≫ ·)
      (pullback.lift_snd_assoc _ _ _ _)).trans ((pullback.lift_snd_assoc _ _ _ _).trans
        (pullback.lift_snd _ _ _)))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (pullbackSymmetry_hom_comp_fst_assoc _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (nerveMap (chartPoints hc e ⋙ pushUnder A) ≫ ·) h₁).trans ?_)))
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows, ← Category.assoc,
    whiskerRight_nerveMap_comp_nerveHomotopy]

/-- The point of a valued triple. -/
theorem valuedTriple_end :
    valuedTriple hc e hΨ A ≫ tripleEnd _ _ =
      nerveMap (valuedPoints hc e A) ≫ elementPoints hΨ := by
  refine (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullbackSymmetry_hom_comp_snd _ _)).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (nerveMap (chartPoints hc e ⋙ pushUnder A) ≫ ·)
    ((Category.assoc _ _ _).trans ((congrArg (slicePairs (deRhamBase F Ψ) _ A ≫ ·)
      (pullback.lift_fst _ _ _)).trans (pullback.lift_fst_assoc _ _ _ _)))).trans ?_
  exact (Category.assoc _ _ _).symm

variable {P C : Type (u + 1)} [Category.{u} P] [Category.{u} C] (p : P ⥤ CommAlgCat.{u} k)
  (x : C ⥤ P) {X W : Over (animatedAlgebras k : SSet.{u + 1})}
  (η : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ X)
  (hx : nerveMap (x ⋙ p) ≫ animatedAlgebras.ofAlgebraFunctor k =
    SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)))

/-- The points of `X` at `A` of the category of points over `A`. -/
def fibreFamily : nerve C ⟶ pullback X.hom
    (SSet.const (X := Δ[0]) ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A))) :=
  pullback.lift (nerveMap x ≫ η.left) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, Over.w η, SSet.comp_const]
    exact (Category.assoc _ _ _).symm.trans hx)

/-- The family over the point, as a map out of its cylinder. -/
def fibreCylinder :
    cylinderOver (Over.mk (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _
        (nerveEquiv.symm A)) : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) (nerve C) ⟶
      Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) :=
  Over.homMk (snd _ _ ≫ nerveMap x) (by
    change (snd _ _ ≫ nerveMap x) ≫ nerveMap p ≫ _ = fst _ _ ≫ SSet.const _
    rw [Category.assoc, SSet.comp_const]
    exact (congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans hx)).trans
      (SSet.comp_const _ _))

/-- The points at `A` of the family are its cylinder, curried. -/
theorem curry_fibreCylinder_pointIso_hom {Y : Over (animatedAlgebras k : SSet.{u + 1})}
    (g : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y) :
    mapOver.curry _ Y.hom (fibreCylinder A p x hx ≫ g).left
          (Over.w (fibreCylinder A p x hx ≫ g)) ≫
        (mapOver.pointIso Y.hom _).hom =
      fibreFamily A p x g hx := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ((Category.assoc _ _ _).trans (congrArg (mapOver.curry _ Y.hom _ _ ≫ ·)
    (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
  set h := mapOver.curry _ Y.hom (fibreCylinder A p x hx ≫ g).left
    (Over.w (fibreCylinder A p x hx ≫ g))
  have hl : lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ h =
      h ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun u ↦ u ≫ mapOver.ev _ Y.hom) hl.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (lift _ _ ≫ ·) (mapOver.whiskerLeft_curry_ev _ _ _ _))))).trans ?_
  exact (congrArg (lift _ _ ≫ ·) (Category.assoc (snd _ _) (nerveMap x) _)).trans
    ((lift_snd_assoc _ _ _).trans (Category.id_comp _))

/-- Composing the family with a map over the base. -/
theorem fibreFamily_comp {Y : Over (animatedAlgebras k : SSet.{u + 1})} (g : X ⟶ Y) :
    fibreFamily A p x η hx ≫ SSet.overFibreMap g _ = fibreFamily A p x (η ≫ g) hx := by
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ((Category.assoc _ _ _).trans (congrArg (fibreFamily A p x η hx ≫ ·)
    (pullback.lift_fst _ _ _))).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ g.left) (pullback.lift_fst _ _ _))).trans
    (Category.assoc _ _ _)

variable (f : X ⟶ mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W)
  {F₁ : E.FullSubcategory × C ⥤ P}
  (θ : CategoryTheory.Prod.snd E.FullSubcategory C ⋙ x ⟶ F₁)
  (hd : (nerveMap (CategoryTheory.Prod.fst E.FullSubcategory C ⋙ valuedPoints hc e A) ≫
        elementPoints hΨ) ≫ (ClassicalPrestack.ofFunctor F).deRham.obj.hom =
      nerveMap (F₁ ⋙ p) ≫ animatedAlgebras.ofAlgebraFunctor k)
  (hθ : nerveHomotopy (Functor.whiskerRight θ p) ≫ animatedAlgebras.ofAlgebraFunctor k =
    (nerveMap (CategoryTheory.Prod.fst E.FullSubcategory C) ▷ Δ[1]) ≫
      nerveHomotopy (chartArrow hc e A) ≫ animatedAlgebras.ofAlgebraFunctor k)

include hθ in
/-- The cylinder of the family takes the triples of valued points to those of the transformation. -/
theorem valuedTriple_cylinderTriple :
    (nerveProdIso E.FullSubcategory C).hom ≫ (valuedTriple hc e hΨ A ▷ nerve C) ≫
      cylinderTriple (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) :
          (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom (nerve C) ≫
      arrowTriplesMap (fibreCylinder A p x hx).left (Over.w (fibreCylinder A p x hx))
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom =
      transformationTriple p (animatedAlgebras.ofAlgebraFunctor k) θ _ hd := by
  let cy := cylinderTriple (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _
      (nerveEquiv.symm A)) : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
    (ClassicalPrestack.ofFunctor F).deRham.obj.hom (nerve C)
  let m := arrowTriplesMap (fibreCylinder A p x hx).left (Over.w (fibreCylinder A p x hx))
    (ClassicalPrestack.ofFunctor F).deRham.obj.hom
  have key : ∀ {Z : SSet.{u + 1}}
      (r : arrowTriples (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k)
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom ⟶ Z) (g : _ ⟶ Z), cy ≫ m ≫ r = g →
      ((nerveProdIso E.FullSubcategory C).hom ≫ (valuedTriple hc e hΨ A ▷ nerve C) ≫ cy ≫ m) ≫
          r =
        (nerveProdIso E.FullSubcategory C).hom ≫ (valuedTriple hc e hΨ A ▷ nerve C) ≫ g :=
    fun r g hg ↦ by simp only [Category.assoc, hg]
  refine triples_ext ?_ ?_ ?_
  · refine (key _ _ ((congrArg (cy ≫ ·) (triplesLift_point _ _ _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (fibreCylinder A p x hx).left) (cylinderTriple_point _ _ _))))).trans
        (Eq.trans ?_ (triplesLift_point _ _ _ _ _ _ _).symm)
    change (nerveProdIso E.FullSubcategory C).hom ≫ (valuedTriple hc e hΨ A ▷ nerve C) ≫
      lift _ (snd _ _) ≫ snd _ _ ≫ nerveMap x = _
    rw [lift_snd_assoc, whiskerRight_snd_assoc]
    exact (lift_snd_assoc _ _ _).trans rfl
  · refine (key _ _ ((congrArg (cy ≫ ·) (triplesLift_arrow _ _ _ _ _ _ _)).trans
      (cylinderTriple_arrow _ _ _))).trans (Eq.trans ?_ (triplesLift_arrow _ _ _ _ _ _ _).symm)
    rw [whiskerRight_fst_assoc]
    refine ((congrArg ((nerveProdIso E.FullSubcategory C).hom ≫ fst _ _ ≫ ·)
      (valuedTriple_arrow hc e hΨ A)).trans (lift_fst_assoc _ _ _)).trans ?_
    refine toHomotopy_injective ?_
    rw [transformationLegs, toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows]
    exact hθ.symm.trans (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k)
        (nerveHomotopy_comp_nerveMap_eq_whiskerRight θ p))).symm)
  · refine (key _ _ ((congrArg (cy ≫ ·) (triplesLift_end _ _ _ _ _ _ _)).trans
      (cylinderTriple_end _ _ _))).trans (Eq.trans ?_ (triplesLift_end _ _ _ _ _ _ _).symm)
    rw [whiskerRight_fst_assoc]
    exact ((congrArg ((nerveProdIso E.FullSubcategory C).hom ≫ fst _ _ ≫ ·)
      (valuedTriple_end hc e hΨ A)).trans (lift_fst_assoc _ _ _)).trans
        (Category.assoc _ _ _).symm

/-- The adjunct on the cylinder is the curried map on triples. -/
theorem cylinderAdjunct_fibreCylinder :
    cylinderTriple (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) :
          (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom (nerve C) ≫
      arrowTriplesMap (fibreCylinder A p x hx).left (Over.w (fibreCylinder A p x hx))
        (ClassicalPrestack.ofFunctor F).deRham.obj.hom ≫ adjunctMap (η ≫ f) =
    (arrowTriples _ (ClassicalPrestack.ofFunctor F).deRham.obj.hom ◁
        (mapOver.curry _ (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
          (fibreCylinder A p x hx ≫ η ≫ f).left
          (Over.w (fibreCylinder A p x hx ≫ η ≫ f)) ≫
          curriedMap _ (ClassicalPrestack.ofFunctor F).deRham.obj W)) ≫
      mapOver.ev (arrowTriples.hom _ _) W.hom := by
  refine Eq.trans ?_ (whiskerLeft_curry_curriedMap_ev (fibreCylinder A p x hx ≫ η ≫ f)).symm
  refine congrArg (cylinderTriple _ _ _ ≫ ·) ?_
  exact ((congrArg CommaMorphism.left (adjunct_comp (fibreCylinder A p x hx) (η ≫ f))).trans
    (congrArg (· ≫ adjunctMap (η ≫ f))
      (arrowsOut_map_left_eq (ClassicalPrestack.ofFunctor F).deRham.obj _))).symm

/-- The sections of the points at `A` of the family, curried. -/
theorem fibreFamily_pushedSections :
    fibreFamily A p x η hx ≫
        SSet.overFibreMap f ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) ≫
          pushedSections hc e A hΨ W =
      (mapOver.curry _ (mappingFibration (ClassicalPrestack.ofFunctor F).deRham.obj W).hom
          (fibreCylinder A p x hx ≫ η ≫ f).left
          (Over.w (fibreCylinder A p x hx ≫ η ≫ f)) ≫
        curriedMap _ (ClassicalPrestack.ofFunctor F).deRham.obj W) ≫
      mapOver.precomp (valuedTriple hc e hΨ A) (by
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (pairsSliceIso_hom_hom _ _)).trans ?_)
        exact pointPairs_pushUnder_hom hc e A hΨ) W.hom := by
  rw [pushedSections, fibrePairs, ← Category.assoc, fibreFamily_comp,
    ← curry_fibreCylinder_pointIso_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg (mapOver.curry _ _ _ _ ≫ ·) (congrArg (curriedMap _ _ _ ≫ ·)
    (precomp_comp _ _ _ _ _))

include hθ in
/-- **The sections of a family on points over `A`** are its adjunct on the pushed points. -/
theorem exists_homotopy_pushedSections :
    ∃ H : nerve (E.FullSubcategory × C) ⊗ Δ[1] ⟶ W.left,
      SSet.ι₀ ≫ H = (nerveProdIso E.FullSubcategory C).hom ≫
        (nerve E.FullSubcategory ◁ (fibreFamily A p x η hx ≫
          SSet.overFibreMap f ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm A)) ≫
            pushedSections hc e A hΨ W)) ≫
          mapOver.ev _ W.hom ∧
      SSet.ι₁ ≫ H = pullback.lift (nerveMap F₁)
          (nerveMap (CategoryTheory.Prod.fst E.FullSubcategory C ⋙ valuedPoints hc e A) ≫
            elementPoints hΨ) hd.symm ≫ (uncurry (η ≫ f)).left ∧
      H ≫ W.hom = fst _ _ ≫ nerveMap (F₁ ⋙ p) ≫ animatedAlgebras.ofAlgebraFunctor k := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_comp_transformationTriple p
    (animatedAlgebras.ofAlgebraFunctor k) θ _ hd (adjunctMap (η ≫ f))
    (adjunctMap_hom (η ≫ f))
  refine ⟨H, h₀.trans ?_,
    h₁.trans (congrArg (_ ≫ ·) (constTriple_adjunctMap (η ≫ f))), hH⟩
  rw [← valuedTriple_cylinderTriple hc e hΨ A p x hx θ hd hθ,
    fibreFamily_pushedSections hc e hΨ A p x η hx f]
  simp only [Category.assoc]
  refine congrArg ((nerveProdIso E.FullSubcategory C).hom ≫ ·) ?_
  rw [cylinderAdjunct_fibreCylinder A p x η hx f]
  exact (whiskerRight_whiskerLeft_ev _ _ _).trans
    (congrArg (fun u ↦ (nerve _ ◁ u) ≫ mapOver.ev _ _) (Category.assoc _ _ _))

end DerivedGeometry.DeRhamLine.LinePoint
