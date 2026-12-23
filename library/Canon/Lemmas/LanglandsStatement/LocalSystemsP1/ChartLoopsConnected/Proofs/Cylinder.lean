import Canon.Lemmas.HigherCat.ComponentFibres
import Canon.Lemmas.HigherCat.ConnectedFibreComponents
import Canon.Lemmas.InfinityCat.Proofs.MapOverEquivalence
import Canon.Lemmas.InfinityCat.Proofs.RelativeNerveSectionsEquivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.ConstantsSection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.PointsIndex
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.ConstantClass
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsEdge
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Transfer

/-!
# Families on a chart over a map of models as strict sections

For a map `p : A → B` of dg algebras and a chart, that is a functor with a coordinate and points
with sheets `z`, families on the de Rham prestack of the chart valued in the affine prestack of a
semifree algebra `R`, over the path of models of `p`, are sections of the diagram of maps from `R`
to `z ⊗ A` and `z ⊗ B`.  So the
families restricting to a constant one at the end form a connected space, or have two components,
when the sections restricting there to the constants of every point of `R` do.

## Main definitions

* `DerivedGeometry.arrowModel`, `DerivedGeometry.modelsEdge`, `DerivedGeometry.indexCylinder`.
* `DerivedGeometry.sheetsNerve`, `DerivedGeometry.cylinderMaps`,
  `DerivedGeometry.cylinderConstant`.

## Main results

* `DerivedGeometry.Prestack.subsingleton_π₀_fibre_constants_of_cylinderMaps`,
  `DerivedGeometry.Prestack.nontrivial_π₀_fibre_constants_of_cylinderMaps`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration InfinityCat.RelativeNerve
open CoherentNerve (vertexOf homsFrom nerveToCoherent)
open LanglandsStatement.FormalLine (SheetsOf)
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

namespace DerivedGeometry

/-- The two levels of an arrow. -/
abbrev ArrowIndex : Type (u + 1) :=
  ULiftHom.{u} (InducedCategory (Fin 2) (ULift.down.{u + 1, 0} (α := Fin 2)))

/-- The two levels, in the universe of families of models. -/
def levelsUp : Fin 2 ⥤ ArrowIndex.{u} :=
  ({ obj := ULift.up
     map := fun f ↦ InducedCategory.homMk f } :
    Fin 2 ⥤ InducedCategory (Fin 2) (ULift.down.{u + 1, 0} (α := Fin 2))) ⋙ ULiftHom.up

/-- The edge from the start to the end. -/
def levelsEdge : (Δ[1] : SSet.{u + 1}) ⟶ nerve ArrowIndex.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁
    (levelsUp.{u}.map
      (homOfLE (Fin.zero_le (1 : Fin 2)))))

/-- The cylinder of the levels. -/
def modelsEdge : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve ArrowIndex.{u} :=
  snd _ _ ≫ levelsEdge

/-- The levels and the objects of a category, one universe up. -/
abbrev Levels (C : Type (u + 1)) [Category.{u} C] : Type (u + 1) :=
  AsSmall.{u + 1} (ArrowIndex.{u} × C)

/-- The cylinder on the nerve of a category, as chains in its product with the levels. -/
def indexCylinder (C : Type (u + 1)) [Category.{u} C] :
    nerve (AsSmall.{u + 1} C) ⊗ Δ[1] ⟶ (nerve (Levels C) : SSet.{u + 1}) :=
  lift (snd _ _ ≫ levelsEdge) (fst _ _ ≫ (nerveAsSmallDownIso C).hom) ≫
    (nerveProdIso _ _).inv ≫ (nerveAsSmallDownIso _).inv

variable {k : Type u} [Field k] {A B : CommDGAlgCat.{u} k} (p : A ⟶ B)

/-- A map of dg algebras as a diagram on the levels. -/
def arrowModel : ArrowIndex.{u} ⥤ CommDGAlgCat.{u} k :=
  ULiftHom.down ⋙ inducedFunctor _ ⋙ ComposableArrows.mk₁ p

variable [Algebra ℚ k] {F : CommAlgCat.{u} k ⥤ Type u}
  {c : ∀ R : CommAlgCat.{u} k, F.obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : F.obj R),
    c S (F.map f p) = f.hom (c R p))

/-- The nerve of the points with sheets, one universe up. -/
abbrev sheetsNerve : SSet.{u + 1} := nerve (SheetsOf (coordinateSheets hmap))

/-- The models and algebras of the levels and points. -/
def pointsModels :
    ArrowIndex.{u} × CoordinatePoints hmap ⥤ ArrowIndex.{u} × RanContractible.Algebras k :=
  (𝟭 ArrowIndex.{u}).prod (sheetsAlgebras hmap)

/-- The tensor products of the resolutions, among semifree algebras. -/
def tensorIndex : Levels (CoordinatePoints hmap) ⥤ SemifreeIndex k :=
  AsSmall.down ⋙ ObjectProperty.lift (fun A : CommDGAlgCat.{u} k => IsSemifree A)
    (pointsModels hmap ⋙ tensorModels (resolvedModels (arrowModel p)))
    (fun _ => isSemifree_tensorModels _ (isSemifree_resolvedModels _) _) ⋙ AsSmall.up

variable (R : (semifreeAlgebras k).Obj)

/-- The maps out of `R` into the tensor products of the points with the two algebras. -/
def cylinderMaps : Levels (CoordinatePoints hmap) ⥤ SSet.{u + 1} :=
  mapsDiagram R.1 (AsSmall.down ⋙ pointsModels hmap ⋙ discreteTensorModels (arrowModel p))

/-- The maps into the resolutions, projected. -/
def toCylinderMaps :
    tensorIndex p hmap ⋙ semifreeIndexFamily k ⋙ homsFrom R ⟶ cylinderMaps p hmap R where
  app j := SSet.uliftFunctor.{u + 1, u}.map
    (mapsPostcomp R.1 ((tensorResolutionProj (arrowModel p)).app
      ((pointsModels hmap).obj (AsSmall.down.obj j))))
  naturality i j f := by
    refine (SSet.uliftFunctor.{u + 1, u}.map_comp _ _).symm.trans (Eq.trans ?_
      (SSet.uliftFunctor.{u + 1, u}.map_comp _ _))
    refine congrArg SSet.uliftFunctor.{u + 1, u}.map ?_
    refine (congrArg (· ≫ _) (eHomWhiskerLeft_homOfMap R _)).trans ?_
    refine (mapsPostcomp_comp _ _).symm.trans ?_
    exact (congrArg (mapsPostcomp R.1) ((tensorResolutionProj (arrowModel p)).naturality _)).trans
      (mapsPostcomp_comp _ _)

variable (u : ((semifreeIndexFamily k ⋙ homsFrom R).obj (groundIndex k)) _⦋0⦌)

/-- The constants of a point of `R`. -/
def cylinderConstant :
    (Functor.const (Levels (CoordinatePoints hmap))).obj Δ[0] ⟶ cylinderMaps p hmap R :=
  (Functor.const _).map (SSet.const (X := (Δ[0] : SSet.{u + 1})) u) ≫
    restrictConstant (tensorIndex p hmap) (semifreeIndexFamily k ⋙ homsFrom R)
      (initialConstant (semifreeIndexFamily k ⋙ homsFrom R) (isInitialGroundIndex k)) ≫
    toCylinderMaps p hmap R

/-- The constants of a point of `R` among the maps into the resolutions. -/
abbrev indexConstant :
    (Functor.const (Levels (CoordinatePoints hmap))).obj Δ[0] ⟶
      tensorIndex p hmap ⋙ semifreeIndexFamily k ⋙ homsFrom R :=
  (Functor.const _).map (SSet.const (X := (Δ[0] : SSet.{u + 1})) u) ≫
    restrictConstant (tensorIndex p hmap) (semifreeIndexFamily k ⋙ homsFrom R)
      (initialConstant (semifreeIndexFamily k ⋙ homsFrom R) (isInitialGroundIndex k))

/-- The diagram of the strict sections in animated algebras. -/
abbrev strictBase : nerve (SemifreeIndex k) ⟶ (animatedAlgebras k : SSet.{u + 1}) :=
  nerveToCoherent (semifreeIndexFamily k) ≫ toAnimated k

/-- The cylinder of the tensor products, among semifree algebras. -/
abbrev strictCylinder : sheetsNerve hmap ⊗ Δ[1] ⟶ nerve (SemifreeIndex k) :=
  indexCylinder (CoordinatePoints hmap) ≫ nerveMap (tensorIndex p hmap)

/-- The end of the cylinder of the tensor products. -/
abbrev strictEnd : sheetsNerve hmap ⟶ nerve (SemifreeIndex k) :=
  (SSet.ι₁ ≫ indexCylinder (CoordinatePoints hmap)) ≫ nerveMap (tensorIndex p hmap)

/-- The path of models of the map. -/
abbrev modelsCylinder : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ animatedAlgebras k :=
  modelsEdge ≫ modelsPoints (resolvedModels (arrowModel p)) (isSemifree_resolvedModels _)

/-- The maps out of `R` into the values are Kan complexes. -/
theorem kanComplex_cylinderMaps (i : Levels (CoordinatePoints hmap)) :
    SSet.KanComplex ((cylinderMaps p hmap R).obj i) :=
  (SSet.Ulift.kanComplex_iff _).2 (kanComplex_mapsUnderForms _ R.2)

namespace Prestack

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (σ : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶
    (Spec ((toAnimated k).app _ (vertexOf R))).obj)

include hT in
/-- **Strict sections as maps to the affine prestack.**  The sections of the maps into the
resolutions over the cylinder and its end map by weak equivalences to the maps to the affine
prestack over them, the constants of one point to the values of the section. -/
theorem exists_fromStrictSections :
    let W := (Spec ((toAnimated k).app _ (vertexOf R))).obj
    let G := tensorIndex p hmap ⋙ semifreeIndexFamily k ⋙ homsFrom R
    let P := indexCylinder (CoordinatePoints hmap)
    ∃ (u : ((semifreeIndexFamily k ⋙ homsFrom R).obj (groundIndex k)) _⦋0⦌)
      (f : mapOver P (Export.relativeNerve.proj G) ⟶
        mapOver (strictCylinder p hmap ≫ strictBase) W.hom)
      (g : mapOver (SSet.ι₁ ≫ P) (Export.relativeNerve.proj G) ⟶
        mapOver (strictEnd p hmap ≫ strictBase) W.hom),
      HigherCat.IsWeakEquivalence f ∧ HigherCat.IsWeakEquivalence g ∧
      mapOver.precomp SSet.ι₁ rfl (Export.relativeNerve.proj G) ≫ g =
        f ≫ mapOver.precomp SSet.ι₁ (by simp only [Category.assoc]) W.hom ∧
      SSet.mapπ₀ f (SSet.π₀.mk (SSet.yonedaEquiv
          (constantSectionsOn (indexConstant p hmap R u) P))) =
        SSet.π₀.mk (sectionCylinderPoint σ (strictCylinder p hmap ≫ strictBase)) ∧
      SSet.mapπ₀ g (SSet.π₀.mk (SSet.yonedaEquiv
          (constantSectionsOn (indexConstant p hmap R u) (SSet.ι₁ ≫ P)))) =
        SSet.π₀.mk (sectionCylinderPoint σ (strictEnd p hmap ≫ strictBase)) := by
  intro W G P
  have := animatedAlgebras.quasicategory k
  obtain ⟨Φ, hΦ, hΦw, u, hu⟩ := exists_constantSections_mk_eq hT R σ
  let H := semifreeIndexFamily k ⋙ homsFrom R
  let r {L : SSet.{u + 1}} (q : L ⟶ nerve _) :=
    (mapOverIsoOfIsPullback (isPullback_reindex (tensorIndex p hmap) H) q).hom ≫
      mapOver.postcomp (q ≫ nerveMap (tensorIndex p hmap)) Φ hΦ ≫
        (mapOverIsoOfIsPullback (IsPullback.of_hasPullback W.hom strictBase)
          (q ≫ nerveMap (tensorIndex p hmap))).hom
  have hr : ∀ {L : SSet.{u + 1}} (q : L ⟶ nerve _), HigherCat.IsWeakEquivalence (r q) := fun q =>
    (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((hΦw _).comp (HigherCat.isWeakEquivalence_of_isIso _))
  have hc : ∀ {L : SSet.{u + 1}} (q : L ⟶ nerve _),
      SSet.mapπ₀ (r q) (SSet.π₀.mk (SSet.yonedaEquiv
          (constantSectionsOn (indexConstant p hmap R u) q))) =
        SSet.π₀.mk (sectionCylinderPoint σ ((q ≫ nerveMap (tensorIndex p hmap)) ≫ strictBase)) := by
    intro L q
    rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (hu _)
    refine congrArg _ (Eq.trans ?_ ((congrArg SSet.yonedaEquiv (SSet.const_comp _ _)).trans
      (SSet.yonedaEquiv_const _)))
    refine congrArg SSet.yonedaEquiv ?_
    simp only [r, indexConstant, ← comp_constantSectionsOn, Category.assoc]
    rw [reassoc_of% constantSectionsOn_reindex]
  let Z {L : SSet.{u + 1}} (q : L ⟶ nerve _) := q ≫ nerveMap (tensorIndex p hmap)
  let P' := SSet.ι₁ ≫ P
  refine ⟨u, r P, r P', hr P, hr P', ?_, hc P, hc P'⟩
  have e₁ := mapOverIsoOfIsPullback_precomp (isPullback_reindex (tensorIndex p hmap) H)
    SSet.ι₁ (rfl : SSet.ι₁ ≫ P = P')
  have e₂ := mapOverIsoOfIsPullback_precomp (IsPullback.of_hasPullback W.hom strictBase)
    (SSet.ι₁ : sheetsNerve hmap ⟶ _) (show SSet.ι₁ ≫ Z P = Z P' from (Category.assoc _ _ _).symm)
  have e₃ := mapOver.postcomp_precomp (SSet.ι₁ : sheetsNerve hmap ⟶ _)
    (show SSet.ι₁ ≫ Z P = Z P' from (Category.assoc _ _ _).symm) Φ hΦ
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) e₃.symm)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e₂).trans (Category.assoc _ _ _).symm)))).trans
      (Category.assoc _ _ _).symm))

omit R in
/-- The resolved points of the cylinder are the tensor products. -/
theorem sectionsBase_modelsEdge (φ : sheetsNerve hmap ⟶
      (resolvedDiagram (ClassicalPrestack.ofFunctor F).deRham).left)
    (hφb : φ ≫ resolvedDiagramBase _ = (nerveAsSmallDownIso _).hom ≫
      nerveMap (sheetsAlgebras hmap)) :
    let K₀ := resolvedDiagram (ClassicalPrestack.ofFunctor F).deRham
    ((φ ▷ Δ[1]) ≫ lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _) :
        sheetsNerve hmap ⊗ Δ[1] ⟶ ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ K₀.left) ≫
      tensorArrowLeft (T := Over.mk (modelsCylinder p)) (K := K₀) (resolvedModels (arrowModel p))
          (isSemifree_resolvedModels _) modelsEdge (resolvedDiagramBase _) ≫
        InfinityCat.arrowTarget (animatedAlgebras k) =
      strictCylinder p hmap ≫ strictBase := by
  intro K₀
  rw [tensorArrowLeft_target]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ modelsPoints (tensorModels (resolvedModels (arrowModel p)))
    (isSemifree_tensorModels _ (isSemifree_resolvedModels _)))
    (?_ : _ = indexCylinder (CoordinatePoints hmap) ≫ (nerveAsSmallDownIso _).hom ≫
      nerveMap (pointsModels hmap))).trans rfl
  have h₁ : ((φ ▷ Δ[1]) ≫ lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _) :
      sheetsNerve hmap ⊗ Δ[1] ⟶ ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ K₀.left) ≫
      (modelsEdge ⊗ₘ resolvedDiagramBase _) = lift (snd _ _ ≫ levelsEdge)
        (fst _ _ ≫ (nerveAsSmallDownIso (CoordinatePoints hmap)).hom ≫
          nerveMap (sheetsAlgebras hmap)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [modelsEdge]) (by simp [K₀, hφb])
  rw [pairPoints, ← Category.assoc]
  erw [h₁]
  rfl

variable (hloc : ∀ V : Over (DGAlgebra k), SSet.leftFibrations V.hom → SSet.IsLocalAlong
    (Over.homMk (Limits.pullback.fst (dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham)
        (RanContractible.resolutionPoints k)) :
      Over.mk (Limits.pullback.fst (dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham)
          (RanContractible.resolutionPoints k) ≫
        dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham) ⟶
        Over.mk (dgPoints.algebra (ClassicalPrestack.ofFunctor F).deRham)) V)

include hT hloc in
omit R in
/-- Families over a point of the levels are sections. -/
theorem isWeakEquivalence_chartSections_levels
    (ρ : SSet.ArrowRetraction.arrowTriples
        (ClassicalPrestack.ofFunctor F).deRham.proj (𝟙 _) ⟶
      (ClassicalPrestack.ofFunctor F).deRham.points)
    (hρ : ρ ≫ (ClassicalPrestack.ofFunctor F).deRham.proj =
      SSet.ArrowRetraction.arrowTriples.hom _ (𝟙 _))
    (hρc : SSet.ArrowRetraction.constTriple
        (ClassicalPrestack.ofFunctor F).deRham.proj (𝟙 _) ≫ ρ = Limits.pullback.fst _ (𝟙 _))
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : SSet.leftFibrations W.hom)
    (t : (Δ[0] : SSet.{u + 1}) ⟶ nerve ArrowIndex.{u})
    {f : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k}
    (ht : t ≫ modelsPoints (resolvedModels (arrowModel p)) (isSemifree_resolvedModels _) = f) :
    HigherCat.IsWeakEquivalence (chartSections (ClassicalPrestack.ofFunctor F).deRham
      (resolvedModels (arrowModel p)) (isSemifree_resolvedModels _) ρ hρ
      (T := Over.mk f) t ht W) := by
  subst ht
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective t
  obtain ⟨d, rfl⟩ := (nerveEquiv (C := ArrowIndex.{u})).symm.surjective v
  let Y := (ClassicalPrestack.ofFunctor F).deRham
  let Q := resolvedModels (arrowModel p)
  let hQ := isSemifree_resolvedModels (arrowModel p)
  have key : ∀ (a : (Δ[0] : SSet.{u + 1}) ⟶ nerve ArrowIndex.{u})
      (f : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k) (ha : a ≫ modelsPoints Q hQ = f)
      (b : (Δ[0] : SSet.{u + 1}) ⟶ nerve ArrowIndex.{u}), a = b →
      HigherCat.IsWeakEquivalence (chartSections Y Q hQ ρ hρ (T := Over.mk f) a ha W) →
      HigherCat.IsWeakEquivalence
        (chartSections Y Q hQ ρ hρ (T := Over.mk (b ≫ modelsPoints Q hQ)) b rfl W) := by
    intro a f ha b hab hw
    subst ha hab
    exact hw
  exact key _ _ (SSet.const_comp _ _) _ (SSet.yonedaEquiv_symm_zero _).symm
    (isWeakEquivalence_chartSections Y Q hQ ρ hρ W hT hρc hW d hloc)

include hT hloc in
omit R in
/-- **Families over a map of models as maps over the cylinder of tensor products**, by weak
equivalences on the cylinder and its end that take the constant families of each section to its
values. -/
theorem exists_toStrictCylinder {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom) :
    let K := modelsCylinder p
    let Y := (ClassicalPrestack.ofFunctor F).deRham
    ∃ (f : mapOver K (mappingFibration Y.obj W).hom ⟶
        mapOver (strictCylinder p hmap ≫ strictBase) W.hom)
      (g : mapOver (SSet.ι₁ ≫ K) (mappingFibration Y.obj W).hom ⟶
        mapOver (strictEnd p hmap ≫ strictBase) W.hom),
      HigherCat.IsWeakEquivalence f ∧ HigherCat.IsWeakEquivalence g ∧
      mapOver.precomp SSet.ι₁ rfl (mappingFibration Y.obj W).hom ≫ g =
        f ≫ mapOver.precomp SSet.ι₁ (by simp only [Category.assoc]) W.hom ∧
      ∀ σ' : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ W,
        f.app _ (sectionCylinderPoint (constantsSection Y.obj σ') K) =
          sectionCylinderPoint σ' (strictCylinder p hmap ≫ strictBase) ∧
        g.app _ (sectionCylinderPoint (constantsSection Y.obj σ') (SSet.ι₁ ≫ K)) =
          sectionCylinderPoint σ' (strictEnd p hmap ≫ strictBase) := by
  intro K Y
  have := animatedAlgebras.quasicategory k
  obtain ⟨ρ, hρ, hρc⟩ := exists_transport (N := Y.obj) Y.property
  obtain ⟨φ, hφ, hφb⟩ := exists_sheetsIndex hmap
  let Q := resolvedModels (arrowModel p)
  let hQ := isSemifree_resolvedModels (arrowModel p)
  let T : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk K
  let T' : Over (animatedAlgebras k : SSet.{u + 1}) := Over.mk (SSet.ι₁ ≫ K)
  let j : T' ⟶ T := Over.homMk SSet.ι₁ rfl
  let K₀ := resolvedDiagram Y
  let base := tensorArrowLeft (T := T) (K := K₀) Q hQ modelsEdge (resolvedDiagramBase Y) ≫
    InfinityCat.arrowTarget (animatedAlgebras k)
  let base' := tensorArrowLeft (T := T') (K := K₀) Q hQ (SSet.ι₁ ≫ modelsEdge)
    (resolvedDiagramBase Y) ≫ InfinityCat.arrowTarget (animatedAlgebras k)
  let e : sheetsNerve hmap ⊗ Δ[1] ⟶ T.left ⊗ K₀.left :=
    (φ ▷ Δ[1]) ≫ lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)
  let e' : sheetsNerve hmap ⟶ T'.left ⊗ K₀.left :=
    φ ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have heι : SSet.ι₁ ≫ e = e' ≫ (SSet.ι₁ ▷ K₀.left) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
    · simp [e, e', T, T']
    · simp [e, e', T, T']
  have hbase : e ≫ base = strictCylinder p hmap ≫ strictBase := sectionsBase_modelsEdge p hmap φ hφb
  have hj : (SSet.ι₁ ▷ K₀.left) ≫ base = base' :=
    whiskerRight_sectionsBase Y Q hQ (T := T) (T' := T') modelsEdge SSet.ι₁ _ rfl
  have hbase' : e' ≫ base' = strictEnd p hmap ≫ strictBase :=
    (congrArg (e' ≫ ·) hj.symm).trans (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ base) heι.symm).trans ((Category.assoc _ _ _).trans
        (congrArg (SSet.ι₁ ≫ ·) hbase)))).trans (by simp only [Category.assoc]))
  have hΔ : SSet.Quasicategory (Δ[1] : SSet.{u + 1}) :=
    InfinityCat.quasicategory_of_iso (SSet.stdSimplex.isoNerve 1).symm
  let ie : K₀.left ⊗ Δ[1] ≅ ((Δ[0] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ K₀.left :=
    { hom := lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)
      inv := lift (snd _ _) (fst _ _ ≫ snd _ _)
      hom_inv_id := by refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      inv_hom_id := by
        refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;> simp }
  let ie' : K₀.left ≅ (Δ[0] : SSet.{u + 1}) ⊗ K₀.left :=
    { hom := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
      inv := snd _ _
      hom_inv_id := lift_snd _ _
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp) }
  have he : HigherCat.IsWeakEquivalence (mapOver.precomp e hbase W.hom) := by
    refine mapOver.isWeakEquivalence_precomp_of_isEquivalence hW ?_ hbase
    have h := (hφ.whiskerRight Δ[1]).iso_comp_iso (Iso.refl _) ie
    rw [Iso.refl_hom, Category.id_comp] at h
    exact h
  have he' : HigherCat.IsWeakEquivalence (mapOver.precomp e' hbase' W.hom) := by
    refine mapOver.isWeakEquivalence_precomp_of_isEquivalence hW ?_ hbase'
    have h := hφ.iso_comp_iso (Iso.refl _) ie'
    rw [Iso.refl_hom, Category.id_comp] at h
    exact h
  let f := chartSections Y Q hQ ρ hρ (T := T) modelsEdge rfl W
  let g := chartSections Y Q hQ ρ hρ (T := T') (SSet.ι₁ ≫ modelsEdge) (Category.assoc _ _ _) W
  have sq : mapOver.precomp (SSet.ι₁ ▷ K₀.left) hj W.hom ≫ mapOver.precomp e' hbase' W.hom =
      mapOver.precomp e hbase W.hom ≫ mapOver.precomp SSet.ι₁ (by simp only [Category.assoc])
        W.hom := by
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact InfinityCat.LeftLocalization.precomp_congr heι.symm _ _
  have sq' : mapOver.precomp j.left (Over.w j) (mappingFibration Y.obj W).hom ≫ g =
      f ≫ mapOver.precomp (SSet.ι₁ ▷ K₀.left) hj W.hom :=
    chartSections_natural Y Q hQ ρ hρ (T := T) modelsEdge rfl W j
  refine ⟨f ≫ mapOver.precomp e hbase W.hom, g ≫ mapOver.precomp e' hbase' W.hom,
    (isWeakEquivalence_chartSections_cylinder Y Q hQ ρ hρ modelsEdge W hW
      (isWeakEquivalence_chartSections_levels p hT hloc ρ hρ hρc hW _ rfl)).comp he,
    (isWeakEquivalence_chartSections_levels p hT hloc ρ hρ hρc hW (SSet.ι₁ ≫ modelsEdge)
      (Category.assoc _ _ _ : _ = SSet.ι₁ ≫ K)).comp he', ?_, fun σ' => ⟨?_, ?_⟩⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq').trans
      ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) sq).trans (Category.assoc _ _ _).symm)))
  · exact (congrArg ((mapOver.precomp e hbase W.hom).app _)
      (toSections_constantsSection σ' ρ hρ (resolvedDiagramPoint Y) _ _ _ _ _)).trans
        (precomp_sectionCylinderPoint σ' e hbase)
  · exact (congrArg ((mapOver.precomp e' hbase' W.hom).app _)
      (toSections_constantsSection σ' ρ hρ (resolvedDiagramPoint Y) _ _ _ _ _)).trans
        (precomp_sectionCylinderPoint σ' e' hbase')

include hT hloc in
/-- **Families over a map of models are constant at the end up to a connected space** when the
strict sections are. -/
theorem subsingleton_π₀_fibre_constants_of_cylinderMaps
    (hν : ∀ j, HigherCat.IsWeakEquivalence ((toCylinderMaps p hmap R).app j))
    (h : ∀ u, Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ rfl (Export.relativeNerve.proj (cylinderMaps p hmap R)) :
        mapOver (indexCylinder (CoordinatePoints hmap)) _ ⟶ _)
      (constantSectionsOn (cylinderConstant p hmap R u)
        (SSet.ι₁ ≫ indexCylinder (CoordinatePoints hmap)))))) :
    let K := modelsCylinder p
    let Y := (ClassicalPrestack.ofFunctor F).deRham
    let W := (Spec ((toAnimated k).app _ (vertexOf R))).obj
    Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ (rfl : SSet.ι₁ ≫ K = _) (mappingFibration Y.obj W).hom)
      (SSet.const (X := Δ[0])
        (sectionCylinderPoint (constantsSection Y.obj σ) (SSet.ι₁ ≫ K))))) := by
  intro K Y W
  have := animatedAlgebras.quasicategory k
  have : SSet.KanComplex (Δ[0] : SSet.{u + 1}) := HigherCat.kanComplex_stdSimplex_zero
  have hW : SSet.leftFibrations W.hom := (Spec ((toAnimated k).app _ (vertexOf R))).2
  obtain ⟨u, r, r', hr, hr', sq₂, -, hu⟩ := exists_fromStrictSections p hmap R hT σ
  obtain ⟨f, g, hf, hg, sq₃, hcs⟩ := exists_toStrictCylinder p hmap hT hloc hW
  obtain ⟨-, hc⟩ := hcs σ
  let G := tensorIndex p hmap ⋙ semifreeIndexFamily k ⋙ homsFrom R
  have hG : ∀ i, SSet.KanComplex (G.obj i) := fun i => (SSet.Ulift.kanComplex_iff _).2
    (kanComplex_mapsUnderForms ((semifreeIndexFamily k).obj ((tensorIndex p hmap).obj i)).1 R.2)
  have hGl : SSet.leftFibrations (Export.relativeNerve.proj G) :=
    InfinityCat.Monadicity.leftFibrations_proj G hG
  have hCl : SSet.leftFibrations (Export.relativeNerve.proj (cylinderMaps p hmap R)) :=
    InfinityCat.Monadicity.leftFibrations_proj _ (kanComplex_cylinderMaps p hmap R)
  have hM : SSet.leftFibrations (mappingFibration Y.obj W).hom :=
    mappingFibration.leftFibrations_hom hW
  let P := indexCylinder (CoordinatePoints hmap)
  let P' := SSet.ι₁ ≫ P
  have := hGl.kanComplex_mapOver P
  have := hGl.kanComplex_mapOver P'
  have := hCl.kanComplex_mapOver P
  have := hCl.kanComplex_mapOver P'
  have := hW.kanComplex_mapOver (strictCylinder p hmap ≫ strictBase)
  have := hW.kanComplex_mapOver (strictEnd p hmap ≫ strictBase)
  have := hM.kanComplex_mapOver K
  have := hM.kanComplex_mapOver (SSet.ι₁ ≫ K)
  have : Mono (SSet.ι₁ : sheetsNerve hmap ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
  have : Mono (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ _ ⊗ Δ[1]) := mono_of_mono_fac (SSet.ι₁_fst _)
  have := hM.fibration_precomp (SSet.ι₁ : (Δ[0] : SSet.{u + 1}) ⟶ _) (rfl : _ = SSet.ι₁ ≫ K)
  have := hGl.fibration_precomp (SSet.ι₁ : sheetsNerve hmap ⟶ _) (rfl : _ = P')
  have := hCl.fibration_precomp (SSet.ι₁ : sheetsNerve hmap ⟶ _) (rfl : _ = P')
  have := hW.fibration_precomp (SSet.ι₁ : sheetsNerve hmap ⟶ _)
    ((by simp only [Category.assoc]) :
      SSet.ι₁ ≫ strictCylinder p hmap ≫ strictBase = strictEnd p hmap ≫ strictBase)
  have hpost : ∀ {L : SSet.{u + 1}} (q : L ⟶ nerve _), HigherCat.IsWeakEquivalence
      (mapOver.postcomp q (Monadicity.nerveMapNat (toCylinderMaps p hmap R))
        (Monadicity.nerveMapNat_proj _)) := fun q =>
    Monadicity.isWeakEquivalence_postcomp_nerveMapNat hG (kanComplex_cylinderMaps p hmap R) hν q
  have := h u
  let c₀ := constantSectionsOn (indexConstant p hmap R u) P'
  have h₁ : Subsingleton (SSet.π₀ (Limits.pullback (mapOver.precomp SSet.ι₁ rfl
      (Export.relativeNerve.proj G) : mapOver P _ ⟶ mapOver P' _) c₀)) :=
    subsingleton_π₀_fibre_of_square (hpost P) (hpost P')
      (mapOver.postcomp_precomp SSet.ι₁ rfl (Monadicity.nerveMapNat (toCylinderMaps p hmap R))
        (Monadicity.nerveMapNat_proj _)).symm
      (b' := constantSectionsOn (cylinderConstant p hmap R u) P')
      ((constantSectionsOn_postcomp _ P' (toCylinderMaps p hmap R)).trans
        (congrArg (fun c => constantSectionsOn c P') (Category.assoc _ _ _)))
  have h₂ := HigherCat.subsingleton_π₀_fibre_map hr hr' sq₂ c₀
  have h₃ : Subsingleton (SSet.π₀ (Limits.pullback
      (mapOver.precomp SSet.ι₁ (by simp only [Category.assoc]) W.hom :
        mapOver (strictCylinder p hmap ≫ strictBase) W.hom ⟶
          mapOver (strictEnd p hmap ≫ strictBase) W.hom)
      (SSet.const (X := Δ[0])
        (sectionCylinderPoint σ (strictEnd p hmap ≫ strictBase))))) :=
    HigherCat.subsingleton_π₀_fibre_of_π₀_eq (b := c₀ ≫ r') (by
      rw [SSet.yonedaEquiv_comp, ← SSet.mapπ₀_mk, hu, SSet.yonedaEquiv_const])
  exact subsingleton_π₀_fibre_of_square hf hg sq₃
    ((SSet.const_comp _ _).trans (congrArg SSet.const hc))

include hT hloc in
/-- **Families over a map of models that end at a constant one have two components** when the
strict sections do. -/
theorem nontrivial_π₀_fibre_constants_of_cylinderMaps
    (hν : ∀ j, HigherCat.IsWeakEquivalence ((toCylinderMaps p hmap R).app j))
    (h : ∀ u,
      let q := SSet.mapπ₀ (mapOver.precomp SSet.ι₁ rfl
        (Export.relativeNerve.proj (cylinderMaps p hmap R)) :
          mapOver (indexCylinder (CoordinatePoints hmap)) _ ⟶ _)
      (q ⁻¹' {q (SSet.π₀.mk (SSet.yonedaEquiv (constantSectionsOn
        (cylinderConstant p hmap R u) (indexCylinder (CoordinatePoints hmap)))))}).Nontrivial) :
    let K := modelsCylinder p
    let Y := (ClassicalPrestack.ofFunctor F).deRham
    let W := (Spec ((toAnimated k).app _ (vertexOf R))).obj
    let q := SSet.mapπ₀ (mapOver.precomp SSet.ι₁ (rfl : SSet.ι₁ ≫ K = _)
      (mappingFibration Y.obj W).hom)
    (q ⁻¹' {q (SSet.π₀.mk (sectionCylinderPoint (constantsSection Y.obj σ) K))}).Nontrivial := by
  intro K Y W q
  have hW : SSet.leftFibrations W.hom := (Spec ((toAnimated k).app _ (vertexOf R))).2
  obtain ⟨u, r, r', hr, hr', sq₂, hu, -⟩ := exists_fromStrictSections p hmap R hT σ
  obtain ⟨f, g, hf, hg, sq₃, hcs⟩ := exists_toStrictCylinder p hmap hT hloc hW
  obtain ⟨hc, -⟩ := hcs σ
  let G := tensorIndex p hmap ⋙ semifreeIndexFamily k ⋙ homsFrom R
  have hG : ∀ i, SSet.KanComplex (G.obj i) := fun i => (SSet.Ulift.kanComplex_iff _).2
    (kanComplex_mapsUnderForms ((semifreeIndexFamily k).obj ((tensorIndex p hmap).obj i)).1 R.2)
  have hpost : ∀ {L : SSet.{u + 1}} (q : L ⟶ nerve _), HigherCat.IsWeakEquivalence
      (mapOver.postcomp q (Monadicity.nerveMapNat (toCylinderMaps p hmap R))
        (Monadicity.nerveMapNat_proj _)) := fun q =>
    Monadicity.isWeakEquivalence_postcomp_nerveMapNat hG (kanComplex_cylinderMaps p hmap R) hν q
  let P := indexCylinder (CoordinatePoints hmap)
  have h₁ := HigherCat.nontrivial_π₀_fibre_comap
    (mapOver.postcomp_precomp SSet.ι₁ rfl (Monadicity.nerveMapNat (toCylinderMaps p hmap R))
      (Monadicity.nerveMapNat_proj _)).symm
    (a := SSet.π₀.mk (SSet.yonedaEquiv (constantSectionsOn (indexConstant p hmap R u) P))) ?_
    (hpost P).bijective_mapπ₀.2 (hpost _).bijective_mapπ₀.1 (h u)
  · exact HigherCat.nontrivial_π₀_fibre_comap sq₃
      ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hc)) hf.bijective_mapπ₀.2
      hg.bijective_mapπ₀.1
      (HigherCat.nontrivial_π₀_fibre_map sq₂ hu hr.bijective_mapπ₀.1 h₁)
  · rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun m => SSet.π₀.mk (SSet.yonedaEquiv m))
      ((constantSectionsOn_postcomp _ P (toCylinderMaps p hmap R)).trans
        (congrArg (fun c => constantSectionsOn c P) (Category.assoc _ _ _)))

end Prestack

end DerivedGeometry

end
