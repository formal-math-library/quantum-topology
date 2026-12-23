import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.InfinityCat.SectionsOfUniversal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsNatural
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsTensor

/-!
# Sections over the resolved points of a chart

A prestack has a diagram of points over the resolutions of the algebras of finite type.  When dg
algebras model animated algebras and restriction to this diagram is local for maps of dg points,
as for the de Rham prestack of a chart, maps into the mapping object of the prestack and a left
fibration `W` are sections of `W` over tensor products with the resolutions.  This is natural in
`W`, and up to homotopy in the prestack.

## Main definitions

* `DerivedGeometry.Prestack.resolvedDiagram`, with `resolvedDiagramPoint` and
  `resolvedDiagramMap`.
* `DerivedGeometry.Prestack.chartSections`: the map to sections over tensor products.

## Main results

* `DerivedGeometry.Prestack.isLocalAlong_resolvedDiagramPoint`.
* `DerivedGeometry.Prestack.isWeakEquivalence_chartSections`.
* `DerivedGeometry.Prestack.chartSections_postcomp`,
  `DerivedGeometry.Prestack.exists_homotopy_chartSections_precomp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D]
  {T K K' : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Pairs of points are natural in the second point. -/
theorem whiskerLeft_pairPoints (t : T.left ⟶ nerve D)
    (b : K.left ⟶ nerve (RanContractible.Algebras k)) (j : K'.left ⟶ K.left) :
    (T.left ◁ j) ≫ pairPoints t b = pairPoints t (j ≫ b) :=
  rfl

/-- Pairs of points are natural in the first point. -/
theorem whiskerRight_pairPoints (t : T.left ⟶ nerve D)
    (b : K.left ⟶ nerve (RanContractible.Algebras k)) {T' : Over (animatedAlgebras k : SSet.{u + 1})}
    (j : T'.left ⟶ T.left) :
    (j ▷ K.left) ≫ pairPoints t b = pairPoints (j ≫ t) b :=
  rfl

attribute [reassoc] whiskerLeft_pairPoints whiskerRight_pairPoints

end DerivedGeometry

namespace DerivedGeometry.Prestack

open RanContractible CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] (Y : Prestack k)

/-- The points of a prestack over the resolutions of the algebras of finite type, over animated
algebras. -/
def resolvedDiagram : Over (animatedAlgebras k : SSet.{u + 1}) :=
  Over.mk (pullback.snd (dgPoints.algebra Y) (resolutionPoints k) ≫ resolutionPoints k ≫
    toAnimated k)

/-- The algebra of finite type of a point of the diagram. -/
def resolvedDiagramBase : (resolvedDiagram Y).left ⟶ nerve (Algebras k) :=
  pullback.snd (dgPoints.algebra Y) (resolutionPoints k)

/-- The diagram lies over its algebras. -/
theorem resolvedDiagramBase_hom :
    resolvedDiagramBase Y ≫ resolutionPoints k ≫ toAnimated k = (resolvedDiagram Y).hom :=
  rfl

/-- The points of the diagram, as points of the prestack. -/
def resolvedDiagramPoint : resolvedDiagram Y ⟶ Y.obj :=
  Over.homMk (pullback.fst (dgPoints.algebra Y) (resolutionPoints k) ≫
      (dgPoints Y).ι ≫ fst _ _)
    ((Category.assoc _ _ _).trans
      ((congrArg (pullback.fst _ _ ≫ ·) (isPullback_dgPoints Y).w).trans
        (pullback.condition_assoc _)))

/-- The diagram is functorial in the prestack. -/
def resolvedDiagramMap {Y' Y : Prestack k} (f : Y' ⟶ Y) :
    resolvedDiagram Y' ⟶ resolvedDiagram Y :=
  Over.homMk (pullback.lift
      (pullback.fst (dgPoints.algebra Y') (resolutionPoints k) ≫ dgPointsMap f)
      (pullback.snd (dgPoints.algebra Y') (resolutionPoints k))
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (dgPointsMap_algebra f))).trans
        pullback.condition))
    (pullback.lift_snd_assoc _ _ _ _)

/-- The map of diagrams keeps the algebras of finite type. -/
theorem resolvedDiagramMap_base {Y' Y : Prestack k} (f : Y' ⟶ Y) :
    (resolvedDiagramMap f).left ≫ resolvedDiagramBase Y = resolvedDiagramBase Y' :=
  pullback.lift_snd _ _ _

/-- The map of diagrams covers the map of prestacks. -/
theorem resolvedDiagramPoint_natural {Y' Y : Prestack k} (f : Y' ⟶ Y) :
    resolvedDiagramPoint Y' ≫ f.hom = resolvedDiagramMap f ≫ resolvedDiagramPoint Y := by
  refine Over.OverMorphism.ext ?_
  let a := pullback.fst (dgPoints.algebra Y') (resolutionPoints k)
  have e : dgPointsMap f ≫ (dgPoints Y).ι ≫ fst _ _ =
      ((dgPoints Y').ι ≫ fst _ _) ≫ Hom.points f := by
    rw [dgPointsMap, SSet.Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
      Category.assoc]
  exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) e.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _).symm).trans
      (Category.assoc _ _ _))))

/-- When dg algebras model animated algebras, locality of the dg points along the resolutions
gives locality of the prestack along its diagram. -/
theorem isLocalAlong_resolvedDiagramPoint (hE : InfinityCat.IsEquivalence (toAnimated k))
    (h : ∀ V : Over (DGAlgebra k), SSet.leftFibrations V.hom → SSet.IsLocalAlong
      (Over.homMk (pullback.fst (dgPoints.algebra Y) (resolutionPoints k)) :
        Over.mk (pullback.fst (dgPoints.algebra Y) (resolutionPoints k) ≫ dgPoints.algebra Y) ⟶
          Over.mk (dgPoints.algebra Y)) V)
    (G : Over (animatedAlgebras k : SSet.{u + 1})) (hG : SSet.leftFibrations G.hom) :
    SSet.IsLocalAlong (resolvedDiagramPoint Y) G := by
  have := animatedAlgebras.quasicategory k
  refine (SSet.isLocalAlong_iff_isEquivalence_precomp _ _).2 ?_
  let a := pullback.fst (dgPoints.algebra Y) (resolutionPoints k)
  let c := dgPoints.algebra Y
  let t : (dgPoints Y : SSet.{u + 1}) ⟶ Y.points := (dgPoints Y).ι ≫ fst _ _
  have htq : t ≫ Y.proj = c ≫ toAnimated k := (isPullback_dgPoints Y).w
  have sqG := IsPullback.of_hasPullback G.hom (toAnimated k)
  have ha : InfinityCat.IsEquivalence
      (mapOver.precomp a (rfl : a ≫ c ≫ toAnimated k = _) G.hom) := by
    have := ((SSet.isLocalAlong_iff_isEquivalence_precomp _ _).1
      (h (Over.mk (pullback.snd G.hom (toAnimated k)))
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqG hG))).iso_comp_iso
      (mapOverIsoOfIsPullback sqG c).symm (mapOverIsoOfIsPullback sqG (a ≫ c))
    erw [Iso.symm_hom, mapOverIsoOfIsPullback_precomp sqG a (rfl : a ≫ c = _),
      Iso.inv_hom_id_assoc] at this
    exact this
  have hw : a ≫ c ≫ toAnimated k = (resolvedDiagram Y).hom := pullback.condition_assoc _
  have hcomp := ((isEquivalence_dgPoints_fst hE Y).precomp htq hG).comp ha
  rw [mapOver.precomp_precomp] at hcomp
  have key : ∀ {p : (resolvedDiagram Y).left ⟶ animatedAlgebras k}
      (hp : p = (resolvedDiagram Y).hom) (h' : (a ≫ t) ≫ Y.proj = p),
      InfinityCat.IsEquivalence (mapOver.precomp (a ≫ t) h' G.hom) →
        InfinityCat.IsEquivalence (mapOver.precomp (a ≫ t) (h'.trans hp) G.hom) := by
    rintro p rfl h' hh
    exact hh
  exact key hw _ hcomp

variable {D : Type (u + 1)} [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k)
  (hQ : ∀ d, IsSemifree (Q.obj d))
  (ρ : arrowTriples Y.proj (𝟙 _) ⟶ Y.points)
  (hρ : ρ ≫ Y.proj = arrowTriples.hom Y.proj (𝟙 _))
  {T : Over (animatedAlgebras k : SSet.{u + 1})} (t : T.left ⟶ nerve D)
  (ht : t ≫ modelsPoints Q hQ = T.hom) (W : Over (animatedAlgebras k : SSet.{u + 1}))

/-- Maps into the mapping object of a prestack and `W` give sections of `W` over the tensor
products of the models with the resolutions at the points of the prestack. -/
def chartSections :
    mapOver T.hom (mappingFibration Y.obj W).hom ⟶
      mapOver (tensorArrowLeft Q hQ t (resolvedDiagramBase Y) ≫ arrowTarget (animatedAlgebras k))
        W.hom :=
  toSections W ρ hρ (resolvedDiagramPoint Y) _ _
    (tensorArrowLeft_source Q hQ t (resolvedDiagramBase Y) ht)
    (tensorArrowRight_source Q hQ t (resolvedDiagramBase Y) (resolvedDiagramBase_hom Y))
    (tensorArrowRight_target Q hQ t (resolvedDiagramBase Y))

/-- **The map to sections of a chart is natural in the target.** -/
theorem chartSections_postcomp {W' : Over (animatedAlgebras k : SSet.{u + 1})} (g : W ⟶ W') :
    mapOver.postcomp T.hom (postcomp Y.obj g).left (Over.w (postcomp Y.obj g)) ≫
        chartSections Y Q hQ ρ hρ t ht W' =
      chartSections Y Q hQ ρ hρ t ht W ≫ mapOver.postcomp _ g.left (Over.w g) :=
  toSections_postcomp _ _ _ _ _ ρ hρ _ g

/-- **The map to sections of a chart is natural in the family of models.** -/
theorem chartSections_natural {T' : Over (animatedAlgebras k : SSet.{u + 1})} (j : T' ⟶ T) :
    mapOver.precomp j.left (Over.w j) (mappingFibration Y.obj W).hom ≫
        chartSections Y Q hQ ρ hρ (j.left ≫ t) (by rw [Category.assoc, ht, Over.w j]) W =
      chartSections Y Q hQ ρ hρ t ht W ≫
        mapOver.precomp (j.left ▷ (resolvedDiagram Y).left) (by
          rw [← Category.assoc, tensorArrowLeft, tensorArrowLeft,
            whiskerRight_pairPoints_assoc]) W.hom :=
  toSections_natural_of_eq (W := W) _ _ _ _ _ ρ hρ _ j _ _
    (by rw [tensorArrowLeft, tensorArrowLeft, whiskerRight_pairPoints_assoc])
    (by rw [tensorArrowRight, tensorArrowRight, whiskerRight_pairPoints_assoc]) _ _ _

/-- **The map to sections is natural in the chart, up to homotopy.** -/
theorem exists_homotopy_chartSections_precomp {Y' : Prestack k} (f : Y' ⟶ Y)
    (hρc : constTriple Y.proj (𝟙 _) ≫ ρ = pullback.fst Y.proj (𝟙 _))
    (ρ' : arrowTriples Y'.proj (𝟙 _) ⟶ Y'.points)
    (hρ' : ρ' ≫ Y'.proj = arrowTriples.hom Y'.proj (𝟙 _))
    (hρc' : constTriple Y'.proj (𝟙 _) ≫ ρ' = pullback.fst Y'.proj (𝟙 _))
    (hW : SSet.leftFibrations W.hom) :
    Nonempty (SSet.Homotopy
      (mapOver.postcomp T.hom (mappingFibration.precomp f.hom W).left
          (Over.w (mappingFibration.precomp f.hom W)) ≫
        chartSections Y' Q hQ ρ' hρ' t ht W)
      (chartSections Y Q hQ ρ hρ t ht W ≫
        mapOver.precomp (T.left ◁ (resolvedDiagramMap f).left) (by
          rw [← Category.assoc, tensorArrowLeft, tensorArrowLeft, whiskerLeft_pairPoints_assoc,
            resolvedDiagramMap_base]) W.hom)) :=
  have := animatedAlgebras.quasicategory k
  exists_homotopy_toSections_precomp _ _ _ _ _ ρ hρ _ ρ' hρ' _ Y'.property hW hρc hρc' f.hom
    (resolvedDiagramMap f) (resolvedDiagramPoint_natural f) _ _
    (by rw [tensorArrowLeft, tensorArrowLeft, whiskerLeft_pairPoints_assoc,
      resolvedDiagramMap_base])
    (by rw [tensorArrowRight, tensorArrowRight, whiskerLeft_pairPoints_assoc,
      resolvedDiagramMap_base]) _ _ _

/-- **Maps out of a chart are sections over tensor products.**  When the dg points are local
along the resolutions, maps over a model into the mapping object of the prestack and `W` are
sections of `W` over the tensor products with the model. -/
theorem isWeakEquivalence_chartSections (hE : InfinityCat.IsEquivalence (toAnimated k))
    (hρc : constTriple Y.proj (𝟙 _) ≫ ρ = pullback.fst Y.proj (𝟙 _))
    (hW : SSet.leftFibrations W.hom) (d : D)
    (h : ∀ V : Over (DGAlgebra k), SSet.leftFibrations V.hom → SSet.IsLocalAlong
      (Over.homMk (pullback.fst (dgPoints.algebra Y) (resolutionPoints k)) :
        Over.mk (pullback.fst (dgPoints.algebra Y) (resolutionPoints k) ≫ dgPoints.algebra Y) ⟶
          Over.mk (dgPoints.algebra Y)) V) :
    HigherCat.IsWeakEquivalence
      (chartSections Y Q hQ ρ hρ
        (T := Over.mk (SSet.const (modelPoint Q hQ d) :
          (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k))
        (SSet.const (nerveEquiv.symm d)) (SSet.const_comp _ _) W) :=
  have := animatedAlgebras.quasicategory k
  isWeakEquivalence_toSections_tensor Q hQ _ d ρ hρ _ (resolvedDiagramBase_hom Y) hE Y.property
    hW hρc (isLocalAlong_resolvedDiagramPoint Y hE h _ (mappingFibration.leftFibrations_hom hW))

end DerivedGeometry.Prestack

end
