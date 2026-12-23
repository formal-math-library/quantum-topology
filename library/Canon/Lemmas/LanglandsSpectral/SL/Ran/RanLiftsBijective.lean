import Canon.Lemmas.LanglandsSpectral.SL.PathsOverFamily
import Canon.Lemmas.LanglandsSpectral.SL.Ran.RanPathsLifts

/-!
# Isomorphisms near all finite subsets are isomorphisms on the curve

A path between two maps out of `X_dR`, parametrised by a prestack `T`, is the same, up to
homotopy, as compatible paths near all finite subsets of the curve, provided the target has affine
paths and pullback along the incidence to the curve is bijective on sections of affine left
fibrations (Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.bijective_mapπ₀_ranPathsOfLifts`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed AlgebraicGeometry
open Limits Simplicial InfinityCat DerivedGeometry LanglandsStatement HigherCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The point of the curve of an incidence. -/
def incidenceMark : (markedInGraphs X).toFunctor ⟶ Prestack.algebraPoints X :=
  (markedInGraphs X).ι ≫ FunctorToTypes.prod.snd ≫ { app _ := ↾fun y => y PUnit.unit }

/-- The map `T × incidence ⟶ T × X_dR`. -/
def incidenceTimes (T : Prestack k) :
    Prestack.prod T ((functorDeRham k).obj (markedInGraphs X).toFunctor) ⟶
      Prestack.prod T (schemeDeRham X) :=
  Prestack.prod.map (𝟙 T) ((functorDeRham k).map (incidenceMark X))

variable {X} {W : Prestack k} {T : Prestack k}
  (τ : T ⟶ Prestack.prod (localSystems X W) (localSystems X W))

/-- The first map. -/
abbrev firstMap : T ⟶ localSystems X W := τ ≫ Prestack.prod.fst _ _

/-- The second map. -/
abbrev secondMap : T ⟶ localSystems X W := τ ≫ Prestack.prod.snd _ _

/-- The first map with a subset. -/
abbrev firstMapRan : Prestack.prod T (Prestack.ranSpace X) ⟶
    Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  Prestack.prod.map (firstMap τ) (𝟙 _)

/-- The second map with a subset. -/
abbrev secondMapRan : Prestack.prod T (Prestack.ranSpace X) ⟶
    Prestack.prod (localSystems X W) (Prestack.ranSpace X) :=
  Prestack.prod.map (secondMap τ) (𝟙 _)

/-- The pair of the maps. -/
theorem points_eq_pairMap :
    Prestack.Hom.points τ ≫ 𝟙 _ = pathFibreProduct.pairMap
      (X := (localSystems X W).obj) (U := (localSystems X W).obj)
      (Prestack.Hom.points (firstMap τ)) (Prestack.Hom.points_proj _)
      (Prestack.Hom.points (secondMap τ)) (Prestack.Hom.points_proj _) :=
  (Category.comp_id _).trans (pullback.hom_ext (pullback.lift_fst _ _ _).symm
    (pullback.lift_snd _ _ _).symm)

/-- The pair of the maps with their subset. -/
theorem timesRan_eq_pairMap :
    Prestack.Hom.points (timesRan τ) ≫ Prestack.Hom.points (sameSubset X W) =
      pathFibreProduct.pairMap
        (X := (Prestack.prod (localSystems X W) (Prestack.ranSpace X)).obj)
        (U := (Prestack.prod (localSystems X W) (Prestack.ranSpace X)).obj)
        (Prestack.Hom.points (firstMapRan τ)) (Prestack.Hom.points_proj _)
        (Prestack.Hom.points (secondMapRan τ)) (Prestack.Hom.points_proj _) := by
  have h : timesRan τ ≫ sameSubset X W =
      Prestack.prod.lift (firstMapRan τ) (secondMapRan τ) := by
    refine toProd_ext (toProd_ext ?_ ?_) (toProd_ext ?_ ?_)
    · simp only [sameSubset, Prestack.prod.map, Category.assoc, lift_component_fst, lift_fst_comp]
    · simp only [sameSubset, Prestack.prod.map, Category.assoc, lift_component_fst,
        lift_component_snd, Category.comp_id]
    · simp only [sameSubset, Prestack.prod.map, Category.assoc, lift_component_fst,
        lift_component_snd, lift_fst_comp]
    · simp only [sameSubset, Prestack.prod.map, Category.assoc, lift_component_snd,
        Category.comp_id]
  exact congrArg (fun m : _ ⟶ Prestack.prod (Prestack.prod (localSystems X W) (Prestack.ranSpace X))
    (Prestack.prod (localSystems X W) (Prestack.ranSpace X)) => Prestack.Hom.points m) h

/-- Lifts to paths as lifts of the pair. -/
abbrev liftsOfPair :
    mapOver (Prestack.Hom.points τ) (Prestack.Hom.points (pathsEnds (localSystems X W))) ⟶
      mapOver (pathFibreProduct.pairMap (Prestack.Hom.points (firstMap τ))
        (Prestack.Hom.points_proj _) (Prestack.Hom.points (secondMap τ))
        (Prestack.Hom.points_proj _))
        (pathFibreProduct.pairs (𝟙 (localSystems X W).obj) (𝟙 (localSystems X W).obj)) :=
  mapOver.forgetBase (r := 𝟙 _) (points_eq_pairMap τ) (Category.comp_id _)

/-- Lifts to the paths over the Ran space as lifts of the pair. -/
abbrev ranLiftsOfPair :
    mapOver (Prestack.Hom.points (timesRan τ)) (Prestack.Hom.points (ranPathsEnds X W)) ⟶
      mapOver (pathFibreProduct.pairMap (Prestack.Hom.points (firstMapRan τ))
        (Prestack.Hom.points_proj _) (Prestack.Hom.points (secondMapRan τ))
        (Prestack.Hom.points_proj _))
        (pathFibreProduct.pairs (ranEvaluation X W).hom (ranEvaluation X W).hom) :=
  mapOver.forgetBase (r := Prestack.Hom.points (sameSubset X W)) (timesRan_eq_pairMap τ)
    (ranPathsEnds_sameSubset X W)

/-- Lifts to paths of `L`, times the Ran space. -/
abbrev liftsTimesRan :
    (Prestack.prod T (Prestack.ranSpace X)).points ⊗
        mapOver (Prestack.Hom.points τ) (Prestack.Hom.points (pathsEnds (localSystems X W))) ⟶
      (Prestack.prod (systemsPaths X W) (Prestack.ranSpace X)).points :=
  pullback.lift
    ((pullback.fst T.proj (Prestack.ranSpace X).proj ▷ _) ≫ mapOver.ev _ _)
    (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _)
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (((congrArg (_ ≫ ·) (Prestack.Hom.points_proj (pathsEnds (localSystems X W))).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (mapOver.ev_comp _ _)))).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj τ))))).trans
      (whiskerRight_fst_assoc _ _ _))).trans ((congrArg (_ ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm))

/-- The value of a restricted lift. -/
theorem ranPathsOfLifts_value :
    (_ ◁ ((ranPathsOfLifts τ ≫ ranLiftsOfPair τ) ≫ pathFibreProduct.liftAsMap
        (ranEvaluation X W).hom (ranEvaluation X W).hom _ _ _ _)) ≫ mapOver.ev _ _ =
      liftsTimesRan τ ≫ Prestack.Hom.points (ranConstantPaths X W) := by
  refine (mapOver.whiskerLeft_forgetBase_forgetBase_ev _ _ _ _ (ranPathsOfLifts τ)).trans ?_
  exact mapOver.whiskerLeft_curry_ev _ _ _ _

/-- The value of a lift. -/
theorem liftsOfPair_value :
    (_ ◁ (liftsOfPair τ ≫ pathFibreProduct.liftAsMap
        (𝟙 (localSystems X W).obj) (𝟙 (localSystems X W).obj) _ _ _ _)) ≫ mapOver.ev _ _ =
      mapOver.ev (Prestack.Hom.points τ) (Prestack.Hom.points (pathsEnds (localSystems X W))) := by
  refine (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (mapOver.whiskerLeft_forgetBase_ev _ _)).trans ?_)
  exact mapOver.whiskerLeft_forgetBase_ev _ _

/-- **Isomorphisms near all finite subsets are isomorphisms on the curve.**  Restriction of lifts
of `τ` to the paths is bijective on homotopy classes if the paths of `W` are affine and
restriction from `T × X_dR` to the incidence is bijective on homotopy classes of sections of
affine left fibrations. -/
theorem bijective_mapπ₀_ranPathsOfLifts
    (ha : IsAffineMorphism (Prestack.Hom.points (pathsEnds W)))
    (hK : ∀ {E : SSet.{u + 1}} (q : E ⟶ (Prestack.prod T (schemeDeRham X)).points),
      SSet.leftFibrations q → IsAffineMorphism q → Function.Bijective (SSet.mapπ₀
        (mapOver.precomp (Prestack.Hom.points (incidenceTimes X T)) (Category.comp_id _) q))) :
    Function.Bijective (SSet.mapπ₀ (ranPathsOfLifts τ)) := by
  have := animatedAlgebras.quasicategory k
  have hd : IsDiscreteLeftFibration (Prestack.ranSpace X).proj :=
    Prestack.isDiscreteLeftFibration_functorDeRham _
  have hl : IsIso (liftsOfPair τ) := mapOver.isIso_forgetBase (r := 𝟙 _) _ _
  have hr : IsIso (ranLiftsOfPair τ) :=
    mapOver.isIso_forgetBase (r := Prestack.Hom.points (sameSubset X W)) _ _
  refine familyPaths.bijective_mapπ₀_of_constantPaths
    (κ := mappingFibration.comap (Prestack.ranSpace X).proj (ranIncidencePoint X) W.obj)
    (T := T.obj) (Prestack.Hom.points_proj (firstMap τ)) (Prestack.Hom.points_proj (secondMap τ))
    (a' := Prestack.Hom.points (firstMapRan τ)) (b' := Prestack.Hom.points (secondMapRan τ))
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
    (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
    hd (fun x y ↦ ?_) (Prestack.Hom.points_proj _) (Prestack.Hom.points_proj _)
    (liftsOfPair τ) hl (ranLiftsOfPair τ) hr (ranPathsOfLifts τ)
    (Prestack.Hom.points (ranConstantPaths X W)) ?_ (liftsTimesRan τ) ?_ (pullback.lift_snd _ _ _)
    (ranPathsOfLifts_value τ)
  · exact mappingFibration.bijective_mapπ₀_hoPullback_restrictMaps
      (g := ranIncidencePoint X) (W := W.obj) (T := T.obj)
      (z := ((functorDeRham k).obj (markedInGraphs X).toFunctor).proj)
      (Prestack.ranSpace X).property (schemeDeRham X).property W.property T.property ha
      (Prestack.Hom.points_proj ((functorDeRham k).map
        ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst)))
      (Prestack.Hom.points (incidenceTimes X T))
      ((pullback.lift_fst _ _ _).trans (Category.comp_id _)) (pullback.lift_snd _ _ _) hK x y
  · exact pathFibreProduct.ofPath_homotopy _ _ _ (ranConstantPathsValue_proj X W)
      (ranConstantPathsValue_fst X W) (ranConstantPathsValue_snd X W)
  · exact (pullback.lift_fst _ _ _).trans (congrArg (_ ≫ ·) (liftsOfPair_value τ)).symm

end LanglandsSpectral

end
