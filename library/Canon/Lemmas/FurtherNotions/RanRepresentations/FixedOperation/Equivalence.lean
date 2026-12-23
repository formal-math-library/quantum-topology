import Canon.Lemmas.FurtherNotions.RanRepresentations.FixedOperation.Retraction

/-!
# The spaces over one operation are a mapping object

Over one operation the spaces `representationPoints X W` restrict to the mapping object, over the
tuples of this operation, from its incidences to `W`.  The restriction is a homotopy equivalence:
maps out of the incidences of the operation extend to those of its parts, since a part sees fewer
labels, and any map is joined to the extension of its restriction by running the operation of each
arrow down.

## Main definitions and results

* `FurtherNotions.TuplesAt.spread`: the mapping object, as a prestack.
* `FurtherNotions.TuplesAt.restriction`, `FurtherNotions.TuplesAt.extension`: the maps, with
  `extension_restriction`, `homotopy_start` and `homotopy_end`: homotopy inverse equivalences.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement LanglandsTheory.RanTuples
open scoped MonoidalCategory

noncomputable section

namespace FurtherNotions.TuplesAt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ : FactorisationOperation.{u + 1}} (T : TuplesAt X ρ) (W : Prestack k)

/-- The target over the tuples of the operation. -/
abbrev target : Over T.tuples.points :=
  (Over.pullback T.tuples.proj).obj W.obj

/-- The prestack of tuples of the operation with a map from their formal neighbourhood to `W`. -/
def spread : Prestack k :=
  ⟨(Over.map T.tuples.proj).obj (mappingFibration T.incidence (T.target W)),
    MorphismProperty.comp_mem (W := SSet.leftHornInclusions.rlp) _ _
      (mappingFibration.leftFibrations_hom (S := T.tuples.points)
        (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ W.property))
      T.tuples.property⟩

/-- The target over the operations pulled back to the tuples of the operation. -/
def targetMap : (Over.pullback T.toTuples).obj (operationTarget X W) ⟶ T.target W :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ operationTuples.toAlgebras X) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) T.toTuples_toAlgebras)))
    (pullback.lift_snd _ _ _)

/-- Restriction of the spaces over the operations to the arrows that keep the operation. -/
def restriction :
    (Over.pullback T.toTuples).obj (representationPoints X W) ⟶
      mappingFibration T.incidence (T.target W) :=
  mappingFibration.comap _ T.incidenceMap _ ≫ mappingFibration.postcomp _ (T.targetMap W)

/-- The incidence over the end of the retracted arrow has the same algebras as the incidence of the
triple. -/
theorem retractEnd_proj {K : SSet.{u + 1}} (σ : K ⟶ T.tuples.points) :
    T.retractEnd σ ≫ T.incidence.hom ≫ T.tuples.proj =
      tripleEnd X _ ≫ (operationIncidence X).hom ≫ operationTuples.toAlgebras X := by
  rw [retractEnd, IsPullback.lift_snd_assoc, Category.assoc, ← mappingFibration.map_arrowTarget,
    reassoc_of% T.retractArrow_proj σ, mappingFibration.map_arrowTarget,
    ← pullback.condition_assoc]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

variable {T W}

/-- A map out of triples over the operation, on the triples over the operations. -/
def extendMap {K : SSet.{u + 1}} {σ : K ⟶ T.tuples.points}
    (a : (arrowsOut T.incidence).obj (Over.mk σ) ⟶ T.target W) :
    (arrowsOut (operationIncidence X)).obj (Over.mk (σ ≫ T.toTuples)) ⟶ operationTarget X W :=
  Over.homMk (pullback.lift (T.retractTriples σ ≫ a.left ≫ pullback.fst _ _)
      (tripleEnd X _ ≫ (operationIncidence X).hom)
      (by
        have h : (a.left ≫ pullback.fst _ _) ≫ W.proj =
            pullback.snd _ _ ≫ T.incidence.hom ≫ T.tuples.proj :=
          (Category.assoc _ _ _).trans ((congrArg (a.left ≫ ·) pullback.condition).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.tuples.proj)
              (Over.w a)).trans (Category.assoc _ _ _))))
        refine (Category.assoc _ _ _).trans ((congrArg (T.retractTriples σ ≫ ·) h).trans ?_)
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (T.retractTriples_end σ)).trans
          ((T.retractEnd_proj σ).trans (Category.assoc _ _ _).symm))))
    (pullback.lift_snd _ _ _)

/-- The extension of maps out of triples is natural in the base. -/
theorem extendMap_natural {K K' : SSet.{u + 1}} {σ : K ⟶ T.tuples.points} (t : K' ⟶ K)
    (a : (arrowsOut T.incidence).obj (Over.mk σ) ⟶ T.target W) :
    extendMap ((arrowsOut T.incidence).map
        (Over.homMk (U := Over.mk (t ≫ σ)) (V := Over.mk σ) t rfl) ≫ a) =
      (arrowsOut (operationIncidence X)).map
        (Over.homMk (U := Over.mk (t ≫ σ ≫ T.toTuples))
          (V := Over.mk (σ ≫ T.toTuples)) t rfl) ≫ extendMap a := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (triplesMap (operationIncidence X) t (σ ≫ T.toTuples) ≫ ·)
      (pullback.lift_fst _ _ _)).symm
    refine (congrArg (T.retractTriples (t ≫ σ) ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a.left ≫ pullback.fst _ _) (T.retractTriples_natural σ t).symm).trans
        (Category.assoc _ _ _))
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (triplesMap (operationIncidence X) t (σ ≫ T.toTuples) ≫ ·)
      (pullback.lift_snd _ _ _)).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (operationIncidence X).hom)
      (pullback.lift_snd _ _ _))).symm

variable (T W)

/-- Extension of maps out of the triples over the operation to those over the operations. -/
def extensionMap :
    (mappingFibration T.incidence (T.target W)).left ⟶ (representationPoints X W).left where
  app m := ↾fun x : MappingSimplex T.incidence (T.target W) m =>
    (MappingSimplex.mk (x.base ≫ T.toTuples) (extendMap x.map) :
      MappingSimplex (operationIncidence X) (operationTarget X W) m)
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun
    (x : MappingSimplex T.incidence (T.target W) m) => by
    exact congrArg (MappingSimplex.mk _) (extendMap_natural (SSet.stdSimplex.map θ.unop) x.map)

/-- The extension lies over the inclusion of the tuples of the operation. -/
theorem extensionMap_hom :
    T.extensionMap W ≫ (representationPoints X W).hom =
      (mappingFibration T.incidence (T.target W)).hom ≫ T.toTuples :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    SSet.yonedaEquiv_comp _ _)

/-- The extension over the tuples of the operation. -/
def extension :
    mappingFibration T.incidence (T.target W) ⟶
      (Over.pullback T.toTuples).obj (representationPoints X W) :=
  Over.homMk (pullback.lift (T.extensionMap W) _ (T.extensionMap_hom W)) (pullback.lift_snd _ _ _)

/-- A restricted simplex. -/
abbrev restrictSimplex {m : SimplexCategoryᵒᵖ}
    (σ : SSet.stdSimplex.obj m.unop ⟶ T.tuples.points)
    (x : MappingSimplex (operationIncidence X) (operationTarget X W) m)
    (h : σ ≫ T.toTuples = x.base) : MappingSimplex T.incidence (T.target W) m :=
  MappingSimplex.mk σ
    ((mappingFibration.comapSimplex T.toTuples T.incidenceMap σ x h).map ≫ T.targetMap W)

/-- The value of a restricted map at a triple over the operation is that of the map. -/
theorem restrictSimplex_value {K : SSet.{u + 1}} (σ : K ⟶ T.tuples.points)
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk (σ ≫ T.toTuples)) ⟶ operationTarget X W)
    {h : _} {h' : _} {h'' : _} :
    (pullback.lift (f := (operationTarget X W).hom) (g := T.toTuples)
        (T.fixedTriplesMap σ ≫ a.left) (pullback.snd _ _ ≫ T.incidence.hom) h ≫
      pullback.lift (f := W.proj) (g := T.tuples.proj)
        (pullback.fst _ _ ≫ pullback.fst _ _) h' h'') ≫ pullback.fst _ _ =
      T.fixedTriplesMap σ ≫ valueAt X W a := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst W.proj (operationTuples.toAlgebras X))
      (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))

/-- Extended and restricted, a simplex is itself. -/
theorem restrictSimplex_extendMap {m : SimplexCategoryᵒᵖ}
    (x : MappingSimplex T.incidence (T.target W) m) :
    T.restrictSimplex W x.base (MappingSimplex.mk (x.base ≫ T.toTuples) (extendMap x.map))
      rfl = x := by
  refine congrArg (MappingSimplex.mk x.base) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (T.restrictSimplex_value W x.base (extendMap x.map)).trans ?_
    refine (congrArg (T.fixedTriplesMap x.base ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.map.left ≫ pullback.fst _ _)
        (T.fixedTriplesMap_retractTriples x.base)).trans (Category.id_comp _))
  · exact (Over.w ((mappingFibration.comapSimplex T.toTuples T.incidenceMap
      x.base (MappingSimplex.mk (x.base ≫ T.toTuples) (extendMap x.map)) rfl).map ≫
        T.targetMap W)).trans (Over.w x.map).symm

/-- Restricted and extended, a simplex is clamped at `0`. -/
theorem extendMap_restrictSimplex {m : SimplexCategoryᵒᵖ}
    (σ : SSet.stdSimplex.obj m.unop ⟶ T.tuples.points)
    (x : MappingSimplex (operationIncidence X) (operationTarget X W) m)
    (h : σ ≫ T.toTuples = x.base) :
    (MappingSimplex.mk (σ ≫ T.toTuples) (extendMap (T.restrictSimplex W σ x h).map) :
        MappingSimplex (operationIncidence X) (operationTarget X W) m) =
      MappingSimplex.mk x.base
        (clampMap X W (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) x.map) := by
  obtain ⟨b, a⟩ := x
  obtain rfl : σ ≫ T.toTuples = b := h
  refine congrArg (MappingSimplex.mk (σ ≫ T.toTuples))
    (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    refine (congrArg (T.retractTriples σ ≫ ·) (T.restrictSimplex_value W σ a)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ valueAt X W a) (T.retractTriples_fixedTriplesMap σ))
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- Extended and restricted, a map is itself. -/
theorem extension_restriction : T.extension W ≫ T.restriction W = 𝟙 _ := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun
    (x : MappingSimplex T.incidence (T.target W) m) => ?_))
  let p := (T.extension W).left.app m x
  have h₁ : (pullback.fst (representationPoints X W).hom T.toTuples).app m p =
      (T.extensionMap W).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (T.extensionMap W) _
      (T.extensionMap_hom W)) m) x
  have h₂ : SSet.yonedaEquiv.symm
      ((pullback.snd (representationPoints X W).hom T.toTuples).app m p) = x.base :=
    (congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
        (T.extensionMap W) _ (T.extensionMap_hom W)) m) x)).trans
        (SSet.yonedaEquiv.symm_apply_apply x.base)
  change MappingSimplex.mk _ ((mappingFibration.comapSimplex T.toTuples
    T.incidenceMap _ _ (mappingFibration.pairBase_comp T.toTuples p)).map ≫ T.targetMap W) = x
  refine Eq.trans ?_ (T.restrictSimplex_extendMap W x)
  exact congrArg (fun y : MappingSimplex T.incidence
      ((Over.pullback T.toTuples).obj (operationTarget X W)) m =>
    (MappingSimplex.mk y.base (y.map ≫ T.targetMap W) :
      MappingSimplex T.incidence (T.target W) m))
    (mappingFibration.comapSimplex_congr T.toTuples T.incidenceMap h₂ h₁)

/-- The homotopy from the extension of the restriction to the identity. -/
def homotopy :
    Over.mk (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _ ≫
        ((Over.pullback T.toTuples).obj (representationPoints X W)).hom) ⟶
      (Over.pullback T.toTuples).obj (representationPoints X W) :=
  Over.homMk (pullback.lift
      (((Δ[1] : SSet.{u + 1}) ◁ pullback.fst _ _) ≫ clampHomotopy X W)
      (CartesianMonoidalCategory.snd _ _ ≫ pullback.snd _ _)
      (by
        rw [Category.assoc, clampHomotopy_hom, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          pullback.condition, Category.assoc]))
    (pullback.lift_snd _ _ _)

/-- At the start the homotopy is the extension of the restriction. -/
theorem homotopy_start :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (T.homotopy W).left = (T.restriction W ≫ T.extension W).left := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Eq.trans ?_ (T.extendMap_restrictSimplex W _ _
      (mappingFibration.pairBase_comp T.toTuples p)).symm
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
    exact (Over.w (T.restriction W ≫ T.extension W)).symm

/-- At the end the homotopy is the identity. -/
theorem homotopy_end :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (T.homotopy W).left = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    rw [CartesianMonoidalCategory.lift_whiskerLeft_assoc, Category.id_comp]
    refine (congrArg (· ≫ clampHomotopy X W) (?_ : _ = pullback.fst _ _ ≫
      CartesianMonoidalCategory.lift
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _))).trans ?_
    · rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
    · rw [Category.assoc, clampHomotopy_end, Category.comp_id]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    exact CartesianMonoidalCategory.lift_snd_assoc _ _ _

end FurtherNotions.TuplesAt

end
