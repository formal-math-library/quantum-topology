import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Retraction

/-!
# The spaces over the operations and the prestack spread over a power

Over the identity operation of a whole colour with labels `I` the spaces `representationPoints X W`
restrict to the mapping object over `(X^I)_dR` of the prestack `W_{X^I}` (Gaitsgory, *Outline of
the proof of the geometric Langlands conjecture for GL₂*, 4.2).  The restriction is a homotopy
equivalence over `(X^I)_dR`: maps out of the incidences of the whole extend to those of its parts,
since a part sees fewer labels, and any map is joined to the extension of its restriction by
running the operation of each arrow down.

## Main results

* `LanglandsTheory.RanTuples.clampHomotopy`: the homotopy of the spaces over all operations.
* `LanglandsTheory.RanTuples.spreadRestriction`, `spreadExtension`: the maps, with
  `spreadExtension_restriction` and `spreadHomotopy`: homotopy inverse equivalences.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  ClassicalLanglands LanglandsStatement
open scoped MonoidalCategory

noncomputable section

namespace LanglandsTheory.RanTuples

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The target over the tuples of the operations. -/
abbrev operationTarget : Over (operationTuples X).left :=
  (Over.pullback (operationTuples.toAlgebras X)).obj W.obj

/-- The value in `W` of a map out of triples. -/
abbrev valueAt {K : SSet.{u + 1}} {τ : K ⟶ (operationTuples X).left}
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk τ) ⟶ operationTarget X W) :
    Triples X τ ⟶ W.points :=
  a.left ≫ pullback.fst W.proj (operationTuples.toAlgebras X)

theorem valueAt_proj {K : SSet.{u + 1}} {τ : K ⟶ (operationTuples X).left}
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk τ) ⟶ operationTarget X W) :
    valueAt X W a ≫ W.proj =
      tripleEnd X τ ≫ (operationIncidence X).hom ≫ operationTuples.toAlgebras X := by
  refine (Category.assoc _ _ _).trans ((congrArg (a.left ≫ ·) pullback.condition).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ operationTuples.toAlgebras X) (Over.w a)).trans (Category.assoc _ _ _))

/-- A map out of triples evaluated at the triples clamped at `e`. -/
def clampMap {K : SSet.{u + 1}} {τ : K ⟶ (operationTuples X).left} (e : K ⟶ (Δ[1] : SSet.{u + 1}))
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk τ) ⟶ operationTarget X W) :
    (arrowsOut (operationIncidence X)).obj (Over.mk τ) ⟶ operationTarget X W :=
  Over.homMk (pullback.lift (clampTriples X τ e ≫ valueAt X W a)
      (tripleEnd X τ ≫ (operationIncidence X).hom)
      (by
        rw [Category.assoc, valueAt_proj, clampTriples, pullback.lift_snd_assoc,
          reassoc_of% clampedEnd_hom X τ e, ← Category.assoc, clampedArrow_target_toAlgebras,
          Category.assoc]))
    (pullback.lift_snd _ _ _)

theorem clampMap_one {K : SSet.{u + 1}} {τ : K ⟶ (operationTuples X).left}
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk τ) ⟶ operationTarget X W) :
    clampMap X W (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) a = a := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    exact (congrArg (· ≫ valueAt X W a) (clampTriples_one X τ)).trans (Category.id_comp _)
  · exact (pullback.lift_snd _ _ _).trans (Over.w a).symm

theorem clampMap_natural {K K' : SSet.{u + 1}} {τ : K ⟶ (operationTuples X).left} (t : K' ⟶ K)
    (e : K ⟶ (Δ[1] : SSet.{u + 1}))
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk τ) ⟶ operationTarget X W) :
    clampMap X W (t ≫ e) ((arrowsOut (operationIncidence X)).map
        (Over.homMk (U := Over.mk (t ≫ τ)) (V := Over.mk τ) t rfl) ≫ a) =
      (arrowsOut (operationIncidence X)).map
        (Over.homMk (U := Over.mk (t ≫ τ)) (V := Over.mk τ) t rfl) ≫ clampMap X W e a := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (triplesMap (operationIncidence X) t τ ≫ ·)
      (pullback.lift_fst _ _ _)).symm
    refine (congrArg (clampTriples X (t ≫ τ) (t ≫ e) ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ valueAt X W a) (clampTriples_natural X τ e t).symm).trans
        (Category.assoc _ _ _))
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (triplesMap (operationIncidence X) t τ ≫ ·)
      (pullback.lift_snd _ _ _)).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (operationIncidence X).hom)
      (pullback.lift_snd _ _ _))).symm

/-- Running the operations of all arrows down is a homotopy of the spaces over the operations. -/
def clampHomotopy : (Δ[1] : SSet.{u + 1}) ⊗ (representationPoints X W).left ⟶
    (representationPoints X W).left where
  app n := ↾fun z : (Δ[1] : SSet.{u + 1}).obj n ×
      MappingSimplex (operationIncidence X) (operationTarget X W) n =>
    MappingSimplex.mk z.2.base (clampMap X W (SSet.yonedaEquiv.symm z.1) z.2.map)
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun
    (z : (Δ[1] : SSet.{u + 1}).obj n ×
      MappingSimplex (operationIncidence X) (operationTarget X W) n) => by
    refine congrArg (MappingSimplex.mk _) (Eq.trans ?_
      (clampMap_natural X W (SSet.stdSimplex.map θ.unop) (SSet.yonedaEquiv.symm z.1) z.2.map))
    exact congrArg (fun e => clampMap X W e _)
      (SSet.yonedaEquiv.symm_apply_eq.2 (Eq.trans
        (congrArg ((Δ[1] : SSet.{u + 1}).map θ) (SSet.yonedaEquiv.apply_symm_apply z.1).symm)
        (SSet.yonedaEquiv_naturality θ.unop _)))

theorem clampHomotopy_hom :
    clampHomotopy X W ≫ (representationPoints X W).hom =
      CartesianMonoidalCategory.snd _ _ ≫ (representationPoints X W).hom :=
  rfl

/-- At the end the homotopy is the identity. -/
theorem clampHomotopy_end :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      clampHomotopy X W = 𝟙 _ := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun
    (x : MappingSimplex (operationIncidence X) (operationTarget X W) n) => ?_)
  refine congrArg (MappingSimplex.mk x.base) ?_
  exact clampMap_one X W x.map

variable (n : ℕ)

/-- The target over the power. -/
abbrev powerTarget : Over (tuplesDeRham X (Labels n)).points :=
  targetOverTuples X W (Labels n)

/-- The target over the operations pulled back to the power is the target over it. -/
def powerTargetMap :
    (Over.pullback (powerSection X n)).obj (operationTarget X W) ⟶ powerTarget X W n :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ operationTuples.toAlgebras X) pullback.condition).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (powerSection_toAlgebras X n))))
    (pullback.lift_snd _ _ _)

/-- Restriction of the spaces over the operations to the prestack spread over the power. -/
def spreadRestriction :
    (Over.pullback (powerSection X n)).obj (representationPoints X W) ⟶
      mappingFibration (incidenceDeRham X (Labels n)) (powerTarget X W n) :=
  mappingFibration.comap _ (powerIncidenceMap X n) _ ≫
    mappingFibration.postcomp _ (powerTargetMap X W n)

theorem retractEnd_proj {K : SSet.{u + 1}} (σ : K ⟶ (tuplesDeRham X (Labels n)).points) :
    retractEnd X n σ ≫ (incidenceDeRham X (Labels n)).hom ≫ (tuplesDeRham X (Labels n)).proj =
      tripleEnd X _ ≫ (operationIncidence X).hom ≫ operationTuples.toAlgebras X := by
  rw [retractEnd, IsPullback.lift_snd_assoc, Category.assoc, ← mappingFibration.map_arrowTarget,
    reassoc_of% retractArrow_proj X n σ, mappingFibration.map_arrowTarget,
    ← pullback.condition_assoc]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

variable {X W n} in
/-- A map out of triples over the power, on the triples over the operations. -/
def extendMap {K : SSet.{u + 1}} {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (a : (arrowsOut (incidenceDeRham X (Labels n))).obj (Over.mk σ) ⟶ powerTarget X W n) :
    (arrowsOut (operationIncidence X)).obj (Over.mk (σ ≫ powerSection X n)) ⟶
      operationTarget X W :=
  Over.homMk (pullback.lift (retractTriples X n σ ≫ a.left ≫ pullback.fst _ _)
      (tripleEnd X _ ≫ (operationIncidence X).hom)
      (by
        have h : (a.left ≫ pullback.fst _ _) ≫ W.proj =
            pullback.snd _ _ ≫ (incidenceDeRham X (Labels n)).hom ≫
              (tuplesDeRham X (Labels n)).proj :=
          (Category.assoc _ _ _).trans ((congrArg (a.left ≫ ·) pullback.condition).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesDeRham X (Labels n)).proj)
              (Over.w a)).trans (Category.assoc _ _ _))))
        refine (Category.assoc _ _ _).trans ((congrArg (retractTriples X n σ ≫ ·) h).trans ?_)
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (retractTriples_end X n σ)).trans
          ((retractEnd_proj X n σ).trans (Category.assoc _ _ _).symm))))
    (pullback.lift_snd _ _ _)

variable {X W n} in
theorem extendMap_natural {K K' : SSet.{u + 1}} {σ : K ⟶ (tuplesDeRham X (Labels n)).points}
    (t : K' ⟶ K)
    (a : (arrowsOut (incidenceDeRham X (Labels n))).obj (Over.mk σ) ⟶ powerTarget X W n) :
    extendMap ((arrowsOut (incidenceDeRham X (Labels n))).map
        (Over.homMk (U := Over.mk (t ≫ σ)) (V := Over.mk σ) t rfl) ≫ a) =
      (arrowsOut (operationIncidence X)).map
        (Over.homMk (U := Over.mk (t ≫ σ ≫ powerSection X n))
          (V := Over.mk (σ ≫ powerSection X n)) t rfl) ≫ extendMap a := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (triplesMap (operationIncidence X) t (σ ≫ powerSection X n) ≫ ·)
      (pullback.lift_fst _ _ _)).symm
    refine (congrArg (retractTriples X n (t ≫ σ) ≫ ·) (Category.assoc _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ a.left ≫ pullback.fst _ _) (retractTriples_natural X n σ t).symm).trans
        (Category.assoc _ _ _))
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (triplesMap (operationIncidence X) t (σ ≫ powerSection X n) ≫ ·)
      (pullback.lift_snd _ _ _)).symm
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (operationIncidence X).hom)
      (pullback.lift_snd _ _ _))).symm

/-- Extension of maps out of the triples over the power to those over the operations. -/
def spreadExtensionMap :
    (mappingFibration (incidenceDeRham X (Labels n)) (powerTarget X W n)).left ⟶
      (representationPoints X W).left where
  app m := ↾fun x : MappingSimplex (incidenceDeRham X (Labels n)) (powerTarget X W n) m =>
    (MappingSimplex.mk (x.base ≫ powerSection X n) (extendMap x.map) :
      MappingSimplex (operationIncidence X) (operationTarget X W) m)
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun
    (x : MappingSimplex (incidenceDeRham X (Labels n)) (powerTarget X W n) m) => by
    exact congrArg (MappingSimplex.mk _) (extendMap_natural (SSet.stdSimplex.map θ.unop) x.map)

theorem spreadExtensionMap_hom :
    spreadExtensionMap X W n ≫ (representationPoints X W).hom =
      (mappingFibration (incidenceDeRham X (Labels n)) (powerTarget X W n)).hom ≫
        powerSection X n :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    SSet.yonedaEquiv_comp _ _)

/-- The extension over the power. -/
def spreadExtension :
    mappingFibration (incidenceDeRham X (Labels n)) (powerTarget X W n) ⟶
      (Over.pullback (powerSection X n)).obj (representationPoints X W) :=
  Over.homMk (pullback.lift (spreadExtensionMap X W n) _ (spreadExtensionMap_hom X W n))
    (pullback.lift_snd _ _ _)

/-- A restricted simplex. -/
abbrev restrictSimplex {m : SimplexCategoryᵒᵖ}
    (σ : SSet.stdSimplex.obj m.unop ⟶ (tuplesDeRham X (Labels n)).points)
    (x : MappingSimplex (operationIncidence X) (operationTarget X W) m)
    (h : σ ≫ powerSection X n = x.base) :
    MappingSimplex (incidenceDeRham X (Labels n)) (powerTarget X W n) m :=
  MappingSimplex.mk σ ((mappingFibration.comapSimplex (powerSection X n) (powerIncidenceMap X n)
    σ x h).map ≫ powerTargetMap X W n)

theorem restrictSimplex_value {K : SSet.{u + 1}} (σ : K ⟶ (tuplesDeRham X (Labels n)).points)
    (a : (arrowsOut (operationIncidence X)).obj (Over.mk (σ ≫ powerSection X n)) ⟶
      operationTarget X W)
    {h : _} {h' : _} {h'' : _} :
    (pullback.lift (f := (operationTarget X W).hom) (g := powerSection X n)
        (powerTriplesMap X n σ ≫ a.left)
        (pullback.snd _ _ ≫ (incidenceDeRham X (Labels n)).hom) h ≫
      pullback.lift (f := W.proj) (g := (tuplesDeRham X (Labels n)).proj)
        (pullback.fst _ _ ≫ pullback.fst _ _) h' h'') ≫ pullback.fst _ _ =
      powerTriplesMap X n σ ≫ valueAt X W a := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst W.proj (operationTuples.toAlgebras X))
      (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _))

/-- Extended and restricted, a simplex is itself. -/
theorem restrictSimplex_extendMap {m : SimplexCategoryᵒᵖ}
    (x : MappingSimplex (incidenceDeRham X (Labels n)) (powerTarget X W n) m) :
    restrictSimplex X W n x.base (MappingSimplex.mk (x.base ≫ powerSection X n) (extendMap x.map))
      rfl = x := by
  refine congrArg (MappingSimplex.mk x.base) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (restrictSimplex_value X W n x.base (extendMap x.map)).trans ?_
    refine (congrArg (powerTriplesMap X n x.base ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x.map.left ≫ pullback.fst _ _)
        (powerTriplesMap_retractTriples X n x.base)).trans (Category.id_comp _))
  · exact (Over.w ((mappingFibration.comapSimplex (powerSection X n) (powerIncidenceMap X n)
      x.base (MappingSimplex.mk (x.base ≫ powerSection X n) (extendMap x.map)) rfl).map ≫
        powerTargetMap X W n)).trans (Over.w x.map).symm

/-- Restricted and extended, a simplex is clamped at `0`. -/
theorem extendMap_restrictSimplex {m : SimplexCategoryᵒᵖ}
    (σ : SSet.stdSimplex.obj m.unop ⟶ (tuplesDeRham X (Labels n)).points)
    (x : MappingSimplex (operationIncidence X) (operationTarget X W) m)
    (h : σ ≫ powerSection X n = x.base) :
    (MappingSimplex.mk (σ ≫ powerSection X n) (extendMap (restrictSimplex X W n σ x h).map) :
        MappingSimplex (operationIncidence X) (operationTarget X W) m) =
      MappingSimplex.mk x.base
        (clampMap X W (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) x.map) := by
  obtain ⟨b, a⟩ := x
  obtain rfl : σ ≫ powerSection X n = b := h
  refine congrArg (MappingSimplex.mk (σ ≫ powerSection X n))
    (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    refine (congrArg (retractTriples X n σ ≫ ·) (restrictSimplex_value X W n σ a)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ valueAt X W a) (retractTriples_powerTriplesMap X n σ))
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- Extended and restricted, a map is itself. -/
theorem spreadExtension_restriction :
    spreadExtension X W n ≫ spreadRestriction X W n = 𝟙 _ := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun
    (x : MappingSimplex (incidenceDeRham X (Labels n)) (powerTarget X W n) m) => ?_))
  let p := (spreadExtension X W n).left.app m x
  have h₁ : (pullback.fst (representationPoints X W).hom (powerSection X n)).app m p =
      (spreadExtensionMap X W n).app m x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (spreadExtensionMap X W n) _
      (spreadExtensionMap_hom X W n)) m) x
  have h₂ : SSet.yonedaEquiv.symm
      ((pullback.snd (representationPoints X W).hom (powerSection X n)).app m p) = x.base :=
    (congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
        (spreadExtensionMap X W n) _
        (spreadExtensionMap_hom X W n)) m) x)).trans
        (SSet.yonedaEquiv.symm_apply_apply x.base)
  change MappingSimplex.mk _ ((mappingFibration.comapSimplex (powerSection X n)
    (powerIncidenceMap X n) _ _ (mappingFibration.pairBase_comp (powerSection X n) p)).map ≫
      powerTargetMap X W n) = x
  refine Eq.trans ?_ (restrictSimplex_extendMap X W n x)
  exact congrArg (fun y : MappingSimplex (incidenceDeRham X (Labels n))
      ((Over.pullback (powerSection X n)).obj (operationTarget X W)) m =>
    (MappingSimplex.mk y.base (y.map ≫ powerTargetMap X W n) :
      MappingSimplex (incidenceDeRham X (Labels n)) (powerTarget X W n) m))
    (mappingFibration.comapSimplex_congr (powerSection X n) (powerIncidenceMap X n) h₂ h₁)

/-- The homotopy over the power, from the extension of the restriction to the identity. -/
def spreadHomotopy :
    Over.mk (CartesianMonoidalCategory.snd (Δ[1] : SSet.{u + 1}) _ ≫
        ((Over.pullback (powerSection X n)).obj (representationPoints X W)).hom) ⟶
      (Over.pullback (powerSection X n)).obj (representationPoints X W) :=
  Over.homMk (pullback.lift
      (((Δ[1] : SSet.{u + 1}) ◁ pullback.fst _ _) ≫ clampHomotopy X W)
      (CartesianMonoidalCategory.snd _ _ ≫ pullback.snd _ _)
      (by
        rw [Category.assoc, clampHomotopy_hom, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          pullback.condition, Category.assoc]))
    (pullback.lift_snd _ _ _)

/-- At the start the homotopy over the power is the extension of the restriction. -/
theorem spreadHomotopy_start :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      (spreadHomotopy X W n).left =
        (spreadRestriction X W n ≫ spreadExtension X W n).left := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun p => ?_)
    refine Eq.trans ?_ (extendMap_restrictSimplex X W n _ _
      (mappingFibration.pairBase_comp (powerSection X n) p)).symm
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans ((Category.id_comp _).trans ?_)
    exact (Over.w (spreadRestriction X W n ≫ spreadExtension X W n)).symm

/-- At the end the homotopy over the power is the identity. -/
theorem spreadHomotopy_end :
    CartesianMonoidalCategory.lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (spreadHomotopy X W n).left = 𝟙 _ := by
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

end LanglandsTheory.RanTuples

end
