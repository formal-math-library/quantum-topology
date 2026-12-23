import Canon.Lemmas.FurtherNotions.RanFactorisation.AssociatedReading
import Canon.Lemmas.FurtherNotions.RanFactorisation.ClusterFibre
import Canon.Lemmas.FurtherNotions.RanFactorisation.ValueMaps
import Canon.Lemmas.SatakeTheory.Tori.Localisation.PullbackObjects

/-!
# Restriction of sheaves along unions of disjoint subsets

A map of sets of clusters divides the clusters of its target among those of its source.  So a family
of disjoint subsets for the target gives one of unions for the source, and transport along the map,
in the family of sheaves over families of disjoint subsets, is the pullback of sheaves along these
unions.

## Main definitions and results

* `FurtherNotions.ClusterOperad.united`: the clusters of the target, united.
* `FurtherNotions.disjointFamily.areNaturallyEquivalent_fromSheaves`: transport is pullback.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet CartesianMonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory

noncomputable section

namespace FurtherNotions

section Functor

variable {D : Type (u + 1)} [Category.{0} D] {g : D ⥤ ClusterOperad.{u}}

namespace ClusterOperad

/-- Maps of single sets of clusters keep the position. -/
theorem hasOnePosition (h : ∀ d, (g.obj d).index.card = 1) : HasOnePosition (g ⋙ toFinPtd) where
  card := h
  isSome {d d'} t s := by
    let c : Cluster (g.obj d') := ⟨⟨0, (h d').symm ▸ one_pos⟩, 0⟩
    obtain rfl : (Hom.origin (g.map t) c).1 = s :=
      Fin.cast_injective (h d) (Subsingleton.elim _ _)
    exact Option.isSome_iff_exists.2 ⟨_, Hom.index_origin (g.map t) c⟩

variable (h : HasOnePosition (g ⋙ toFinPtd)) {d₀ : D} (hd : IsInitial d₀)
  (r : Fin (toFinPtd.obj (g.obj d₀)).card)

/-- The operation from the initial value to the target of an operation. -/
abbrev fromInitial (ρ : Operation (g ⋙ toFinPtd)) : Operation toFinPtd.{u} :=
  ⟨g.obj d₀, g.obj ρ.tgt, g.map (hd.to ρ.tgt), ρ.root⟩

/-- It is an operation to a part of the initial value. -/
def toInitial (ρ : Operation (g ⋙ toFinPtd)) :
    fromInitial hd ρ ⟶ Operation.identity (g.obj d₀) r where
  pre := 𝟙 _
  post := g.map (hd.to ρ.tgt)
  fac := (Category.id_comp _).trans (Category.id_comp _)
  map_root := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (h.isSome (hd.to ρ.tgt) r)
    exact hs.trans (congrArg some (h.eq s ρ.root))

/-- **The clusters of the values**, united to those of the initial value. -/
def unions : Operation.along g toFinPtd ⋙ output ⟶
    (Functor.const _).obj (output.obj (Operation.identity (g.obj d₀) r)) where
  app ρ := output.map (X := fromInitial hd ρ) (toInitial h hd r ρ)
  naturality ρ ρ' f := by
    have e : g.map (hd.to ρ'.tgt) ≫ g.map f.post = g.map (hd.to ρ.tgt) :=
      (g.map_comp _ _).symm.trans (congrArg g.map (hd.hom_ext _ _))
    let f' : fromInitial hd ρ ⟶ fromInitial hd ρ' :=
      ⟨𝟙 _, g.map f.post, (Category.id_comp _).trans e, f.map_root⟩
    refine ((output.map_comp f' (toInitial h hd r ρ')).symm.trans ?_).trans
      (Category.comp_id _).symm
    exact congrArg output.map (Operation.Hom.ext (Category.comp_id _) e)

end ClusterOperad

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (h : HasOnePosition (g ⋙ ClusterOperad.toFinPtd)) {d₀ : D} (hd : IsInitial d₀)
  (r : Fin (ClusterOperad.toFinPtd.obj (g.obj d₀)).card)

namespace disjointFamily

/-- **The points over families of disjoint subsets**, restricted to unions. -/
def unitedPoints : imagePoints g (valueFamily.index ClusterOperad.output (disjointSpreads X W)) ⟶
    Prestack.dgPoints (disjointSpread X W ((g.obj d₀).last r)) :=
  valuesDesc (b := pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition, ← pullback.condition_assoc]
      rfl)
    (Functor.whiskerRight (ClusterOperad.unions h hd r) (disjointSpreads X W) ≫
      (Functor.constComp _ _ _).hom)

/-- They have the same algebras. -/
theorem unitedPoints_algebra : unitedPoints X W h hd r ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ valueFamily.base _ (disjointSpreads.algebra X W) := by
  refine (valuesDesc_comp _ _ _ (disjointSpreads.algebra X W) fun ρ => ?_).trans
    (Category.assoc _ _ _)
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (Prestack.dgPointsMap_algebra _)

/-- Over an identity they are the points of the value. -/
theorem identityPoints_unitedPoints (d : D)
    (s : Fin (ClusterOperad.toFinPtd.obj (g.obj d)).card) :
    SatakeTheory.identityPoints (valueFamily.index ClusterOperad.output (disjointSpreads X W)) d s ≫
        unitedPoints X W h hd r =
      valueFamily.value ClusterOperad.output (disjointSpreads X W)
          (Operation.identity (g.obj d) s) ≫
        (disjointSpreads X W).map ((ClusterOperad.unions h hd r).app
          (Operation.identity (π := g ⋙ ClusterOperad.toFinPtd) d s)) := by
  refine (comp_valuesDesc _ _ _ (pullback.lift_fst _ _ _) ?_).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))
  refine Eq.trans ?_ (valueFamily.value_valueIncl _ _ _).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _))

end disjointFamily

end Functor

attribute [local instance] uliftCategory

variable {m n : ℕ} (f : ClusterOperad.single.{u} m ⟶ ClusterOperad.single n)

namespace ClusterOperad

/-- A map of sets of clusters as a functor. -/
def arrow : ULift.{u + 1} (Fin 2) ⥤ ClusterOperad.{u} :=
  ULift.downFunctor ⋙ ComposableArrows.mk₁ f

/-- Its values have one position. -/
theorem arrow_hasOnePosition : HasOnePosition (arrow f ⋙ toFinPtd) :=
  hasOnePosition fun ⟨i⟩ => by fin_cases i <;> rfl

/-- The source of an arrow is initial. -/
def isInitialZero : IsInitial (ULift.up.{u + 1} (0 : Fin 2)) :=
  IsInitial.ofUniqueHom (fun d => homOfLE (Fin.zero_le d.down)) fun _ _ => Subsingleton.elim _ _

/-- **The clusters of the target**, united to those of the source. -/
def united : (⟨n⟩ : ClusterNumber.{u}) ⟶ ⟨m⟩ :=
  (unions (arrow_hasOnePosition f) isInitialZero (0 : Fin 1)).app
    (Operation.identity (π := arrow f ⋙ toFinPtd) (ULift.up 1) (0 : Fin 1))

/-- A cluster goes to the one to which it contributes. -/
theorem united_goesTo {c : Fin (n + 1)} {d : Fin (m + 1)} :
    (united f).GoesTo c d ↔ Hom.origin f ⟨(0 : Fin 1), c⟩ = ⟨(0 : Fin 1), d⟩ :=
  Iff.rfl

end ClusterOperad

namespace disjointFamily

open ClusterOperad

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- **Transport along a map of sets of clusters** is the pullback of sheaves along unions. -/
theorem areNaturallyEquivalent_fromSheaves
    {F : (fibre (proj X W) (nerveEquiv.symm (single.{u} m)) : SSet.{u + 1}) ⟶
      fibre (proj X W) (nerveEquiv.symm (single.{u} n))}
    (hF : IsAssociatedFunctor (proj X W) (nerve.edgeMk f) F) :
    AreNaturallyEquivalent (fromSheaves X W m ≫ F) (Prestack.underlyingPullback
      (spreadOver.shrink W (disjointSubsets.join X (united f)) (disjointSubsets.union_join X _)) ≫
        fromSheaves X W n) := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have h := arrow_hasOnePosition f
  have ha := unitedPoints_algebra X W h isInitialZero (0 : Fin 1)
  refine areNaturallyEquivalent_reading (isInitialZero.{u}.to (ULift.up 1)) h ha
    (valueFamily.leftFibrations_lift _ _ (disjointSpreads.leftFibrations_algebra X W))
    (valueFamily.liftsAlongOutputs _ ClusterOperad.output_map_eq) hm.1
    (LanglandsSpectral.hasPartitionExtensions_of_isCoCartesianFamily hm) ?_ ?_ hF
  · refine (fromSheaves_ι X W m).trans (Eq.trans ?_
      (lift_const_reading h ha (ULift.up 0) (eq_zero.{u} m)).symm)
    congr 1
    refine ((identityPoints_unitedPoints X W h isInitialZero (0 : Fin 1) (ULift.up 0)
      (0 : Fin 1)).trans ?_).symm
    exact (congrArg (_ ≫ ·) ((congrArg (disjointSpreads X W).map (output.map_id _)).trans
      ((disjointSpreads X W).map_id _))).trans (Category.comp_id _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fromSheaves_ι X W n)).trans (Eq.trans ?_
      (lift_const_reading h ha (ULift.up 1) (eq_zero.{u} n)).symm))
    refine (underlyingPullback_ofSections (eq_zero.{u} n) _ _ _ ?_).trans ?_
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra _)).trans ?_
      exact valueFamily.value_base _ (disjointSpreads.algebra X W) _
    · congr 1
      exact (identityPoints_unitedPoints X W h isInitialZero (0 : Fin 1) (ULift.up 1)
        (0 : Fin 1)).symm

end disjointFamily

end FurtherNotions

end
