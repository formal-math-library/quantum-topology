import Canon.Lemmas.InfinityCat.SpanDiagram.TupleEvaluation
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleMapFunctor
import Canon.Lemmas.IntegralTransform.Surface.TupleComparison
import Canon.Lemmas.IntegralTransform.Surface.TupleSheaves

/-!
# The comparison of sheaves on tuples with sheaves

The coCartesian sections of modules on the points of tuples of prestacks compute quasi-coherent
sheaves, strictly naturally for pullback: at one prestack they are its sheaves, on a tuple the
product of those on the entries, and at two equal entries they give tensor triples.

## Main results

* `DerivedGeometry.Prestack.nonempty_tupleComparison_tupleSheaves`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The family of a pullback. -/
theorem qcPullback_family {Y' Y : Prestack k} (f : Y' ⟶ Y) :
    qcPullback f ≫ (QCTensor Y').ι ≫ fst _ _ =
      ((QCTensor Y).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (simplicialPointsMap f)).app (simplicialModuleFamily k) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  rfl

/-- The sections along spread points commute with pullback. -/
theorem spreadFamily_natural {n : ℕ} {K : SSet.{u + 1}} {Y' Y : Prestack k} (f : Y' ⟶ Y)
    (Φ : K ⟶ nerve (PointedTuple.Pattern.{u + 1} n)) :
    (tupleSheaves k).map ((PointedTuple.constant n).map f.op) ▷ K ≫
        PointedTuple.spreadFamily (simplicialModuleFamilyProj k)
          ((simplicialPointsOver k).obj Y') Φ =
      PointedTuple.spreadFamily (simplicialModuleFamilyProj k)
          ((simplicialPointsOver k).obj Y) Φ ≫ qcPullback f :=
  PointedTuple.whiskerRight_spreadFamily (simplicialModuleFamilyProj k) Φ
    ((simplicialPointsOver k).map f) (qcPullback f) (qcPullback_proj f) (qcPullback_family f)

/-- The component at a sheaf of the sections along an edge of spread points is coCartesian. -/
theorem isCoCartesianEdge_homotopyTrace_spreadFamily
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) (Y : Prestack k) {n : ℕ}
    (Φ : Δ[1] ⟶ nerve (PointedTuple.Pattern.{u + 1} n))
    (z : ((tupleSheaves k).obj ((PointedTuple.constant n).obj (op Y))) _⦋0⦌) :
    IsCoCartesianEdge (qcProj Y)
      (homotopyTrace (PointedTuple.spreadFamily (simplicialModuleFamilyProj k)
        ((simplicialPointsOver k).obj Y) Φ) z) := by
  have h := PointedTuple.isCoCartesianEdge_spreadFamily (simplicialModuleFamilyProj k) hq.1
    ((simplicialPointsOver k).obj Y) Φ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) z
  refine (congrArg (IsCoCartesianEdge (qcProj Y)) ?_).mpr h
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine congrArg ((PointedTuple.spreadFamily (simplicialModuleFamilyProj k)
    ((simplicialPointsOver k).obj Y) Φ).app _) (Prod.ext ?_ rfl)
  exact const_app_one (A := (Δ[1] : SSet.{u + 1})) z (SSet.yonedaEquiv (𝟙 _))

/-- The pointed map of an inert map out of two equal entries. -/
theorem under_rho_eq (P : Over (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (i : Fin 2) :
    Under.mk (FinPtd.rho.{u + 1} 2 i) =
      (PointedTuple.precomp (((PointedTuple.constant 2).obj (op P)).inert i)).obj
        ((PointedTuple.atLevel.{u + 1} (0 : Fin 1)).obj ⟨0⟩).obj := by
  refine congrArg Under.mk (funext fun j => ?_)
  have key : FinPtd.rho.{u + 1} 2 i j = (if j = i then some (0 : Fin 1) else none).bind
      (PointedTuple.atLevelMap.{u + 1} (0 : Fin 1) ⟨0⟩) := by
    by_cases hj : j = i
    · rw [if_pos hj, Option.bind_some, FinPtd.rho, if_pos hj]
      rfl
    · rw [if_neg hj, Option.bind_none, FinPtd.rho, if_neg hj]
      rfl
  exact key

/-- **Sheaves on tuples compare with sheaves.** -/
theorem nonempty_tupleComparison_tupleSheaves
    (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k)) :
    Nonempty (TupleComparison (tupleSheaves k)) := by
  let q := simplicialModuleFamilyProj k
  let P : Prestack k → Over (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) :=
    (simplicialPointsOver k).obj
  have hmap : ∀ {X X' : PointedTuple (Prestack k)} (a : X ⟶ X'), (tupleSheaves k).map a =
      (PointedTuple.tupleSections q).map
        ((PointedTuple.mapFunctor (simplicialPointsOver k)).map a) := fun _ => rfl
  refine ⟨{
    quasicategory := quasicategory_tupleSheaves hq
    components := fun X => ?_
    eval := fun Y => PointedTuple.evalOne q (P Y)
    eval_isEquivalence := fun Y => PointedTuple.isEquivalence_evalOne q hq (P Y)
    eval_natural := fun {Y' Y} f => ?_
    evalPair := fun Y => PointedTuple.spreadAt q (P Y) (Under.mk (𝟙 (FinPtd.of.{u + 1} 2)))
    projection := fun Y i =>
      PointedTuple.spreadFamily q (P Y) (PointedTuple.patternEdge (FinPtd.rho.{u + 1} 2 i))
    tensor := fun Y =>
      PointedTuple.spreadFamily q (P Y) (PointedTuple.patternEdge (FinPtd.fold.{u + 1} 2))
    projection_start := fun Y i => PointedTuple.ι₀_spreadFamily_patternEdge q (P Y) _
    projection_end := fun Y i => ?_
    projection_proj := fun Y i => ?_
    projection_isCoCartesian := fun Y i z => ?_
    tensor_start := fun Y => PointedTuple.ι₀_spreadFamily_patternEdge q (P Y) _
    tensor_end := fun Y => ?_
    tensor_proj := fun Y => ?_
    tensor_isCoCartesian := fun Y z => ?_
    projection_natural := fun {Y' Y} f i => ?_
    tensor_natural := fun {Y' Y} f => ?_ }⟩
  · have e : (Pi.lift fun i : Fin X.index.card => (tupleSheaves k).map (X.inert i)) =
        Pi.lift fun i : Fin X.index.card => (PointedTuple.tupleSections q).map
          (((PointedTuple.mapFunctor (simplicialPointsOver k)).obj X).inert i) :=
      congrArg (fun F => Pi.lift F) (funext fun i =>
        (hmap _).trans (congrArg _
          (PointedTuple.mapFunctor_map_inert (simplicialPointsOver k) X i)))
    exact e ▸ hq.isEquivalence_pi_tupleSections_inert
      ((PointedTuple.mapFunctor (simplicialPointsOver k)).obj X)
  · exact PointedTuple.evalOne_natural q ((simplicialPointsOver k).map f) (qcPullback f)
      (qcPullback_proj f) (qcPullback_family f)
  · refine (PointedTuple.ι₁_spreadFamily_patternEdge q (P Y) _).trans ?_
    refine (PointedTuple.spreadAt_eq q (P Y) (((PointedTuple.constant 2).obj (op (P Y))).inert i)
      (fun _ _ _ => rfl) (under_rho_eq (P Y) i)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (fun a => (PointedTuple.tupleSections q).map a ≫
      PointedTuple.evalOne q (P Y) ≫
        (MarkedPair.sectionsAt q ((P Y).hom ▷ NFin.{u + 1}) (NFin.pt 1)).ι)
      (PointedTuple.mapFunctor_map_inert (simplicialPointsOver k)
        ((PointedTuple.constant 2).obj (op Y)) i).symm)
  · exact (PointedTuple.spreadFamily_proj q (P Y) _).trans
      (congrArg (snd _ _ ≫ ·) (PointedTuple.patternEdge_target _))
  · exact isCoCartesianEdge_homotopyTrace_spreadFamily hq Y _ z
  · refine (PointedTuple.ι₁_spreadFamily_patternEdge q (P Y) _).trans ?_
    refine (PointedTuple.spreadAt_eq q (P Y) ((PointedTuple.mapFunctor
      (simplicialPointsOver k)).map (PointedTuple.fold 2 Y))
        (fun _ _ _ => (simplicialPointsOver k).map_id Y)
        (congrArg Under.mk (funext fun j => rfl))).trans ?_
    exact Category.assoc _ _ _
  · exact (PointedTuple.spreadFamily_proj q (P Y) _).trans
      (congrArg (snd _ _ ≫ ·) (PointedTuple.patternEdge_target _))
  · exact isCoCartesianEdge_homotopyTrace_spreadFamily hq Y _ z
  · exact spreadFamily_natural f _
  · exact spreadFamily_natural f _

end DerivedGeometry.Prestack
