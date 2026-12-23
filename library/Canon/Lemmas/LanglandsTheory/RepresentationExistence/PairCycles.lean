import Canon.DerivedGeometry.DG.EdgeMap
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedDegreeZero
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexModules

/-!
# Cycles of degree zero of pairs

A map of pairs moves cycles and classes of degree zero.  A cycle of a module of a tuple has a cycle
at level zero of the forms, and the edge of a map of pairs moves these as the map does.

## Main results

* `LanglandsTheory.pairPushClass_mk`;
* `LanglandsTheory.single_levelZeroCycle`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- Two cycles of degree zero have one class exactly when their difference bounds. -/
theorem mk_eq_mk_iff_sub_mem_boundaries {R : CommDGAlgCat.{u} k} (N : DGModule R.obj)
    (v w : N.cycles 0) :
    (QuotientAddGroup.mk v : N.homology 0) = QuotientAddGroup.mk w ↔
      v.1 - w.1 ∈ N.boundaries 0 :=
  (QuotientAddGroup.eq_iff_sub_mem
    (N := (N.boundaries 0).addSubgroupOf (N.cycles 0))).trans AddSubgroup.mem_addSubgroupOf

variable {X Y : SemifreePair k}

/-- The image of a cycle of degree zero under a map of pairs. -/
def pairPushCycle (f : X ⟶ Y) (v : X.module.toDGModule.cycles 0) :
    Y.module.toDGModule.cycles 0 :=
  ⟨DGModuleOver.Hom.apply f v.1, DGModuleOver.Hom.apply_mem f v.2.1,
    (DGModuleOver.Hom.apply_d f v.1).symm.trans
      ((congrArg (DGModuleOver.Hom.apply f) (show X.module.toDGModule.d v.1 = 0 from v.2.2)).trans
        (map_zero f.map.toLinearMap))⟩

/-- A map of pairs on classes of degree zero. -/
def pairPushClass (f : X ⟶ Y) : X.module.toDGModule.homology 0 →ₛₗ[
    (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap f)).toRingHom]
      Y.module.toDGModule.homology 0 :=
  DGModule.homologyMapAlong (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0

/-- The class of a cycle goes to the class of its image. -/
theorem pairPushClass_mk (f : X ⟶ Y) (v : X.module.toDGModule.cycles 0) :
    pairPushClass f (QuotientAddGroup.mk v) = QuotientAddGroup.mk (pairPushCycle f v) :=
  (DGModule.homologyMapAlong_mk (SemifreePair.algMap f) (DGModuleOver.Hom.map f) 0 v).trans
    (congrArg QuotientAddGroup.mk (Subtype.ext rfl))

variable (M : SemifreeTuple k) (j : Fin M.index.card)

/-- The scalars of a tuple inside those of level zero. -/
abbrev levelScalars : M.alg.1 ⟶ (tensorForms M.alg.1).obj (op ⦋0⦌) :=
  (constIncl M.alg.1).app (op ⦋0⦌)

/-- A module of a tuple maps to its level zero, semilinearly. -/
abbrev levelToBase : (M.obj j).toDGModule ⟶
    (levelModule M j).restrictScalars (levelScalars M).hom :=
  DGModule.toBaseChangeHom (levelScalars M).hom (M.obj j)

omit M j in
/-- The cycle that a cycle gives in a base change. -/
def baseChangedCycle {R S : CommDGAlgCat.{u} k} (φ : R ⟶ S) (P : SemifreeModule R.obj)
    (v : P.toDGModule.cycles 0) : (P.baseChange φ.hom).toDGModule.cycles 0 :=
  ⟨P.toBaseChange φ.hom v.1, P.toBaseChange_mem φ.hom v.2.1,
    (P.toBaseChange_d φ.hom v.1).symm.trans
      ((congrArg (P.toBaseChange φ.hom) (show P.toDGModule.d v.1 = 0 from v.2.2)).trans
        (map_zero (P.toBaseChange φ.hom)))⟩

/-- The cycle at level zero of the forms of a cycle of a module of a tuple. -/
abbrev levelZeroCycle (v : (M.obj j).toDGModule.cycles 0) : (levelModule M j).cycles 0 :=
  baseChangedCycle (levelScalars M) (M.obj j) v

omit M j in
/-- The edge of a map of pairs moves cycles at level zero as the map. -/
theorem single_levelZeroCycle (f : X ⟶ Y) (v : X.module.toDGModule.cycles 0)
    {hv : (levelZeroCycle X.tuple (0 : Fin 1) v).1 ∈ (levelModule X.tuple (0 : Fin 1)).deg 0} :
    ((tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).maps (0 : Fin 1)).single (0 : Fin 1) 0
        (levelZeroCycle X.tuple (0 : Fin 1) v).1 hv =
      (levelZeroCycle Y.tuple (0 : Fin 1) (pairPushCycle f v)).1 := by
  have h : Koszul.fibre (tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).indexHom (0 : Fin 1) =
      {(0 : Fin 1)} := by
    rw [tupleExtension_indexHom]
    exact ModuleTuple.fibre_id _
  refine Eq.trans ?_
    (SemifreePair.coe_onDegree_tupleExtension f (op ⦋0⦌) (0 : Fin 1) h v.2.1)
  exact (ModuleTuple.coe_onDegree _ h 0 _
    (DGModule.slot (fun b => ((X.tuple.level (op ⦋0⦌)).obj b).zeroHomog) (0 : Fin 1)
      ⟨0, (levelZeroCycle X.tuple (0 : Fin 1) v).1, hv⟩) (Function.update_self ..)).symm

end LanglandsTheory

end
