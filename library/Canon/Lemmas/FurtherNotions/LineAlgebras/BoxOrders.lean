/-
The orders of the boxes of the line.
-/
import Canon.Lemmas.FurtherNotions.LineAlgebras.Associative
import Canon.Lemmas.FurtherNotions.LineAlgebras.Boxes

/-!
# The orders of the boxes of the line

A family of boxes of the line is read in the little intervals and among the disks of the line.  The
orders of the intervals, from left to right, are the same for both readings.

## Main definitions and results

* `FurtherNotions.LineAlgebras.boxesOrders`: the order of the boxes.
* `FurtherNotions.LineAlgebras.boxTupleToCubes_comp_toAssNerve`: it is that of the little intervals.
-/

universe u

open CategoryTheory SSet Simplicial Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp FurtherTheory
open Operad.LittleCubesTensor (fibreList leftEnd leftEnd_of mem_fibreList pairwise_fibreList)
open FoundationalLemmas.LittleCubes (homHomeo homHomeo_index slotEquiv toCorner)

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- Of two disjoint boxes the one with the smaller lower end precedes the other. -/
theorem precedes_interval {a b : RnBox 1} (hd : Disjoint (interval a) (interval b))
    (h : a.lo 0 < b.lo 0) : Precedes (interval a) (interval b) := by
  obtain ⟨x, hx, hx'⟩ := exists_between (lt_min (a.lo_lt_hi 0) h)
  obtain ⟨y, hy, hy'⟩ := exists_between (b.lo_lt_hi 0)
  rw [lt_min_iff] at hx'
  exact precedes_of_lt ordConnected_Ioo ordConnected_Ioo hd ⟨hx, hx'.1⟩ ⟨hy, hy'⟩
    (hx'.2.trans hy)

/-- The left end of the little interval of a box in another. -/
theorem leftEnd_toCubeFam_map {U V : BoxTuple 1} (f : U ⟶ V) {i : Fin U.card} {j : Fin V.card}
    (h : f.1 i = some j) :
    leftEnd (homHomeo 1 U.card V.card ((BoxTuple.toCubeFam 1).map f)) i =
      (((U.box i).lo 0 - (V.box j).center 0) / (V.box j).radius 0 + 1) / 2 := by
  refine (leftEnd_of (c := toCorner (RnBox.emb (f.2.1 i j h)))
    (congrArg (slotEquiv 1 V.card) (BoxTuple.slot_of_eq_some f h))).trans ?_
  change ((_ - _) / _ - _ / _ + 1) / 2 = _
  simp only [RnBox.lo]
  ring

/-- The two readings of boxes have the same orders. -/
theorem toCubeFam_comp_orders :
    BoxTuple.toCubeFam 1 ⋙ LittleIntervals.orders = boxOrders := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun U V f => heq_of_eq ?_
  refine IntervalFam.eq_orderMap (boxIntervals.map f)
    (LittleIntervals.orderMap ((BoxTuple.toCubeFam 1).map f)) (fun i => ?_) fun j => ?_
  · exact (LittleIntervals.forgetOrders_map_orderMap _ i).trans
      (congrFun (BoxTuple.index_toCubeFam_map f) i)
  · have key : ∀ {i}, i ∈ fibreList (homHomeo 1 U.card V.card ((BoxTuple.toCubeFam 1).map f)) j →
        f.1 i = some j := fun {i} h => (congrFun (BoxTuple.index_toCubeFam_map f) i).symm.trans
      ((homHomeo_index _ i).symm.trans ((mem_fibreList _).1 h))
    refine (pairwise_fibreList _ j).imp_of_mem fun {a b} ha hb h => ?_
    replace ha := key ha
    replace hb := key hb
    refine precedes_interval (disjoint_interval (f.2.2 a b j ha hb ?_)) ?_
    · rintro rfl
      exact lt_irrefl _ h
    · by_contra! hle
      have hr := ((V.box j).radius_pos 0).le
      exact ((leftEnd_toCubeFam_map f ha).symm.trans_lt
        (h.trans_eq (leftEnd_toCubeFam_map f hb))).not_ge (by gcongr)

/-- The order of the boxes, with values in the associative ∞-operad. -/
def boxesOrders : boxTuples.{u} 1 ⟶ assNerve.{u} :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap boxOrders)

/-- The order of the boxes is that of their little intervals. -/
theorem boxTupleToCubes_comp_toAssNerve : boxTupleToCubes.{u} 1 ≫ toAssNerve = boxesOrders := by
  ext m ⟨x⟩
  refine congrArg ULift.up ((CoherentNerve.toNerveApp_ofOrderFunctor
    LittleIntervals.isConstantOnEdges_orders m.unop.len (x ⋙ BoxTuple.toCubeFam 1)).trans ?_)
  exact congrArg (x ⋙ ·) toCubeFam_comp_orders

end FurtherNotions.LineAlgebras

end
