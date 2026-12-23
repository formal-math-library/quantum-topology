/-
The visits of loops in the frame of the splitting.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Axes

/-!
# Visits in the frame

A visit of a loop is at a corner of its plaquette, between two directions of the frame. They
give its ends and its vector into the plaquette, and with the vertex they give the plaquette.

## Main definitions

* `FurtherTheory.WalkerWang.Frame.cornerPlaquette`: the plaquette of a corner.

## Main results

* `FurtherTheory.WalkerWang.Frame.exists_corner`: the corner of a visit.
* `FurtherTheory.WalkerWang.Frame.cornerPlaquette_swap`: a corner has no preferred side.
-/

namespace FurtherTheory.WalkerWang.Frame

open HigherFusion.WalkerWang HalfSpaceLattice

/-- The square with a corner at `p` between two directions: its least corner and normal axis. -/
def cornerPlaquette (p : Point) (u w : Fin 3 × Bool) : Plaquette :=
  ((if u = (0, false) ∨ w = (0, false) then p.1 - 1 else p.1,
    if u = (1, false) ∨ w = (1, false) then p.2.1 - 1 else p.2.1,
    if u = (2, false) ∨ w = (2, false) then p.2.2 - 1 else p.2.2), -(u.1 + w.1))

/-- Both orders of the directions of a corner give one square. -/
theorem cornerPlaquette_swap (p : Point) (u w : Fin 3 × Bool) :
    cornerPlaquette p w u = cornerPlaquette p u w := by
  simp only [cornerPlaquette, or_comm, add_comm w.1]

/-- A visit in the list of a corner, in terms of the directions of the frame. -/
theorem corner_spec (S : HalfSpaceLattice) {p : Point} {U W : Dir} {v : Visit}
    (hU : HasAxis p (dirMap S U)) (hW : HasAxis p (dirMap S W)) (hUW : U.1 ≠ W.1)
    (hv : v ∈ S.cornerVisits p (dirMap S U) (dirMap S W)) :
    (U, W) ∈ cornersAt (missing S p) v.node.2.1 ∧
      v.inward = place S (nodeVector (Sum.inr (U, W))) ∧
      v.back = endMap S (endToward (missing S p) v.node.2.1 U) ∧
      v.forth = endMap S (endToward (missing S p) v.node.2.1 W) := by
  simp only [HalfSpaceLattice.cornerVisits, List.mem_map, List.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  have hi := nodeOf_dirMap (S := S) p U
  have hj := nodeOf_dirMap (S := S) p W
  have hiN := (S.nodeOf p (dirMap S U)).isLt
  have hjN := (S.nodeOf p (dirMap S W)).isLt
  simp only [Visit.back, Visit.forth, Visit.inward]
  rw [hi] at ht hiN ⊢
  rw [hj] at ht hjN ⊢
  set i := nodeIndex (missing S p) U
  set j := nodeIndex (missing S p) W
  set q := if i ≤ j then i + t else i - t with hqdef
  have hq : min i j ≤ q ∧ q ≤ max i j := by
    rw [hqdef]
    split_ifs <;> omega
  have hmin : min q (nodeCount p - 1) = q := by omega
  rw [hmin]
  refine ⟨?_, corner_eq_place S U W, ?_, ?_⟩
  · simp only [cornersAt, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
      decide_eq_true_eq, Nat.ble_eq]
    exact ⟨⟨U, nodup_dirs.2 U, W, nodup_dirs.2 W, rfl⟩,
      ⟨⟨⟨(hasAxis_dirMap p U).1 hU, (hasAxis_dirMap p W).1 hW⟩, hUW⟩, hq.1⟩, hq.2⟩
  · simp only [endToward]
    by_cases h : q = i
    · have hb : (i == q) = true := by simp [h]
      rw [if_pos h, hb]
      rfl
    · have hb : (i == q) = false := by simp [Ne.symm h]
      rw [if_neg h, hb]
      refine congrArg Sum.inr (Bool.eq_iff_iff.2 ?_)
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.blt, Nat.ble_eq]
      rw [hqdef] at h ⊢
      split_ifs at h ⊢ <;> omega
  · simp only [endToward]
    by_cases h : q = j
    · have hb : (j == q) = true := by simp [h]
      rw [if_pos h, hb]
      rfl
    · have hb : (j == q) = false := by simp [Ne.symm h]
      rw [if_neg h, hb]
      refine congrArg Sum.inr (Bool.eq_iff_iff.2 ?_)
      simp only [decide_eq_true_eq, Nat.blt, Nat.ble_eq]
      rw [hqdef] at h ⊢
      split_ifs at h ⊢ <;> omega

/-- **The corner of a visit**: two directions of the frame at its vertex, which give its ends, its
vector into the plaquette, and the plaquette. -/
theorem exists_corner (S : HalfSpaceLattice) (P : Plaquette) (k : Fin (loopLength S P)) :
    ∃ U W : Dir,
      (U, W) ∈ cornersAt (missing S (visit S P k).node.1) (visit S P k).node.2.1 ∧
      (visit S P k).inward = place S (nodeVector (Sum.inr (U, W))) ∧
      (visit S P k).back =
        endMap S (endToward (missing S (visit S P k).node.1) (visit S P k).node.2.1 U) ∧
      (visit S P k).forth =
        endMap S (endToward (missing S (visit S P k).node.1) (visit S P k).node.2.1 W) ∧
      cornerPlaquette (visit S P k).node.1 (dirMap S U) (dirMap S W) = P := by
  obtain ⟨p, n⟩ := P
  have hv : visit S (p, n) k ∈ S.visits (p, n) := List.get_mem _ _
  revert hv
  generalize visit S (p, n) k = v
  intro hv
  set i := n + 1 with hi
  set j := n + 2 with hj
  have hij : i ≠ j := by simp [i, j]
  have main : ∀ q u w, u.1 ≠ w.1 → HasAxis q u → HasAxis q w → cornerPlaquette q u w = (p, n) →
      v ∈ S.cornerVisits q u w → ∃ U W : Dir,
        (U, W) ∈ cornersAt (missing S v.node.1) v.node.2.1 ∧
        v.inward = place S (nodeVector (Sum.inr (U, W))) ∧
        v.back = endMap S (endToward (missing S v.node.1) v.node.2.1 U) ∧
        v.forth = endMap S (endToward (missing S v.node.1) v.node.2.1 W) ∧
        cornerPlaquette v.node.1 (dirMap S U) (dirMap S W) = (p, n) := by
    intro q u w huw hu hw hsq hv
    refine ⟨(dirMap S).symm u, (dirMap S).symm w, ?_⟩
    obtain rfl : v.node.1 = q := cornerVisits_fst S q u w hv
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h := corner_spec S (U := (dirMap S).symm u) (W := (dirMap S).symm w)
      (by rwa [Equiv.apply_symm_apply]) (by rwa [Equiv.apply_symm_apply])
      (fun e => huw (by
        rw [← Equiv.apply_symm_apply (dirMap S) u, ← Equiv.apply_symm_apply (dirMap S) w,
          dirMap_fst, dirMap_fst, e]))
      (by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hsq⟩
  change v ∈ S.cornerVisits p (j, true) (i, true) ++
    S.cornerVisits (step p i) (i, false) (j, true) ++
    S.cornerVisits (step (step p i) j) (j, false) (i, false) ++
    S.cornerVisits (step p j) (i, true) (j, false) at hv
  simp only [List.mem_append] at hv
  obtain ⟨x, y, z⟩ := p
  rcases hv with ((hv | hv) | hv) | hv <;> refine main _ _ _ ?_ ?_ ?_ ?_ hv <;>
    first
      | exact hij
      | exact hij.symm
      | (fin_cases n <;> simp [i, j, step, HasAxis, cornerPlaquette] <;> decide)

end FurtherTheory.WalkerWang.Frame
