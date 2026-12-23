/-
The frame of the splitting of a lattice.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Slots
import Canon.Lemmas.FurtherTheory.WalkerWang.SharedNode.Frame.Code
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The frame of the splitting

The axes are ordered by the absolute components of the splitting, and each is turned so that its
component is positive. In this frame the order of the six directions along the splitting is
fixed, and so are the nodes at which they attach.

## Main definitions

* `FurtherTheory.WalkerWang.Frame.dirMap`: a direction of the frame as one of the lattice.
* `FurtherTheory.WalkerWang.Frame.endMap`: an end in the frame as one of the lattice.
* `FurtherTheory.WalkerWang.Frame.place`: a frame vector in space.

## Main results

* `FurtherTheory.WalkerWang.Frame.nodeOf_dirMap`: the attachments agree.
* `FurtherTheory.WalkerWang.Frame.mem_ends_endMap`: the ends agree.
* `FurtherTheory.WalkerWang.Frame.det3_place`: determinants in the frame.
-/

namespace FurtherTheory.WalkerWang.Frame

open HigherFusion.WalkerWang

variable (S : HalfSpaceLattice)

/-- The axes in the order of the absolute components of the splitting. -/
noncomputable def axisOrder : Equiv.Perm (Fin 3) := Tuple.sort fun i => |S.f i|

/-- The components of the splitting in the frame. -/
noncomputable def axisLength (i : Fin 3) : ℝ := |S.f (axisOrder S i)|

/-- The components grow strictly, from a positive one. -/
theorem axisLength_lt : 0 < axisLength S 0 ∧ axisLength S 0 < axisLength S 1 ∧
    axisLength S 1 < axisLength S 2 := by
  have hm : Monotone (axisLength S) := Tuple.monotone_sort fun i => |S.f i|
  have hs : StrictMono (axisLength S) :=
    hm.strictMono_of_injective (S.f_abs_injective.comp (axisOrder S).injective)
  exact ⟨abs_pos.2 (S.f_ne_zero _), hs (by decide), hs (by decide)⟩

open scoped Classical in
/-- The direction of the lattice that is a direction of the frame. -/
noncomputable def dirMap : Dir ≃ Fin 3 × Bool where
  toFun d := (axisOrder S d.1, if 0 < S.f (axisOrder S d.1) then d.2 else !d.2)
  invFun d := ((axisOrder S).symm d.1, if 0 < S.f d.1 then d.2 else !d.2)
  left_inv d := by
    obtain ⟨i, b⟩ := d
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> simp
  right_inv d := by
    obtain ⟨i, b⟩ := d
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> simp

/-- The axis of a mapped direction. -/
theorem dirMap_fst (d : Dir) : (dirMap S d).1 = axisOrder S d.1 := rfl

/-- The end of the lattice that is an end in the frame. -/
noncomputable def endMap : End → End
  | Sum.inl d => Sum.inl (dirMap S d)
  | Sum.inr s => Sum.inr s

/-- Different ends in the frame are different in the lattice. -/
theorem endMap_injective : Function.Injective (endMap S) := by
  rintro (d | s) (d' | s') h <;> simp only [endMap] at h
  · rw [(dirMap S).injective (Sum.inl_injective h)]
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · rw [Sum.inr_injective h]

/-- Every end of the lattice is one in the frame. -/
theorem endMap_surjective : Function.Surjective (endMap S)
  | Sum.inl d => ⟨Sum.inl ((dirMap S).symm d), by simp [endMap]⟩
  | Sum.inr s => ⟨Sum.inr s, rfl⟩

/-- The component of a direction along the splitting. -/
theorem endVec_dirMap_dot (d : Dir) :
    ∑ i, S.endVec (Sum.inl (dirMap S d)) i * S.f i =
      if d.2 then axisLength S d.1 else -axisLength S d.1 := by
  obtain ⟨i, b⟩ := d
  rw [S.endVec_inl_dot]
  rcases lt_or_gt_of_ne (S.f_ne_zero (axisOrder S i)) with h | h <;> cases b <;>
    simp [dirMap, axisLength, h, lt_asymm, abs_of_neg, abs_of_pos]

/-- The six directions are listed once. -/
theorem nodup_dirs : dirs.Nodup ∧ ∀ d, d ∈ dirs := by decide

/-- The order along the splitting is that of the ranks. -/
theorem dot_lt_dot_iff (d d' : Dir) :
    ∑ i, S.endVec (Sum.inl (dirMap S d)) i * S.f i <
        ∑ i, S.endVec (Sum.inl (dirMap S d')) i * S.f i ↔ dirRank d < dirRank d' := by
  obtain ⟨h0, h1, h2⟩ := axisLength_lt S
  rw [endVec_dirMap_dot, endVec_dirMap_dot]
  obtain ⟨i, b⟩ := d
  obtain ⟨j, c⟩ := d'
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> simp [dirRank] <;> linarith

/-- A direction leaves in the frame as in the lattice. -/
theorem leaves_endMap (e : End) : S.leaves (endMap S e) = leavesNode e := by
  obtain ⟨h0, h1, h2⟩ := axisLength_lt S
  rcases e with ⟨i, b⟩ | s
  · simp only [endMap, HalfSpaceLattice.leaves, endVec_dirMap_dot, leavesNode]
    fin_cases i <;> cases b <;> simp <;> linarith
  · exact S.leaves_inr s

variable {S}

/-- The missing direction of the frame at a point. -/
noncomputable def missing (S : HalfSpaceLattice) (p : Point) : Option Dir :=
  if p.2.2 = 0 then some ((dirMap S).symm (2, false)) else none

/-- The directions at a point are those present in the frame. -/
theorem hasAxis_dirMap (p : Point) (d : Dir) :
    HalfSpaceLattice.HasAxis p (dirMap S d) ↔ isPresent (missing S p) d = true := by
  by_cases hp : p.2.2 = 0
  · rw [isPresent, decide_eq_true_eq, missing, if_pos hp, ne_eq, Option.some_inj,
      Equiv.symm_apply_eq, eq_comm (a := ((2 : Fin 3), false))]
    simp [HalfSpaceLattice.HasAxis, hp]
  · simp [HalfSpaceLattice.HasAxis, isPresent, missing, hp]

/-- The numbers of nodes agree. -/
theorem nodeNumber_missing (p : Point) : nodeNumber (missing S p) = nodeCount p := by
  by_cases hp : p.2.2 = 0 <;> simp [nodeNumber, missing, nodeCount, hp]

/-- **The attachments agree.** -/
theorem nodeOf_dirMap (p : Point) (d : Dir) :
    (S.nodeOf p (dirMap S d) : ℕ) = nodeIndex (missing S p) d := by
  classical
  have hc : (Finset.univ.filter fun d' : Fin 3 × Bool => HalfSpaceLattice.HasAxis p d' ∧
      ∑ i, S.endVec (Sum.inl d') i * S.f i <
        ∑ i, S.endVec (Sum.inl (dirMap S d)) i * S.f i).card =
      (dirs.filter fun d' => isPresent (missing S p) d' &&
        (dirRank d').blt (dirRank d)).length := by
    rw [← List.toFinset_card_of_nodup (nodup_dirs.1.filter _)]
    refine (Finset.card_equiv (dirMap S) fun d' => ?_).symm
    simp [nodup_dirs.2, hasAxis_dirMap, dot_lt_dot_iff]
  simp only [HalfSpaceLattice.nodeOf, nodeIndex, nodeNumber_missing, hc]

/-- **The ends agree.** -/
theorem mem_ends_endMap (x : Node) (e : End) :
    endMap S e ∈ S.ends x ↔ isEnd (missing S x.1) x.2.1 e = true := by
  rcases e with d | s
  · simp [HalfSpaceLattice.ends, HalfSpaceLattice.IsEndAt, endMap, isEnd, hasAxis_dirMap,
      Fin.ext_iff, nodeOf_dirMap]
  · cases s <;> simp [HalfSpaceLattice.ends, HalfSpaceLattice.IsEndAt, endMap, isEnd,
      nodeNumber_missing]

variable (S)

/-- An axis of the frame as a vector of space. -/
noncomputable def frameAxis (i : Fin 3) : Fin 3 → ℝ := fun l => axisVec (dirMap S (i, true)) l

/-- A frame vector in space. -/
noncomputable def place (v : FrameVector) : Fin 3 → ℝ := fun l =>
  ((v.2.1 : ℝ) + v.1 * axisLength S 0) * frameAxis S 0 l +
    ((v.2.2.1 : ℝ) + v.1 * axisLength S 1) * frameAxis S 1 l +
      ((v.2.2.2 : ℝ) + v.1 * axisLength S 2) * frameAxis S 2 l

/-- A direction of the frame is a combination of its axes. -/
theorem axisVec_dirMap (d : Dir) (l : Fin 3) :
    (axisVec (dirMap S d) l : ℝ) = (dirCoeff d 0 : ℝ) * frameAxis S 0 l +
      (dirCoeff d 1 : ℝ) * frameAxis S 1 l + (dirCoeff d 2 : ℝ) * frameAxis S 2 l := by
  obtain ⟨i, b⟩ := d
  rcases lt_or_gt_of_ne (S.f_ne_zero (axisOrder S i)) with h | h <;>
    fin_cases i <;> cases b <;>
    simp at h <;> simp [frameAxis, dirCoeff, dirMap, axisVec, h, lt_asymm]

/-- The splitting is the combination of the axes with its components. -/
theorem f_eq_combination (l : Fin 3) :
    S.f l = axisLength S 0 * frameAxis S 0 l + axisLength S 1 * frameAxis S 1 l +
      axisLength S 2 * frameAxis S 2 l := by
  have key : ∀ i, axisLength S i * frameAxis S i l =
      if axisOrder S i = l then S.f l else 0 := fun i => by
    by_cases hl : axisOrder S i = l
    · subst hl
      rcases lt_or_gt_of_ne (S.f_ne_zero (axisOrder S i)) with h | h <;>
        simp [frameAxis, dirMap, axisVec, axisLength, h, lt_asymm, abs_of_neg, abs_of_pos]
    · simp [frameAxis, dirMap, axisVec, hl, Ne.symm hl]
  have hsum : ∑ i, (if axisOrder S i = l then S.f l else 0) = S.f l := by
    rw [Equiv.sum_comp (axisOrder S) fun j => if j = l then S.f l else 0]
    simp
  rw [key, key, key]
  conv_lhs => rw [← hsum, Fin.sum_univ_three]

/-- An end in the frame, in space. -/
theorem endVec_endMap (e : End) : S.endVec (endMap S e) = place S (nodeVector (Sum.inl e)) := by
  funext l
  rcases e with d | s
  · simp [endMap, HalfSpaceLattice.endVec, place, nodeVector, axisVec_dirMap]
  · cases s
    · simp [endMap, HalfSpaceLattice.endVec, place, nodeVector, f_eq_combination S l]
      ring
    · simp [endMap, HalfSpaceLattice.endVec, place, nodeVector, f_eq_combination S l]

/-- The vector of a corner, in space. -/
theorem corner_eq_place (u w : Dir) :
    (fun l => (axisVec (dirMap S u) l : ℝ) + axisVec (dirMap S w) l) =
      place S (nodeVector (Sum.inr (u, w))) := by
  funext l
  simp only [place, nodeVector, axisVec_dirMap, Int.cast_add, Int.cast_zero]
  ring

/-- The orientation of the frame. -/
noncomputable def orientation : ℝ := det3 (frameAxis S 0) (frameAxis S 1) (frameAxis S 2)

/-- The frame is a frame. -/
theorem orientation_ne_zero : orientation S ≠ 0 := by
  have hinj := (axisOrder S).injective
  have h01 : axisOrder S 0 ≠ axisOrder S 1 := hinj.ne (by decide)
  have h02 : axisOrder S 0 ≠ axisOrder S 2 := hinj.ne (by decide)
  have h12 : axisOrder S 1 ≠ axisOrder S 2 := hinj.ne (by decide)
  have key : ∀ (a b c : Fin 3) (s t u : Bool), a ≠ b → a ≠ c → b ≠ c →
      det3 (fun l => (axisVec (a, s) l : ℝ)) (fun l => (axisVec (b, t) l : ℝ))
        (fun l => (axisVec (c, u) l : ℝ)) ≠ 0 := by
    intro a b c s t u hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
        | exact absurd rfl hab
        | exact absurd rfl hac
        | exact absurd rfl hbc
        | (cases s <;> cases t <;> cases u <;> simp [det3, axisVec])
  exact key _ _ _ _ _ _ h01 h02 h12

/-- **Determinants in the frame**: the orientation times the determinant of the coefficients. -/
theorem det3_place (a b c : FrameVector) :
    det3 (place S a) (place S b) (place S c) = orientation S *
      (((detForm a b c).1 : ℝ) + (detForm a b c).2.1 * axisLength S 0 +
        (detForm a b c).2.2.1 * axisLength S 1 + (detForm a b c).2.2.2 * axisLength S 2) := by
  obtain ⟨k, a0, a1, a2⟩ := a
  obtain ⟨l, b0, b1, b2⟩ := b
  obtain ⟨m, c0, c1, c2⟩ := c
  simp only [det3, place, orientation, detForm, intDet]
  push_cast
  ring

end FurtherTheory.WalkerWang.Frame
