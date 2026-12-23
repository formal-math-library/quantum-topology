/-
The signature of the corner form of an alternating diagram.
-/
import Canon.Lemmas.Goeritz.Kinds
import Canon.Lemmas.Diagram.AlternatingFaces

/-!
# The corner form of an alternating diagram

In an alternating diagram every face is bounded either by over darts only or by under darts only;
the faces of the first kind are the circles of the all-`A` state and those of the second kind are
the circles of the all-`B` state.  The corner form is negative semidefinite on the functions that
live on the faces of the first kind and positive semidefinite on the functions that live on the
faces of the second kind, and the two forms have kernels of the same dimension.  Hence

`Goeritz.cornerSig D = s_B D - s_A D`

for an alternating diagram `D` (`Goeritz.cornerSig_eq_of_isAlternating`), where `s_A` and `s_B`
count the circles of the all-`A` state and of the all-`B` state.
-/

open QuadraticMap Module

namespace Goeritz

section Abstract

open StateCircles

variable {H : Type*}

/-- A function that is invariant under a permutation of a finite type is constant on its
cycles. -/
theorem eq_of_sameCycle_of_mem_invSpace [Finite H] {φ : Equiv.Perm H} {x : H → ℝ}
    (hx : x ∈ invSpace φ) {d d' : H} (h : φ.SameCycle d d') : x d = x d' := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  have := apply_iterate_of_mem_invSpace hx i d
  rw [← Equiv.Perm.coe_pow] at this
  exact this.symm

/-- Let `α` be the edge involution and `a` a smoothing, both exchanging the two kinds of darts,
and let `φ` be a permutation of the darts that keeps the kind and agrees with `a ∘ α` on the darts
of kind `k`.  Then the functions invariant under `φ` that live on the darts of kind `k` are the
functions on the circles of the smoothing `a`. -/
noncomputable def circleFunctionsEquiv [Finite H] {α a : H → H} {ov : H → Bool}
    {φ : Equiv.Perm H} {k : Bool} (hα : ∀ d, α (α d) = d) (ha : ∀ d, a (a d) = d)
    (hαov : ∀ d, ov (α d) = !ov d) (haov : ∀ d, ov (a d) = !ov d)
    (hφov : ∀ d, ov (φ d) = ov d) (hφ : ∀ d, ov d = k → φ d = a (α d)) :
    (Quotient (circleSetoid α a) → ℝ) ≃ₗ[ℝ] kindFunctions φ ov k where
  toFun f := ⟨fun d => if ov d = k then f (Quotient.mk _ d) else 0, by
    refine ⟨fun d => ?_, fun d hd => if_neg hd⟩
    by_cases h : ov d = k
    · have h' : ov (φ d) = k := by rw [hφov, h]
      have hc : circleSetoid α a d (φ d) := by
        rw [hφ d h]
        exact (circleSetoid α a).trans' (Relation.EqvGen.rel _ _ (Or.inl rfl))
          (Relation.EqvGen.rel _ _ (Or.inr rfl))
      show (if ov (φ d) = k then f (Quotient.mk _ (φ d)) else 0) =
        if ov d = k then f (Quotient.mk _ d) else 0
      rw [if_pos h, if_pos h', Quotient.sound hc]
    · have h' : ¬ ov (φ d) = k := by rw [hφov]; exact h
      show (if ov (φ d) = k then f (Quotient.mk _ (φ d)) else 0) =
        if ov d = k then f (Quotient.mk _ d) else 0
      rw [if_neg h, if_neg h']⟩
  map_add' f g := by
    refine Subtype.ext (funext fun d => ?_)
    show (if ov d = k then (f + g) (Quotient.mk _ d) else 0) =
      (if ov d = k then f (Quotient.mk _ d) else 0) + if ov d = k then g (Quotient.mk _ d) else 0
    split_ifs
    · rfl
    · rw [add_zero]
  map_smul' c f := by
    refine Subtype.ext (funext fun d => ?_)
    show (if ov d = k then (c • f) (Quotient.mk _ d) else 0) =
      c • if ov d = k then f (Quotient.mk _ d) else 0
    split_ifs
    · rfl
    · rw [smul_zero]
  invFun x := Quotient.lift (fun d => (x : H → ℝ) (kindEnd α ov k d)) (fun d d' h =>
    eq_of_sameCycle_of_mem_invSpace (φ := φ) x.2.1
      (sameCycle_kindEnd_of_circle hα ha hαov haov hφ h))
  left_inv f := by
    funext q
    induction q using Quotient.inductionOn with
    | _ d =>
    show (if ov (kindEnd α ov k d) = k then f (Quotient.mk _ (kindEnd α ov k d)) else 0) =
      f (Quotient.mk _ d)
    rw [if_pos (ov_kindEnd hαov k d)]
    congr 1
    apply Quotient.sound
    unfold kindEnd
    split_ifs
    · exact (circleSetoid α a).refl' _
    · exact (circleSetoid α a).symm' (Relation.EqvGen.rel _ _ (Or.inl rfl))
  right_inv x := by
    refine Subtype.ext (funext fun d => ?_)
    show (if ov d = k then (x : H → ℝ) (kindEnd α ov k d) else 0) = (x : H → ℝ) d
    by_cases h : ov d = k
    · rw [if_pos h, kindEnd, if_pos h]
    · rw [if_neg h, x.2.2 d h]

/-- The dimension of the space of invariant functions living on the darts of one kind is the
number of circles of the corresponding smoothing. -/
theorem finrank_kindFunctions_eq_numCircles [Finite H] {α a : H → H} {ov : H → Bool}
    {φ : Equiv.Perm H} {k : Bool} (hα : ∀ d, α (α d) = d) (ha : ∀ d, a (a d) = d)
    (hαov : ∀ d, ov (α d) = !ov d) (haov : ∀ d, ov (a d) = !ov d)
    (hφov : ∀ d, ov (φ d) = ov d) (hφ : ∀ d, ov d = k → φ d = a (α d)) :
    finrank ℝ (kindFunctions φ ov k) = numCircles α a := by
  classical
  have : Fintype (Quotient (circleSetoid α a)) := Fintype.ofFinite _
  rw [← (circleFunctionsEquiv hα ha hαov haov hφov hφ).finrank_eq, finrank_fintype_fun_eq_card,
    numCircles, Nat.card_eq_fintype_card]

end Abstract

open Diagram

/-- Every smoothing arc joins an end of the over strand to an end of the under strand. -/
private theorem isOver_smooth (D : PD) (s : D.State) (d : D.Dart) :
    D.isOver (D.smooth s d) = !D.isOver d := by
  unfold PD.smooth
  split
  · exact D.isOver_rot d.1 d.2
  · exact D.isOver_sub_one d.1 d.2

/-- The two ends of a strand at a crossing are both over or both under. -/
private theorem isOver_opp (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  rw [← D.rot_rot]
  show D.isOver ((D.rot d).1, (D.rot d).2 + 1) = _
  rw [D.isOver_rot, show D.rot d = (d.1, d.2 + 1) from rfl, D.isOver_rot, Bool.not_not]

/-- **The corner form of an alternating diagram.**  The signature of the corner form of an
alternating diagram is the number of circles of its all-`B` state minus the number of circles of
its all-`A` state. -/
theorem cornerSig_eq_of_isAlternating {D : PD} (halt : D.IsAlternating) :
    cornerSig D = (D.numCircles (fun _ => true) : ℤ) - D.numCircles (fun _ => false) := by
  have hrot : ∀ d : D.Dart, D.isOver (D.rot d) = !D.isOver d := fun d => D.isOver_rot d.1 d.2
  have hφov : ∀ d, D.isOver ((D.rotPerm * D.edgePerm) d) = D.isOver d := by
    intro d
    show D.isOver (D.rot (D.edge d)) = D.isOver d
    rw [hrot, halt d, Bool.not_not]
  have hρω : ∀ d, D.rotPerm (D.opp d) = D.opp (D.rotPerm d) := by
    intro d
    show D.rot (D.opp d) = D.opp (D.rot d)
    rw [← D.rot_rot, ← D.rot_rot]
  have hρφ : ∀ d, D.rotPerm ((D.rotPerm * D.edgePerm) d) =
      D.opp ((D.rotPerm * D.edgePerm).symm (D.rotPerm d)) := by
    intro d
    have h1 : (D.rotPerm * D.edgePerm).symm (D.rotPerm d) = D.edge d := by
      rw [Equiv.symm_apply_eq]
      show D.rot d = D.rot (D.edge (D.edge d))
      rw [D.edge_edge]
    rw [h1, ← D.rot_rot]
    rfl
  have key := sig_eq_finrank_sub_finrank (D.rotPerm * D.edgePerm) D.rotPerm D.opp D.isOver hφov
    (isOver_opp D) D.opp_opp hrot hρω hρφ
    ((cornerForm D).restrict (invSpace ⇑(D.rotPerm * D.edgePerm))) (fun x => by
      rw [restrict_apply, cornerForm_apply]
      rfl)
  have hA : finrank ℝ (kindFunctions (D.rotPerm * D.edgePerm) D.isOver true) =
      StateCircles.numCircles D.edge (D.smooth fun _ => false) :=
    finrank_kindFunctions_eq_numCircles D.edge_edge (D.smooth_involutive _) halt
      (isOver_smooth D _) hφov (fun d hd => by rw [halt.faces_apply, if_pos hd])
  have hB : finrank ℝ (kindFunctions (D.rotPerm * D.edgePerm) D.isOver false) =
      StateCircles.numCircles D.edge (D.smooth fun _ => true) :=
    finrank_kindFunctions_eq_numCircles D.edge_edge (D.smooth_involutive _) halt
      (isOver_smooth D _) hφov (fun d hd => by rw [halt.faces_apply, if_neg (by simp [hd])])
  show sig ((cornerForm D).restrict (invSpace ⇑(D.rotPerm * D.edgePerm))) = _
  rw [key, hA, hB, D.numCircles_eq, D.numCircles_eq]
  push_cast
  ring

end Goeritz
