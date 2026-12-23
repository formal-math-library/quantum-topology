/-
Laminations with all their holes turned to the orientation of the surface.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Mirror
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Reversal

/-!
# Turning the holes of a lamination

Every integral `X`-lamination can be replaced by one with the same curves whose holes all have the
orientation of the surface. A hole that has another hole on the other side of an edge is turned on
the same ribbon graph. A component of the graph with a single hole is replaced by its mirror image.

## Main definitions and statements

* `Published2.Links.CanonicalFunction.mirrorOn`: the graph with some components replaced by their
  mirror images.
* `Published2.Links.CanonicalFunction.exists_turned`: the lamination with all holes turned.
-/

namespace Published2.Links.CanonicalFunction

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint
open ConjectureProofs.FGDuality ConjectureProofs.FGDuality.Reversal

/-- A map that sends each step of a permutation into a cycle sends cycles into cycles. -/
theorem sameCycle_map {α β : Type*} {f : Equiv.Perm α} {g : Equiv.Perm β} (m : α → β)
    (h : ∀ d, g.SameCycle (m d) (m (f d))) {a b : α} (hab : f.SameCycle a b) :
    g.SameCycle (m a) (m b) := by
  obtain ⟨n, rfl⟩ := hab
  induction n using Int.induction_on with
  | zero => exact .refl _ _
  | succ n ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    exact ih.trans (h _)
  | pred n ih =>
    have := h ((f ^ (-(n : ℤ) - 1)) a)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
    exact ih.trans this.symm

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  {S : Finset Γ.Hole} (hS : ∀ d, Γ.hole d ∈ S → Γ.hole (otherEnd d) = Γ.hole d)

include hS

omit [Fintype E] [DecidableEq E] in
/-- The edge ends at the holes of `S` are those of whole components. -/
theorem hole_mem_iff (d : E × Bool) :
    (Γ.hole (Γ.rot d) ∈ S ↔ Γ.hole d ∈ S) ∧ (Γ.hole (otherEnd d) ∈ S ↔ Γ.hole d ∈ S) := by
  have h : ∀ d, Γ.hole d ∈ S → Γ.hole (Γ.rot d) ∈ S := fun d hd => by
    rwa [hole_rot_eq Γ (fun d' h' => (hS d' (h' ▸ hd)).trans h') rfl]
  refine ⟨⟨fun hd => ?_, h d⟩, fun hd => ?_, fun hd => hS d hd ▸ hd⟩
  · simpa only [Γ.rot_rot_rot] using h _ (h _ hd)
  · have := hS _ hd
    rw [otherEnd_otherEnd_eq] at this
    rwa [this]

omit hS in
/-- The graph with the components of the holes of `S` replaced by their mirror images, when these
components have no other hole. -/
def mirrorOn (hS : ∀ d, Γ.hole d ∈ S → Γ.hole (otherEnd d) = Γ.hole d) :
    TrivalentRibbonGraph E where
  rot :=
    { toFun d := if Γ.hole d ∈ S then Γ.rot (Γ.rot d) else Γ.rot d
      invFun d := if Γ.hole d ∈ S then Γ.rot d else Γ.rot (Γ.rot d)
      left_inv d := by
        by_cases h : Γ.hole d ∈ S <;> simp [h, hole_mem_iff Γ hS, Γ.rot_rot_rot]
      right_inv d := by
        by_cases h : Γ.hole d ∈ S <;> simp [h, hole_mem_iff Γ hS, Γ.rot_rot_rot] }
  rot_rot_rot d := by by_cases h : Γ.hole d ∈ S <;> simp [h, hole_mem_iff Γ hS, Γ.rot_rot_rot]
  rot_ne d := by
    by_cases h : Γ.hole d ∈ S
    · simpa [h] using fun e => Γ.rot_ne d (by rw [← e, Γ.rot_rot_rot, e])
    · simpa [h] using Γ.rot_ne d

/-- In the reversed components the turns are exchanged. -/
theorem turns_mirrorOn (d : E × Bool) :
    (mirrorOn Γ hS).left d = (if Γ.hole d ∈ S then Γ.right d else Γ.left d) ∧
      (mirrorOn Γ hS).right d = if Γ.hole d ∈ S then Γ.left d else Γ.right d := by
  have hr : ∀ d, (mirrorOn Γ hS).rot d =
    if Γ.hole d ∈ S then Γ.rot (Γ.rot d) else Γ.rot d := fun d => rfl
  have h2 : ∀ d, Γ.left d = Γ.rot (Γ.rot (otherEnd d)) := fun d =>
    (left_eq_iff Γ d _).2 (Γ.rot_rot_rot _)
  have hm := hole_mem_iff Γ hS
  refine ⟨(left_eq_iff _ _ _).2 ?_, (hr _).trans ?_⟩
  · rw [hr]
    by_cases h : Γ.hole d ∈ S <;> simp [h, hm, right_apply, h2, Γ.rot_rot_rot]
  · by_cases h : Γ.hole d ∈ S <;> simp [h, hm, right_apply, h2]

omit [Fintype E] [DecidableEq E] in
/-- The turns lead to the same component. -/
theorem hole_right_mem_iff (d : E × Bool) : Γ.hole (Γ.right d) ∈ S ↔ Γ.hole d ∈ S := by
  rw [right_apply, (hole_mem_iff Γ hS _).1, (hole_mem_iff Γ hS _).2]

/-- Reversing components that have a single hole does not change the holes. -/
theorem hole_mirrorOn_eq_iff (d d' : E × Bool) :
    (mirrorOn Γ hS).hole d = (mirrorOn Γ hS).hole d' ↔ Γ.hole d = Γ.hole d' := by
  have hl := turns_mirrorOn Γ hS
  have hr := hole_right_mem_iff Γ hS
  have hm := hole_mem_iff Γ hS
  have key : ∀ a b, Γ.hole a = Γ.hole b → (mirrorOn Γ hS).left.SameCycle
      (if Γ.hole a ∈ S then otherEnd a else a) (if Γ.hole b ∈ S then otherEnd b else b) :=
    fun a b h => sameCycle_map (fun d => if Γ.hole d ∈ S then otherEnd d else d) (fun d => by
      by_cases h : Γ.hole d ∈ S
      · refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
        simp [h, hole_left_eq, hm, hl, right_apply, otherEnd_otherEnd_eq, rot_left]
      · exact ⟨1, by simp [h, hole_left_eq, hl]⟩) (Quotient.exact h)
  have hm' : ∀ a, (mirrorOn Γ hS).left.SameCycle a (if Γ.hole a ∈ S then otherEnd a else a) :=
    fun a => by
      by_cases h : Γ.hole a ∈ S
      · simpa [h, hm, otherEnd_otherEnd_eq] using key _ _ (hS a h)
      · rw [if_neg h]
  refine ⟨fun h => Quotient.sound (sameCycle_map id (fun a => ?_) (Quotient.exact h)),
    fun h => Quotient.sound ((hm' d).trans ((key d d' h).trans (hm' d').symm))⟩
  refine Quotient.exact (show Γ.hole a = Γ.hole _ from ?_)
  rw [id, (hl a).1]
  by_cases h : Γ.hole a ∈ S
  · rw [if_pos h, ← hS _ ((hr a).2 h), hole_otherEnd_right, hS a h]
  · rw [if_neg h, hole_left_eq]

omit hS in
/-- The point on the graph with reversed components that has the opposite coordinates in them. -/
def mirrorCoord (S : Finset Γ.Hole) (x : E → ℤ) (e : E) : ℤ :=
  if Γ.hole (e, false) ∈ S then -x e else x e

/-- The coordinate can be read at both ends of an edge. -/
theorem mirrorCoord_fst (x : E → ℤ) (d : E × Bool) :
    mirrorCoord Γ S x d.1 = if Γ.hole d ∈ S then -x d.1 else x d.1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · have := (hole_mem_iff Γ hS (e, false)).2
    change Γ.hole (e, true) ∈ S ↔ _ at this
    simp only [mirrorCoord, this]

/-- **The opposite coordinates on the reversed components have the same curves.** -/
theorem curveValue_mirrorOn {K : Type*} [Field K] (a : E → K) (x : E → ℤ) :
    (ofCoord (mirrorCoord Γ S x) : XTropicalPoint (mirrorOn Γ hS)).curveValue a =
      (ofCoord x : XTropicalPoint Γ).curveValue a := by
  have hl := turns_mirrorOn Γ hS
  have hr := hole_right_mem_iff Γ hS
  have hm := hole_mem_iff Γ hS
  have hy := mirrorCoord_fst Γ hS x
  refine curveValue_of_equiv (ofCoord x) (ofCoord (mirrorCoord Γ S x)) a
    { toFun v := (v.1, if Γ.hole v.1 ∈ S then -1 - v.2 else v.2)
      invFun v := (v.1, if Γ.hole v.1 ∈ S then -1 - v.2 else v.2)
      left_inv v := by by_cases h : Γ.hole v.1 ∈ S <;> simp [h]
      right_inv v := by by_cases h : Γ.hole v.1 ∈ S <;> simp [h] } 1 (fun v => rfl) (fun d => rfl)
    (fun d => rfl) ?_ ?_ ?_ ?_
  · rintro ⟨d, j⟩
    by_cases h : Γ.hole d ∈ S
    · by_cases hj : j < 0
      · have : ¬ (-1 - j < 0) := by omega
        simp [XTropicalPoint.next, ofCoord, h, hl, hy, hole_left_eq, hj, this]
        omega
      · have : -1 - j < 0 := by omega
        simp [XTropicalPoint.next, ofCoord, h, hl, hy, hr, hj, this]
        omega
    · by_cases hj : j < 0 <;> simp [XTropicalPoint.next, ofCoord, h, hl, hy, hole_left_eq, hr, hj]
  · rintro ⟨d, j⟩
    by_cases h : Γ.hole d ∈ S <;> simp [XTropicalPoint.rev, ofCoord, h, hy, hm]
    omega
  · rintro ⟨d, j⟩
    by_cases h : Γ.hole d ∈ S <;> simp [XTropicalPoint.IsSwitch, ofCoord, h, hy]
    omega
  · rintro ⟨d, j⟩
    by_cases h : Γ.hole d ∈ S
    · by_cases hj : j < 0
      · have : ¬ (-1 - j < 0) := by omega
        simp [cornerTerm, h, hl, hj, this]
      · have : -1 - j < 0 := by omega
        simp [cornerTerm, h, hl, hj, this]
    · simp [cornerTerm, h, hl]

/-- The sums around the holes of the reversed components change their sign. -/
theorem holeSum_mirrorOn (x : E → ℤ) (d : E × Bool) :
    (ofCoord (mirrorCoord Γ S x) : XTropicalPoint (mirrorOn Γ hS)).holeSum
        ((mirrorOn Γ hS).hole d) =
      if Γ.hole d ∈ S then -(ofCoord x : XTropicalPoint Γ).holeSum (Γ.hole d)
      else (ofCoord x : XTropicalPoint Γ).holeSum (Γ.hole d) := by
  unfold XTropicalPoint.holeSum
  simp only [hole_mirrorOn_eq_iff Γ hS]
  split_ifs with h
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    split_ifs with h'
    · exact (mirrorCoord_fst Γ hS x d').trans (if_pos (h' ▸ h))
    · exact neg_zero.symm
  · refine Finset.sum_congr rfl fun d' _ => ?_
    split_ifs with h'
    · exact (mirrorCoord_fst Γ hS x d').trans (if_neg (h' ▸ h))
    · rfl

omit hS in
/-- **Turning the holes.**  Every integral `X`-lamination has the curves of one whose sums around
the holes are the absolute values of its sums, so that all holes have the orientation of the
surface.  The ribbon graph is the same up to mirror images of components with a single hole. -/
theorem exists_turned (l : XTropicalPoint Γ) :
    ∃ (S : Finset Γ.Hole) (hS : ∀ d, Γ.hole d ∈ S → Γ.hole (otherEnd d) = Γ.hole d)
      (l' : XTropicalPoint (mirrorOn Γ hS)),
      (∀ d, l'.holeSum ((mirrorOn Γ hS).hole d) = |l.holeSum (Γ.hole d)|) ∧
        l'.curveValue coord = l.curveValue coord := by
  let S : Finset Γ.Hole := Finset.univ.filter fun P =>
    l.holeSum P < 0 ∧ ∀ d, Γ.hole d = P → Γ.hole (otherEnd d) = P
  have hS : ∀ d, Γ.hole d ∈ S → Γ.hole (otherEnd d) = Γ.hole d := fun d hd =>
    (Finset.mem_filter.1 hd).2.2 d rfl
  have hsum := holeSum_mirrorOn Γ hS l.coord
  rw [IXFlip.ofCoord_coord] at hsum
  obtain ⟨R, hR⟩ := exists_equiv_natAbs (mirrorOn Γ hS)
    (ofCoord (mirrorCoord Γ S l.coord) : XTropicalPoint (mirrorOn Γ hS)).holeSum fun Q hQ => by
      obtain ⟨a, rfl⟩ := hole_surjective _ Q
      rw [hsum] at hQ
      have ha : Γ.hole a ∉ S := fun ha => by
        rw [if_pos ha] at hQ
        have := (Finset.mem_filter.1 ha).2.1
        omega
      rw [if_neg ha] at hQ
      by_contra hcon
      push Not at hcon
      simp only [hole_mirrorOn_eq_iff] at hcon
      exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ, hcon⟩)
  refine ⟨S, hS, ofCoord (R (mirrorCoord Γ S l.coord)), fun d => ?_, ?_⟩
  · refine (congrFun ((hR _).1.1 rfl) _).trans ((congrArg _ (hsum d)).trans ?_)
    split_ifs <;> simp
  · rw [(hR _).2, curveValue_mirrorOn Γ hS, IXFlip.ofCoord_coord]

end Published2.Links.CanonicalFunction
