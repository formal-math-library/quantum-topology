/-
Twists commute with twists at other marks.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistGlue

/-!
# Twists at disjoint pairs of marks

Twists at two disjoint pairs of marks commute.

## Main statements

* `LinkPoly.Mutation.MarkedCode.relabels_twist_comm`, `value_twist_comm`: twists at disjoint
  pairs of marks.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T : MarkedCode N} {p : ZMod N}

/-! ### Twists at disjoint pairs of marks -/

section Comm

variable {q : ZMod N} (ov ov' : Bool) (hp : T.CanTwist p) (hq : T.CanTwist q)

/-- Where the arcs end after two twists. -/
theorem twistDart_twistDart (z : T.code.Dart) :
    (T.twist p ov hp).twistDart q (T.twistDart p z) =
      if z = (T.mark p, 0) then liftDart (Fin.last _, 3)
      else if z = (T.mark (p + 1), 0) then liftDart (Fin.last _, 2)
      else if z = (T.mark q, 0) then (Fin.last _, 3)
      else if z = (T.mark (q + 1), 0) then (Fin.last _, 2)
      else liftDart (liftDart z) := by
  have hne : ∀ {a b : ZMod N}, a ≠ b → (T.mark a, (0 : ZMod 4)) ≠ (T.mark b, 0) := fun hab e =>
    hab (T.mark_injective (congrArg Prod.fst e))
  have hl : ∀ (i : ZMod 4) (a : ZMod N),
      ((Fin.last T.code.numCrossings, i) : Fin (T.code.numCrossings + 1) × ZMod 4) ≠
        liftDart (T.mark a, 0) := fun i a => last_ne_liftDart _ i
  have hm : ∀ a, ((T.twist p ov hp).mark a, (0 : ZMod 4)) = liftDart (T.mark a, 0) := fun _ => rfl
  unfold twistDart
  split_ifs <;> simp_all [liftDart_inj]

/-- An end of an arc is a twisted mark only at the other twist. -/
theorem twistDart_ne {w : T.code.Dart} {a : ZMod N} (hw : w ≠ (T.mark a, 0)) :
    T.twistDart p w ≠ liftDart (T.mark a, 0) := by
  unfold twistDart
  split_ifs
  · exact last_ne_liftDart _ _
  · exact last_ne_liftDart _ _
  · exact fun e => hw (liftDart_injective e)

/-- **Twists at disjoint pairs of marks commute.** -/
theorem relabels_twist_comm (h1 : q ≠ p) (h2 : q ≠ p + 1) (h3 : q + 1 ≠ p) :
    Relabels ((T.twist q ov' hq).twist p ov (CanTwist.twist ov' hq hp))
      ((T.twist p ov hp).twist q ov' (CanTwist.twist ov hp hq))
      (Equiv.swap (Fin.last (T.code.numCrossings + 1))
        (Fin.last T.code.numCrossings).castSucc) := by
  set e := Equiv.swap (Fin.last (T.code.numCrossings + 1))
    (Fin.last T.code.numCrossings).castSucc
  let A := T.twist p ov hp
  let B := T.twist q ov' hq
  have hqA : A.CanTwist q := CanTwist.twist ov hp hq
  have hpB : B.CanTwist p := CanTwist.twist ov' hq hp
  have ho : ∀ i : ZMod 4, Prod.map e id (Fin.last (T.code.numCrossings + 1), i) =
      liftDart (Fin.last T.code.numCrossings, i) := fun i =>
    Prod.ext (Equiv.swap_apply_left _ _) rfl
  have hi : ∀ i : ZMod 4, Prod.map e id (liftDart (Fin.last T.code.numCrossings, i)) =
      (Fin.last (T.code.numCrossings + 1), i) := fun i =>
    Prod.ext (Equiv.swap_apply_right _ _) rfl
  have hz : ∀ z : T.code.Dart,
      Prod.map e id (liftDart (liftDart z)) = liftDart (liftDart z) := fun z =>
    Prod.ext (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _)
      fun h => z.1.castSucc_ne_last (Fin.castSucc_injective _ h)) rfl
  have hne : ∀ {a b : ZMod N}, a ≠ b → (T.mark a, (0 : ZMod 4)) ≠ (T.mark b, 0) := fun hab h =>
    hab (T.mark_injective (congrArg Prod.fst h))
  have h4 : q + 1 ≠ p + 1 := fun h => h1 (add_right_cancel h)
  have hBm : ∀ a, ((B.mark a, 0) : B.code.Dart) = liftDart (T.mark a, 0) := fun _ => rfl
  have hAm : ∀ a, ((A.mark a, 0) : A.code.Dart) = liftDart (T.mark a, 0) := fun _ => rfl
  have key : ∀ w, Prod.map e id (B.twistDart p (T.twistDart q w)) =
      A.twistDart q (T.twistDart p w) := by
    intro w
    rw [twistDart_twistDart (q := q) ov hp w, twistDart_twistDart (q := p) ov' hq w]
    by_cases g1 : w = (T.mark p, 0)
    · subst g1
      simp [hne h1.symm, hne h3.symm, ho]
    by_cases g2 : w = (T.mark (p + 1), 0)
    · subst g2
      simp [hne h2.symm, hne h4.symm, hne hp.ne, ho]
    by_cases g3 : w = (T.mark q, 0)
    · subst g3
      simp [g1, g2, hi]
    by_cases g4 : w = (T.mark (q + 1), 0)
    · subst g4
      simp [g1, g2, hne hq.ne, hi]
    simp [g1, g2, g3, g4, hz]
  refine ⟨rfl, fun d => ?_, fun d => ?_, fun d => ?_, fun a => ?_, fun c => ?_⟩
  · show (A.twistCode q ov' hqA).edge (Prod.map e id d) =
      Prod.map e id ((B.twistCode p ov hpB).edge d)
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨z, rfl⟩ | ⟨i, rfl⟩
      · rw [hz]
        by_cases g1 : z = (T.mark p, 0)
        · subst g1
          refine Eq.trans ?_ ((congrArg _ (twistCode_edge_left ov hpB)).trans (ho 0)).symm
          refine (twistCode_edge_liftDart ov' hqA ?_ ?_).trans ?_
          · exact fun h => hne h1.symm (liftDart_injective h)
          · exact fun h => hne h3.symm (liftDart_injective h)
          show A.twistDart q ((T.twistCode p ov hp).edge (liftDart (T.mark p, 0))) = _
          rw [twistCode_edge_left]
          exact (if_neg (last_ne_liftDart (T.mark q, 0) 0)).trans
            (if_neg (last_ne_liftDart (T.mark (q + 1), 0) 0))
        by_cases g2 : z = (T.mark (p + 1), 0)
        · subst g2
          refine Eq.trans ?_ ((congrArg _ (twistCode_edge_right ov hpB)).trans (ho 1)).symm
          refine (twistCode_edge_liftDart ov' hqA ?_ ?_).trans ?_
          · exact fun h => hne h2.symm (liftDart_injective h)
          · exact fun h => hne h4.symm (liftDart_injective h)
          show A.twistDart q ((T.twistCode p ov hp).edge (liftDart (T.mark (p + 1), 0))) = _
          rw [twistCode_edge_right]
          exact (if_neg (last_ne_liftDart (T.mark q, 0) 1)).trans
            (if_neg (last_ne_liftDart (T.mark (q + 1), 0) 1))
        refine Eq.trans ?_ (congrArg _ (twistCode_edge_liftDart ov hpB
          (fun h => g1 (liftDart_injective h)) (fun h => g2 (liftDart_injective h)))).symm
        by_cases g3 : z = (T.mark q, 0)
        · subst g3
          refine (twistCode_edge_left ov' hqA).trans ?_
          show _ = Prod.map e id (B.twistDart p ((T.twistCode q ov' hq).edge _))
          rw [twistCode_edge_left, twistDart, hBm p, hBm (p + 1),
            if_neg (last_ne_liftDart (T.mark p, 0) 0),
            if_neg (last_ne_liftDart (T.mark (p + 1), 0) 0)]
          exact (hi 0).symm
        by_cases g4 : z = (T.mark (q + 1), 0)
        · subst g4
          refine (twistCode_edge_right ov' hqA).trans ?_
          show _ = Prod.map e id (B.twistDart p ((T.twistCode q ov' hq).edge _))
          rw [twistCode_edge_right, twistDart, hBm p, hBm (p + 1),
            if_neg (last_ne_liftDart (T.mark p, 0) 1),
            if_neg (last_ne_liftDart (T.mark (p + 1), 0) 1)]
          exact (hi 1).symm
        refine (twistCode_edge_liftDart ov' hqA (fun h => g3 (liftDart_injective h))
          (fun h => g4 (liftDart_injective h))).trans ?_
        show A.twistDart q ((T.twistCode p ov hp).edge _) =
          Prod.map e id (B.twistDart p ((T.twistCode q ov' hq).edge _))
        rw [twistCode_edge_liftDart ov hp g1 g2, twistCode_edge_liftDart ov' hq g3 g4, key]
      · rw [hi]
        refine Eq.trans ?_ (congrArg _ (twistCode_edge_liftDart ov hpB
          (last_ne_liftDart (T.mark p, 0) i) (last_ne_liftDart (T.mark (p + 1), 0) i))).symm
        have k : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
        show _ = Prod.map e id (B.twistDart p ((T.twistCode q ov' hq).edge _))
        rcases k i with rfl | rfl | rfl | rfl
        · rw [twistCode_edge_zero ov' hq]
          refine (twistCode_edge_zero ov' hqA).trans ?_
          rw [twistDart, hBm p, hBm (p + 1), if_neg (fun h => hne h1 (liftDart_injective h)),
            if_neg (fun h => hne h2 (liftDart_injective h))]
          exact (hz (T.mark q, 0)).symm
        · rw [twistCode_edge_one ov' hq]
          refine (twistCode_edge_one ov' hqA).trans ?_
          rw [twistDart, hBm p, hBm (p + 1), if_neg (fun h => hne h3 (liftDart_injective h)),
            if_neg (fun h => hne h4 (liftDart_injective h))]
          exact (hz (T.mark (q + 1), 0)).symm
        · rw [twistCode_edge_two ov' hq, ← hq.twistDart_edge.2, key]
          refine (twistCode_edge_two ov' hqA).trans ?_
          show liftDart ((T.twistCode p ov hp).edge (liftDart (T.mark (q + 1), 0))) = _
          rw [twistCode_edge_liftDart ov hp (hne h3) (hne h4)]
          exact ((if_neg (twistDart_ne hq.edge_ne.2)).trans
            (if_neg (twistDart_ne (T.code.edge_ne _)))).symm
        · rw [twistCode_edge_three ov' hq, ← hq.twistDart_edge.1, key]
          refine (twistCode_edge_three ov' hqA).trans ?_
          show liftDart ((T.twistCode p ov hp).edge (liftDart (T.mark q, 0))) = _
          rw [twistCode_edge_liftDart ov hp (hne h1) (hne h2)]
          exact ((if_neg (twistDart_ne (T.code.edge_ne _))).trans
            (if_neg (twistDart_ne hq.edge_ne.1))).symm
    · have k : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      refine (congrArg (A.twistCode q ov' hqA).edge (ho i)).trans ?_
      refine (twistCode_edge_liftDart ov' hqA
        (last_ne_liftDart (T.mark q, 0) i) (last_ne_liftDart (T.mark (q + 1), 0) i)).trans ?_
      show A.twistDart q ((T.twistCode p ov hp).edge _) = _
      rcases k i with rfl | rfl | rfl | rfl
      · rw [twistCode_edge_zero ov hp]
        refine Eq.trans ?_ ((congrArg _ (twistCode_edge_zero ov hpB)).trans
          (hz (T.mark p, 0))).symm
        exact (if_neg fun h => hne h1.symm (liftDart_injective h)).trans
          (if_neg fun h => hne h3.symm (liftDart_injective h))
      · rw [twistCode_edge_one ov hp]
        refine Eq.trans ?_ ((congrArg _ (twistCode_edge_one ov hpB)).trans
          (hz (T.mark (p + 1), 0))).symm
        exact (if_neg fun h => hne h2.symm (liftDart_injective h)).trans
          (if_neg fun h => hne h4.symm (liftDart_injective h))
      · rw [twistCode_edge_two ov hp, ← hp.twistDart_edge.2, ← key]
        refine congrArg _ (Eq.trans ?_ (twistCode_edge_two ov hpB).symm)
        show _ = liftDart ((T.twistCode q ov' hq).edge (liftDart (T.mark (p + 1), 0)))
        rw [twistCode_edge_liftDart ov' hq (hne h2.symm) (hne h4.symm)]
        exact (if_neg (twistDart_ne hp.edge_ne.2)).trans
          (if_neg (twistDart_ne (T.code.edge_ne _)))
      · rw [twistCode_edge_three ov hp, ← hp.twistDart_edge.1, ← key]
        refine congrArg _ (Eq.trans ?_ (twistCode_edge_three ov hpB).symm)
        show _ = liftDart ((T.twistCode q ov' hq).edge (liftDart (T.mark p, 0)))
        rw [twistCode_edge_liftDart ov' hq (hne h1.symm) (hne h3.symm)]
        exact (if_neg (twistDart_ne (T.code.edge_ne _))).trans
          (if_neg (twistDart_ne hp.edge_ne.1))
  · show (A.twistCode q ov' hqA).isOver _ = (B.twistCode p ov hpB).isOver d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨z, rfl⟩ | ⟨i, rfl⟩
      · rw [hz]
        exact ((twistCode_isOver_liftDart ov' hqA _).trans
          (twistCode_isOver_liftDart ov hp z)).trans
          ((twistCode_isOver_liftDart ov hpB _).trans (twistCode_isOver_liftDart ov' hq z)).symm
      · rw [hi]
        exact (twistCode_isOver_last ov' hqA i).trans
          ((twistCode_isOver_liftDart ov hpB _).trans (twistCode_isOver_last ov' hq i)).symm
    · refine (congrArg (A.twistCode q ov' hqA).isOver (ho i)).trans ?_
      exact ((twistCode_isOver_liftDart ov' hqA _).trans (twistCode_isOver_last ov hp i)).trans
        (twistCode_isOver_last ov hpB i).symm
  · show A.twistOut q _ = B.twistOut p d
    rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · rcases exists_liftDart_or_last d with ⟨z, rfl⟩ | ⟨i, rfl⟩
      · rw [hz]
        exact ((twistOut_liftDart _).trans (twistOut_liftDart z)).trans
          ((twistOut_liftDart _).trans (twistOut_liftDart z)).symm
      · rw [hi]
        refine (twistOut_last i).trans (Eq.trans ?_
          ((twistOut_liftDart _).trans (twistOut_last i)).symm)
        rw [dir_twist]
    · refine (congrArg (A.twistOut q) (ho i)).trans ?_
      refine ((twistOut_liftDart _).trans (twistOut_last i)).trans (Eq.trans ?_
        (twistOut_last i).symm)
      rw [dir_twist]
  · exact congrArg Prod.fst (hz (T.mark a, 0))
  · induction c using Fin.lastCases with
    | last =>
      show A.twistInner (e (Fin.last _)) = B.twistInner (Fin.last _)
      rw [show e (Fin.last (T.code.numCrossings + 1)) = (Fin.last T.code.numCrossings).castSucc from
        Equiv.swap_apply_left _ _]
      simp [twistInner, A]
    | cast c =>
      show A.twistInner (e c.castSucc) = B.twistInner c.castSucc
      induction c using Fin.lastCases with
      | last =>
        rw [show e (Fin.last T.code.numCrossings).castSucc = Fin.last (T.code.numCrossings + 1) from
          Equiv.swap_apply_right _ _]
        refine Eq.trans (Fin.lastCases_last (motive := fun _ => Bool)) ?_
        simp [twistInner, B]
      | cast c =>
        rw [show e c.castSucc.castSucc = c.castSucc.castSucc from congrArg Prod.fst (hz (c, 0))]
        simp [twistInner, A, B]

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **Twists at disjoint pairs of marks give one value in either order.** -/
theorem value_twist_comm (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (h1 : q ≠ p) (h2 : q ≠ p + 1)
    (h3 : q + 1 ≠ p) (U : MarkedCode N) :
    value a z δ ((T.twist p ov hp).twist q ov' (CanTwist.twist ov hp hq)) U =
      value a z δ ((T.twist q ov' hq).twist p ov (CanTwist.twist ov' hq hp)) U :=
  ((relabels_twist_comm ov ov' hp hq h1 h2 h3).value_eq hδ U).symm

end Comm

end MarkedCode

end Mutation

end LinkPoly
