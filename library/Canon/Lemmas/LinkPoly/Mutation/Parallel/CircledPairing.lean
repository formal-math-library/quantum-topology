/-
The two pairings of the marks of a knot code with a circle.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.DoubleErase
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Stacking

/-!
# The pairings of a knot code with the circle of a disc

If all strands through a circle form one component and two of them enter, then the arc inside
from an entry and the strand outside do not close up: the exit inside and the exit of the
reflected code differ at every entry.

## Main statements

* `LinkPoly.Mutation.MarkedCode.exitPoint_ne_flip`: the two exits at an entry differ.
* `Diagram.PD.DiscMutation.exitPoint_ne_flip_circled`: so they do for a knot code with a circle.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T : MarkedCode N}

/-- The exit of the reflected code at a leaving mark. -/
theorem flip_exitPoint_mark {q : ZMod N} (hq : T.dir q = false) :
    T.flip.exitPoint (T.mark q, 0) = q :=
  (toExit_mark (T := T.flip) ((T.dir_flip q).trans hq)).2

/-- **The two exits at an entry differ**, if the marks lie on one component and another strand
enters. -/
theorem exitPoint_ne_flip
    (hone : ∀ k l, T.code.componentOf (T.mark k, 0) = T.code.componentOf (T.mark l, 0))
    {e e' : ZMod N} (he : T.dir e = true) (he' : T.dir e' = true) (hne : e' ≠ e) :
    T.exitPoint (T.mark e, 0) ≠ T.flip.exitPoint (T.mark e, 0) := by
  classical
  intro heq
  set q := T.exitPoint (T.mark e, 0) with hqdef
  have hq : T.dir q = false := (exitPoint_spec (region_mark_zero e) (onArc_mark e)).1
  let F : T.code.Dart → Bool := fun d =>
    if T.region d = some true then decide (T.OnArc d ∧ T.exitPoint d = q)
    else if T.region d = some false then
      decide (T.flip.OnArc (T.reflectDart d) ∧ T.flip.exitPoint (T.reflectDart d) = q)
    else false
  have hF : ∀ k, F (T.mark k, 0) = decide (T.exitPoint (T.mark k, 0) = q) := fun k => by
    simp only [F, if_pos (region_mark_zero k), onArc_mark, true_and]
  have hF2 : ∀ k, F (T.mark k, 2) = decide (T.flip.exitPoint (T.mark k, 0) = q) := fun k => by
    have h2 : T.region (T.mark k, 2) = some false := region_mark_two k
    simp only [F, h2, Option.some.injEq, Bool.false_eq_true, if_false, if_true]
    have : T.flip.OnArc (T.mark k, 0) := onArc_mark (T := T.flip) k
    exact decide_eq_decide.2 ⟨fun h => (congrArg T.flip.exitPoint (reflectDart_mark_two k)).symm.trans
      h.2, fun h => ⟨(reflectDart_mark_two (U := T) k).symm ▸ this,
        (congrArg T.flip.exitPoint (reflectDart_mark_two k)).trans h⟩⟩
  have hmark : ∀ k, F (T.mark k, 2) = F (T.mark k, 0) := fun k => by
    rw [hF, hF2, decide_eq_decide]
    cases hk : T.dir k
    · rw [(toExit_mark hk).2, flip_exitPoint_mark hk]
    · have hk' : T.flip.dir k = true := (T.dir_flip k).trans hk
      have he2 : T.flip.dir e = true := (T.dir_flip e).trans he
      constructor
      · intro h
        rw [exitPoint_injOn (T := T.flip) hk' he2 (h.trans heq)]
      · intro h
        rw [exitPoint_injOn hk he h]
        exact heq.symm
  have hedge : ∀ d, F (T.code.edge d) = F d := fun d => by
    simp only [F, T.region_edge]
    by_cases h1 : T.region d = some true
    · simp only [h1, if_true]
      exact decide_eq_decide.2 ⟨fun h => ⟨(onArc_edge d).1 h.1,
        (exitPoint_edge h1 ((onArc_edge d).1 h.1)).symm.trans h.2⟩,
        fun h => ⟨(onArc_edge d).2 h.1, (exitPoint_edge h1 h.1).trans h.2⟩⟩
    by_cases h2 : T.region d = some false
    · simp only [h2, Option.some.injEq, Bool.false_eq_true, if_false, if_true]
      obtain ⟨hr, -, hx⟩ := flip_of_region_false h2
      have hA : T.flip.OnArc (T.reflectDart (T.code.edge d)) ↔ T.flip.OnArc (T.reflectDart d) :=
        hx ▸ onArc_edge (T := T.flip) _
      refine decide_eq_decide.2 ⟨fun h => ⟨hA.1 h.1, ?_⟩, fun h => ⟨hA.2 h.1, ?_⟩⟩
      · exact ((exitPoint_edge (T := T.flip) hr (hA.1 h.1)).symm.trans
          (congrArg T.flip.exitPoint hx)).trans h.2
      · exact ((congrArg T.flip.exitPoint hx).symm.trans
          (exitPoint_edge (T := T.flip) hr h.1)).trans h.2
    simp only [h1, h2, if_false]
  have hopp : ∀ d, F (T.code.opp d) = F d := by
    rintro ⟨c, i⟩
    by_cases hm : T.IsMarked c
    · obtain ⟨k, rfl⟩ := hm
      show F (T.mark k, i + 2) = F (T.mark k, i)
      have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · exact hmark k
      · simp +decide [F, T.region_mark]
      · exact (hmark k).symm
      · simp +decide [F, T.region_mark]
    · simp only [F, T.region_of_not_isMarked (d := T.code.opp (c, i)) hm,
        T.region_of_not_isMarked (d := (c, i)) hm]
      have h1 : (T.OnArc (T.code.opp (c, i)) ∧ T.exitPoint (T.code.opp (c, i)) = q) ↔
          (T.OnArc (c, i) ∧ T.exitPoint (c, i) = q) :=
        and_congr (onArc_opp (c, i)) (Eq.congr_left (toExit_opp (c, i)).2)
      have e : T.reflectDart (T.code.opp (c, i)) = T.flip.code.opp (T.reflectDart (c, i)) :=
        reflectDart_opp (T := T) (c, i)
      have h2 : (T.flip.OnArc (T.reflectDart (T.code.opp (c, i))) ∧
            T.flip.exitPoint (T.reflectDart (T.code.opp (c, i))) = q) ↔
          (T.flip.OnArc (T.reflectDart (c, i)) ∧ T.flip.exitPoint (T.reflectDart (c, i)) = q) :=
        and_congr (e ▸ onArc_opp (T := T.flip) _)
          (Eq.congr_left ((congrArg T.flip.exitPoint e).trans (toExit_opp (T := T.flip) _).2))
      simp only [decide_eq_decide.2 h1, decide_eq_decide.2 h2]
      rfl
  have h := T.code.eq_of_componentOf_eq F hedge hopp (hone e' e)
  rw [hF, hF] at h
  exact hne (exitPoint_injOn he' he ((decide_eq_decide.1 h).2 rfl))

end MarkedCode

end Mutation

end LinkPoly

namespace Diagram

namespace PD

namespace DiscMutation

open LinkPoly.Mutation

variable {D D' : PD} (M : DiscMutation D D') (h1 : D.numComponentsB = 1) (o : D.Orientation)

/-- The strands through the circle of a knot code form one component. -/
theorem componentOf_mark_circled (k l : ZMod 4) :
    (M.circled h1 o).code.componentOf ((M.circled h1 o).mark k, 0) =
      (M.circled h1 o).code.componentOf ((M.circled h1 o).mark l, 0) := by
  let K := M.circled h1 o
  let g : D.Dart → K.code.Component := fun d => K.code.componentOf (M.numberDart h1 o d)
  have hmark : ∀ k, g (M.innerEnd k) = K.code.componentOf (K.mark k, 0) := fun k => by
    refine (K.code.componentOf_edge _).symm.trans (congrArg _ ?_)
    exact (M.edge_circled h1 o (liftDart (M.innerEnd k))).trans
      (by rw [M.circleArc_innerEnd])
  have hmark' : ∀ k, g (M.outerEnd k) = K.code.componentOf (K.mark k, 0) := fun k => by
    refine ((K.code.componentOf_edge _).symm.trans (congrArg _ ?_)).trans
      (K.code.componentOf_opp (K.mark k, 0))
    exact (M.edge_circled h1 o (liftDart (M.outerEnd k))).trans
      (by rw [M.circleArc_outerEnd]; rfl)
  have hedge : ∀ d, g (D.edge d) = g d := fun d => by
    by_cases hi : ∃ k, d = M.innerEnd k
    · obtain ⟨k, rfl⟩ := hi
      rw [M.edge_innerEnd, hmark', hmark]
    by_cases ho : ∃ k, d = M.outerEnd k
    · obtain ⟨k, rfl⟩ := ho
      rw [show D.edge (M.outerEnd k) = M.innerEnd k from M.cutDisc.edge_outerEnd k, hmark', hmark]
    refine (congrArg K.code.componentOf ?_).trans (K.code.componentOf_edge _)
    refine ((M.edge_circled h1 o (liftDart d)).trans ?_).symm
    rw [M.circleArc_of_ne fun k => ⟨fun e => hi ⟨k, e⟩, fun e => ho ⟨k, e⟩⟩]
    rfl
  have hopp : ∀ d, g (D.opp d) = g d := fun d => K.code.componentOf_opp (M.numberDart h1 o d)
  rw [← hmark, ← hmark]
  exact D.eq_of_componentOf_eq g hedge hopp
    ((Fintype.card_le_one_iff.1 (D.card_component.trans h1).le) _ _)

/-- **The exits inside and outside at an entry differ** for a knot code with a circle. -/
theorem exitPoint_ne_flip_circled {e : ZMod 4} (he : (M.circled h1 o).dir e = true) :
    (M.circled h1 o).exitPoint ((M.circled h1 o).mark e, 0) ≠
      (M.circled h1 o).flip.exitPoint ((M.circled h1 o).mark e, 0) := by
  let K := M.circled h1 o
  have hcard := MarkedCode.card_entering_eq_card_leaving (T := K)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 4)))
    (fun p => K.dir p = true)
  simp only [Bool.not_eq_true, Finset.card_univ, ZMod.card] at hsum
  obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne
    (show 1 < (Finset.univ.filter fun p => K.dir p = true).card by omega) e
  exact MarkedCode.exitPoint_ne_flip (M.componentOf_mark_circled h1 o) he
    (Finset.mem_filter.1 he').2 hne

end DiscMutation

end PD

end Diagram
