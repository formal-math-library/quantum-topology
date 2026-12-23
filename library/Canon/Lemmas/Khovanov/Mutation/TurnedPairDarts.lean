/-
The darts of the two codes of a turned pair.
-/
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Khovanov.Mutation.TurnedPairDiagram

/-!
# Corresponding darts

In codes of the two projections of a turned pair, darts correspond: they sit at corresponding
points and leave in corresponding directions.  The cyclic orders, over and under and the signs
follow.

## Main definitions and results

* `Knot.TurnedPair.IsTransfer`: the correspondence of darts.
* `Knot.TurnedPair.exists_isTransfer`: it exists, as a pair of bijections.
* `Knot.TurnedPair.IsTransfer.map_rot`, `Knot.TurnedPair.IsTransfer.map_isOver`,
  `Knot.TurnedPair.IsTransfer.sign_eq`: its effect on a code.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L') {D : PlaneDiagram n} {D' : PlaneDiagram n'}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n'} {par' : P'.Dart → ℝ}

/-- Corresponding darts sit at corresponding points and leave in corresponding directions: the
same ones, or the opposite inside when the turn reverses the directions. -/
def IsTransfer (o : P.Orientation) (o' : P'.Orientation) (comp : P.Dart → Fin n)
    (par : P.Dart → ℝ) (comp' : P'.Dart → Fin n') (par' : P'.Dart → ℝ)
    (f : P.Dart → P'.Dart) : Prop :=
  ∀ d, L' (comp' (f d)) (par' (f d)) = hM.move (L (comp d) (par d)) ∧
    o'.out (f d) =
      (o.out d != (decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.insideReversed))

/-- All darts of a crossing lie on one side. -/
theorem norm_eq_of_fst_eq (hD : D.IsProjectionOf L) (h : P.IsMarking o D comp par) {d e : P.Dart}
    (he : d.1 = e.1) :
    ‖vertProj (L (comp d) (par d))‖ = ‖vertProj (L (comp e) (par e))‖ := by
  rw [← hD.1, ← hD.1, h.fst_eq_iff.1 he]

include hM in
/-- **The correspondence of darts and crossings.** -/
theorem exists_isTransfer (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L')
    (h : P.IsMarking o D comp par) (h' : P'.IsMarking o' D' comp' par') :
    ∃ (crossing : P.Crossing ≃ P'.Crossing) (dart : P.Dart ≃ P'.Dart),
      (∀ d, (dart d).1 = crossing d.1) ∧ hM.IsTransfer o o' comp par comp' par' dart := by
  have hex : ∀ d, ∃ e, L' (comp' e) (par' e) = hM.move (L (comp d) (par d)) ∧
      o'.out e =
        (o.out d != (decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.insideReversed)) := by
    intro d
    obtain ⟨i', s', hs'⟩ := hM.symm.exists_apply_eq (comp d) (par d)
    rw [symm_move] at hs'
    have hc : D' i' s' ∈ D'.crossings :=
      (hM.mem_crossings_iff hD hD' (by rw [hs', move_move])).2 (h.mem_crossings d)
    obtain ⟨e, ⟨he, ho⟩, -⟩ := h'.existsUnique_dart hc _
    exact ⟨e, (PlaneDiagram.link_apply_eq_of_sameParam L' he).trans hs', ho⟩
  choose f hf hfo using hex
  have hinj : Function.Injective f := by
    intro d e hde
    have h1 : L (comp d) (par d) = L (comp e) (par e) := by
      have := congrArg hM.move ((hf d).symm.trans (hde ▸ hf e))
      rwa [move_move, move_move] at this
    refine h.dart_ext (L.injective h1) ?_
    have h2 := hfo d
    rw [hde, hfo e, h1] at h2
    exact (Bool.bne_left_inj.1 h2).symm
  have hsurj : Function.Surjective f := by
    intro e
    obtain ⟨i, s, hs⟩ := hM.exists_apply_eq (comp' e) (par' e)
    have hc : D i s ∈ D.crossings :=
      (hM.mem_crossings_iff hD hD' hs).1 (h'.mem_crossings e)
    obtain ⟨d, ⟨hd, ho⟩, -⟩ := h.existsUnique_dart hc
      (o'.out e != (decide (‖vertProj (L i s)‖ < 1) && hM.insideReversed))
    have hd' : L (comp d) (par d) = L i s := PlaneDiagram.link_apply_eq_of_sameParam L hd
    refine ⟨d, h'.dart_ext (L'.injective ?_) ?_⟩
    · rw [hf d, hd', hs, move_move]
    · rw [hfo d, hd', ho]
      simp
  have hfst : ∀ d e, (f d).1 = (f e).1 ↔ d.1 = e.1 := by
    intro d e
    rw [h'.fst_eq_iff, h.fst_eq_iff, hD'.1, hD'.1, hD.1, hD.1, hf, hf]
    refine ⟨fun he => ?_, fun he => hM.vertProj_move_eq he⟩
    simpa using hM.vertProj_move_eq he
  refine ⟨Equiv.ofBijective (fun c => (f (c, 0)).1) ⟨fun c c' hc => (hfst _ _).1 hc, fun c' => ?_⟩,
    Equiv.ofBijective f ⟨hinj, hsurj⟩, fun d => (hfst _ _).2 rfl, fun d => ⟨hf d, hfo d⟩⟩
  obtain ⟨d, hd⟩ := hsurj (c', 0)
  exact ⟨d.1, ((hfst (d.1, 0) d).2 rfl).trans (congrArg Prod.fst hd)⟩

namespace IsTransfer

variable {hM} {f : P.Dart → P'.Dart}

/-- Corresponding darts leave in directions that correspond under the map of the side. -/
theorem exists_direction (hf : hM.IsTransfer o o' comp par comp' par' f)
    (hD : D.IsProjectionOf L) (hD' : D'.IsProjectionOf L') (h : P.IsMarking o D comp par)
    (d : P.Dart) :
    ∃ c : ℝ, 0 < c ∧ o'.sgn (f d) • deriv (D' (comp' (f d))) (par' (f d)) =
      c • vertProj (hM.sideTurn (decide (‖vertProj (L (comp d) (par d))‖ < 1))
        (o.sgn d • deriv (L (comp d)) (par d))) := by
  have hn : ‖vertProj (L (comp d) (par d))‖ ≠ 1 := by
    rw [← hD.1]
    exact hM.norm_ne_one_of_mem_crossings hD (h.mem_crossings d)
  obtain ⟨c, hc, hd⟩ := hM.exists_deriv_eq (i' := comp' (f d)) (s' := par' (f d))
    (by rw [(hf d).1, move_move]) hn rfl
  refine ⟨c, hc, ?_⟩
  have ho := (hf d).2
  generalize decide (‖vertProj (L (comp d) (par d))‖ < 1) = b at ho hd ⊢
  rw [← hD'.vertProj_deriv, hd]
  simp only [← vertProjL_apply, map_smul, smul_smul]
  congr 1
  unfold PD.Orientation.sgn
  rw [ho]
  cases o.out d <;> cases b <;> cases hM.insideReversed <;> simp

/-- The cyclic order is kept, and reversed inside by a turn that reverses the plane. -/
theorem map_rot (hf : hM.IsTransfer o o' comp par comp' par' f)
    (hfst : ∀ d e, d.1 = e.1 → (f d).1 = (f e).1) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') (d : P.Dart) :
    f (P.rot d) = if decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses
      then ((f d).1, (f d).2 - 1) else P'.rot (f d) := by
  obtain ⟨c, hc, hd⟩ := hf.exists_direction hD hD' h d
  obtain ⟨c', hc', hd'⟩ := hf.exists_direction hD hD' h (P.rot d)
  have hpos : 0 < planeDet (vertProj (o.sgn d • deriv (L (comp d)) (par d)))
      (vertProj (o.sgn (P.rot d) • deriv (L (comp (P.rot d))) (par (P.rot d)))) := by
    have := h.planeDet_rot_pos d
    rw [← hD.vertProj_deriv, ← hD.vertProj_deriv, ← vertProjL_apply, ← vertProjL_apply,
      ← map_smul, ← map_smul] at this
    exact this
  have hside : decide (‖vertProj (L (comp (P.rot d)) (par (P.rot d)))‖ < 1) =
      decide (‖vertProj (L (comp d) (par d))‖ < 1) := by
    rw [norm_eq_of_fst_eq hD h (d := P.rot d) (e := d) rfl]
  rw [hside] at hd'
  have hdet : planeDet (o'.sgn (f d) • deriv (D' (comp' (f d))) (par' (f d)))
      (o'.sgn (f (P.rot d)) • deriv (D' (comp' (f (P.rot d)))) (par' (f (P.rot d)))) =
        c * c' * ((if decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses
          then -1 else 1) * planeDet (vertProj (o.sgn d • deriv (L (comp d)) (par d)))
            (vertProj (o.sgn (P.rot d) • deriv (L (comp (P.rot d))) (par (P.rot d))))) := by
    rw [hd, hd', ← hM.planeDet_sideTurn]
    simp [planeDet]
    ring
  cases hb : decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses <;>
    simp only [hb, Bool.false_eq_true, if_false, if_true] at hdet ⊢
  · refine h'.eq_rot_of_planeDet_pos (hfst _ _ rfl) ?_
    rw [hdet]
    positivity
  · have h1 : f d = P'.rot (f (P.rot d)) := by
      refine h'.eq_rot_of_planeDet_pos (hfst _ _ rfl) ?_
      rw [planeDet_swap, hdet, neg_pos]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    rw [h1]
    simp [PD.rot]

/-- Over and under are kept, and exchanged inside by a turn that reverses the plane. -/
theorem map_isOver (hf : hM.IsTransfer o o' comp par comp' par' f) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') (d : P.Dart) :
    P'.isOver (f d) =
      (P.isOver d != (decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses)) := by
  have hiff := hM.isOver_iff hD hD' (i' := comp' (f d)) (s' := par' (f d))
    (by rw [(hf d).1, move_move]) (h'.mem_crossings _)
  rw [← h'.isOver_iff, ← h.isOver_iff] at hiff
  cases hb : decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses <;>
    simp only [hb, Bool.false_eq_true, if_false, if_true] at hiff <;>
    revert hiff <;> cases P'.isOver (f d) <;> cases P.isOver d <;> simp

/-- **Corresponding crossings have the same sign.** -/
theorem sign_eq (hf : hM.IsTransfer o o' comp par comp' par' f)
    (hfst : ∀ d e, d.1 = e.1 → (f d).1 = (f e).1) (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (h : P.IsMarking o D comp par)
    (h' : P'.IsMarking o' D' comp' par') (d : P.Dart) :
    P'.sign o' (f d).1 = P.sign o d.1 := by
  have key : ∀ (Q : PD) (q : Q.Orientation) (e : Q.Dart),
      Q.sign q e.1 = if (q.out e == q.out (Q.rot e)) != Q.isOver (Q.rot e) then 1 else -1 := by
    intro Q q ⟨c, j⟩
    have h2 : ∀ i, q.out (c, i + 2) = !q.out (c, i) := fun i => q.out_opp (c, i)
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
      (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) j
    have o2 : q.out (c, 2) = !q.out (c, 0) := by simpa using h2 0
    have o3 : q.out (c, 3) = !q.out (c, 1) := h2 1
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp +decide [PD.sign, PD.rot, PD.isOver_eq, o2, o3, (by decide : (1 : ZMod 4) + 1 = 2),
        (by decide : (2 : ZMod 4) + 1 = 3), (by decide : (3 : ZMod 4) + 1 = 0)] <;>
      cases q.out (c, 0) <;> cases q.out (c, 1) <;> cases Q.oddOver c <;> rfl
  have hside : decide (‖vertProj (L (comp (P.rot d)) (par (P.rot d)))‖ < 1) =
      decide (‖vertProj (L (comp d) (par d))‖ < 1) := by
    rw [norm_eq_of_fst_eq hD h (d := P.rot d) (e := d) rfl]
  have ho : P.isOver (P.rot d) = !P.isOver d := P.isOver_rot d.1 d.2
  have hr := hf.map_rot hfst hD hD' h h' d
  rw [key P o d]
  cases hb : decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.reverses <;>
    simp only [hb, Bool.false_eq_true, if_false, if_true] at hr
  · rw [key P' o' (f d), ← hr, (hf d).2, (hf (P.rot d)).2, hf.map_isOver hD hD' h h', hside, hb]
    cases o.out d <;> cases o.out (P.rot d) <;> cases P.isOver (P.rot d) <;>
      cases decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.insideReversed <;> rfl
  · have e1 : P'.rot (f (P.rot d)) = f d := by rw [hr]; simp [PD.rot]
    rw [← hfst (P.rot d) d rfl, key P' o' (f (P.rot d)), e1, (hf d).2, (hf (P.rot d)).2,
      hf.map_isOver hD hD' h h', hside, hb, ho]
    cases o.out d <;> cases o.out (P.rot d) <;> cases P.isOver d <;>
      cases decide (‖vertProj (L (comp d) (par d))‖ < 1) && hM.insideReversed <;> rfl

end IsTransfer

end TurnedPair

end Knot
