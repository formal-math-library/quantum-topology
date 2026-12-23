import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.Vogel.PushedCode
import Canon.Published2.BigonMove

/-!
# Pushing a strand across another one

The proofs have their own code `Diagram.PD.insertBigon D x y ov` for a diagram after a second
Reidemeister move at two given arcs.  It names the second arc by its end `y` and the official code
`Published2.BigonMove.push D a b ov` by the other end `b`.  The two codes agree, also with their
directions.  The codes in the proof of Vogel's theorem are the case of a defect.

## Main results

* `Published2.Links.BigonMove.isoCarrying_insertBigon`: the codes and their directions.
* `Published2.Links.BigonMove.insertBigon_iso_push`: the codes.
* `Published2.Links.BigonMove.isoCarrying_vogelPush`: the codes of Vogel's move.
-/

namespace Published2.Links.BigonMove

open _root_.Diagram PD Published2.BigonMove

variable {D : PD} {a b : D.Dart}

/-- The two forms of the condition that the arcs of `a` and `b` run along one region: the darts lie
on one walk around a region, and every function that is constant along these walks has one value at
both. -/
theorem sameCycle_nextCorner_iff : D.nextCorner.SameCycle a b ↔
    ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) → g a = g (D.edge (D.edge b)) := by
  classical
  rw [D.edge_edge]
  refine ⟨fun h g hg => CombinatorialMapB.eq_of_sameCycle (θ := D.nextCorner) hg h, fun h => ?_⟩
  have h := h (fun d => if D.nextCorner.SameCycle a d then 1 else 0) fun d =>
    if_congr (Equiv.Perm.sameCycle_apply_right (f := D.nextCorner)) rfl rfl
  by_contra hb
  exact one_ne_zero (((if_pos (.refl _ _)).symm.trans h).trans (if_neg hb))

/-- **A second Reidemeister move at two given arcs.**  If the arcs of `a` and `b` run along one
region, the code `Diagram.PD.insertBigon` for the strand of `a` pushed across that of `b` is the
official one up to the names of crossings and darts, and so are its directions. -/
theorem isoCarrying_insertBigon (above : Bool) (hab : a ≠ b) (hs : D.nextCorner.SameCycle a b)
    (hxy : a ≠ D.edge b) (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) →
      g a = g (D.edge (D.edge b))) (o : D.Orientation) :
    IsoCarrying (D.insertBigon a (D.edge b) above hxy hface) (push D a b above hab hs)
      (D.insertBigonOrientation a (D.edge b) above hxy hface o).out
      (pushOrientation D o a b above hab hs).out := by
  have h4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hea : D.edge a ≠ D.edge b := fun h => hab (by rw [← D.edge_edge a, h, D.edge_edge])
  let m : Fin (D.numCrossings + 1 + 1) := (Fin.last D.numCrossings).castSucc
  let e : Equiv.Perm (Fin (D.numCrossings + 1 + 1)) := Equiv.swap (Fin.last _) m
  let r : Fin (D.numCrossings + 1 + 1) → ZMod 4 := fun c => if c = m then 2 else 0
  let σ : Fin (D.numCrossings + 1 + 1) × ZMod 4 → Fin (D.numCrossings + 2) × ZMod 4 :=
    fun d => (e d.1, d.2 + r d.1)
  have hm : Fin.last (D.numCrossings + 1) ≠ m := (Fin.castSucc_ne_last _).symm
  have σ0 : ∀ d : D.Dart, σ (liftDart (liftDart d)) = old d := fun d => by
    have h1 : (d.1.castSucc.castSucc : Fin (D.numCrossings + 1 + 1)) ≠ m := fun h =>
      Fin.castSucc_ne_last _ (Fin.castSucc_injective _ h)
    exact Prod.ext (Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _) h1)
      ((congrArg (d.2 + ·) (if_neg h1)).trans (add_zero _))
  have σ1 : ∀ i, σ (Fin.last (D.numCrossings + 1), i) = first _ i := fun i =>
    Prod.ext (Equiv.swap_apply_left _ _) ((congrArg (i + ·) (if_neg hm)).trans (add_zero _))
  have σ2 : ∀ i, σ (liftDart (Fin.last D.numCrossings, i)) = second _ (i + 2) := fun i =>
    Prod.ext (Equiv.swap_apply_right _ _) (congrArg (i + ·) (if_pos rfl))
  refine ⟨rfl, e, r, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · show arcs D.edge a b (σ (c, i)) = σ ((D.insertBigon a (D.edge b) above hxy hface).edge (c, i))
    rcases exists_liftDart_or_last (c, i) with ⟨d, h⟩ | ⟨i, h⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · rw [h, σ0, arcs_old]
        by_cases h1 : d = a
        · rw [if_pos h1, h1, insertBigon_edge_left, σ1]
        by_cases h2 : d = D.edge b
        · rw [if_neg h1, if_pos h2, h2, insertBigon_edge_right, σ1]
        rw [if_neg h1, if_neg h2, insertBigon_edge_liftDart _ _ _ _ _ _ h1 h2]
        by_cases h3 : d = b
        · rw [if_pos h3, h3, if_neg hxy.symm, if_pos rfl, σ2]
          rfl
        by_cases h5 : d = D.edge a
        · rw [if_neg h3, if_pos h5, h5, D.edge_edge, if_pos rfl, σ2]
          rfl
        rw [if_neg h3, if_neg h5, if_neg fun h => h5 (by rw [← h, D.edge_edge]),
          if_neg fun h => h3 (by rw [← D.edge_edge d, h, D.edge_edge]), σ0]
      · rw [h, σ2, arcs_second]
        rcases h4 i with rfl | rfl | rfl | rfl
        · rw [insertBigon_edge_inner_zero, σ1]
          rfl
        · rw [insertBigon_edge_inner_one, σ1]
          rfl
        · rw [insertBigon_edge_inner_two, D.edge_edge, if_neg hab.symm, σ0]
          rfl
        · rw [insertBigon_edge_inner_three, if_neg hea, σ0]
          rfl
    · rw [h, σ1, arcs_first]
      rcases h4 i with rfl | rfl | rfl | rfl
      · rw [insertBigon_edge_last_zero, σ0]
        rfl
      · rw [insertBigon_edge_last_one, σ0]
        rfl
      · rw [insertBigon_edge_last_two, σ2]
        rfl
      · rw [insertBigon_edge_last_three, σ2]
        rfl
  · show (push D a b above hab hs).isOver (σ (c, i)) =
      (D.insertBigon a (D.edge b) above hxy hface).isOver (c, i)
    rcases exists_liftDart_or_last (c, i) with ⟨d, h⟩ | ⟨i, h⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · rw [h, σ0, insertBigon_isOver_liftDart]
        unfold push old
        simp only [Fin.addCases_left]
      · rw [h, σ2, insertBigon_isOver_inner]
        unfold push second
        simp only [Fin.addCases_right]
        clear h
        cases above <;> revert i <;> decide
    · rw [h, σ1, insertBigon_isOver_last]
      unfold push first
      simp only [Fin.addCases_right]
      clear h
      cases above <;> revert i <;> decide
  · show directions o.out a b (σ (c, i)) = insertBigonOut D a (D.edge b) o.out (c, i)
    rcases exists_liftDart_or_last (c, i) with ⟨d, h⟩ | ⟨i, h⟩
    · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
      · rw [h, σ0, directions_old, insertBigonOut_liftDart]
      · rw [h, σ2, directions_second, insertBigonOut_inner, o.out_edge]
        clear h
        generalize o.out a = s
        generalize o.out b = t
        revert s t i
        decide
    · rw [h, σ1, directions_first, insertBigonOut_last, o.out_edge]
      clear h
      generalize o.out a = s
      generalize o.out b = t
      revert s t i
      decide

/-- The code `Diagram.PD.insertBigon` is the official one up to the names of crossings and darts. -/
theorem insertBigon_iso_push (above : Bool) (hab : a ≠ b) (hs : D.nextCorner.SameCycle a b)
    (hxy : a ≠ D.edge b) (hface : ∀ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) →
      g a = g (D.edge (D.edge b))) :
    (D.insertBigon a (D.edge b) above hxy hface).Iso (push D a b above hab hs) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨h, e, r, h1, h2, -⟩ := isoCarrying_insertBigon above hab hs hxy hface o
  exact ⟨h, e, r, h1, h2⟩

/-- **Vogel's move.**  At a defect the codes in the proof of Vogel's theorem and their directions
are those of the official move, in which the first arc is pushed across the second. -/
theorem isoCarrying_vogelPush {o : D.Orientation} (h : D.IsDefectPair o a b) (above : Bool) :
    IsoCarrying (h.push above) (push D a b above h.left_ne_right h.1) (h.pushOrientation above).out
      (pushOrientation D o a b above h.left_ne_right h.1).out :=
  isoCarrying_insertBigon above h.left_ne_right h.1 h.ne_edge h.face_eq o

end Published2.Links.BigonMove
