/-
Crossings of a link and the local writhe of its plane diagram.
-/
import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedBraid

/-!
# Crossings and the local writhe

`Canon.Link.Crosses` says of two points of a link that one lies over the other and that the
branches through them, each taken in one of its two directions, turn left.  For the plane diagram of
the link this means that the points lie over a crossing, and that its local writhe is `1` or `-1`
according to the directions and to the point that lies above.

## Main results

* `Published3.Links.LocalWrithe.crosses_iff`
-/

noncomputable section

open Real Diagram

namespace Published3.Links.LocalWrithe

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n}

/-- The turn of two branches of a link, read off the velocities of its plane diagram. -/
theorem turnsLeft_iff (hD : D.IsProjectionOf L) (d e : Bool) (i j : Fin n) (s t : ℝ) :
    L.toPeriodOne.TurnsLeft d e (L i s) (L j t) ↔
      if d = e then 0 < planeDet (deriv (D i) s) (deriv (D j) t)
      else planeDet (deriv (D i) s) (deriv (D j) t) < 0 := by
  have hπ : 0 < 2 * π * (2 * π) := by positivity
  have key : ∀ (i' : Fin n) u (j' : Fin n) w, L i' (2 * π * u) = L i s → L j' (2 * π * w) = L j t →
      Canon.Link.planeCross (deriv (L.toPeriodOne.shadow i') u)
        (deriv (L.toPeriodOne.shadow j') w) =
        2 * π * (2 * π) * planeDet (deriv (D i) s) (deriv (D j) t) := fun i' u j' w hu hw => by
    rw [planeCross_deriv_shadow hD, D.deriv_eq_of_sameParam (L.injective hu),
      D.deriv_eq_of_sameParam (L.injective hw)]
  have hs : ∀ x : ℝ, 2 * π * (x / (2 * π)) = x := fun x => mul_div_cancel₀ x (by positivity)
  refine ⟨fun h => ?_, fun h i' u j' w hu hw => ?_⟩
  · have h' := h i (s / (2 * π)) j (t / (2 * π)) (by simp [hs]) (by simp [hs])
    rw [key i _ j _ (by rw [hs]) (by rw [hs])] at h'
    split_ifs at h' ⊢
    · exact pos_of_mul_pos_right h' hπ.le
    · exact neg_of_mul_neg_right h' hπ.le
  · rw [key i' u j' w hu hw]
    split_ifs at h ⊢
    · exact mul_pos hπ h
    · exact mul_neg_of_pos_of_neg hπ h

/-- **Crossings and the local writhe.**  Two points of a link cross, the first above for `o` true
and below otherwise, with branches that turn left when `d` and `e` say whether each is taken in its
direction or against it, exactly when they lie over a crossing of the plane diagram, the first on
the upper branch for `o` true and on the lower otherwise, and the local writhe of this crossing is
`1` if `o` says whether `d` and `e` agree, and `-1` if not. -/
theorem crosses_iff (hD : D.IsProjectionOf L) (o d e : Bool) (i j : Fin n) (s t : ℝ) :
    L.toPeriodOne.Crosses o d e (L i s) (L j t) ↔
      D i s = D j t ∧ ¬ SameParam i j s t ∧ (D.IsOver i s ↔ o = true) ∧
        D.localWrithe (D i s) = if o = decide (d = e) then 1 else -1 := by
  have hg : Canon.groundPoint (L i s) = Canon.groundPoint (L j t) ↔ D i s = D j t := by
    rw [← coordPairL_injective.eq_iff, hD.1, hD.1]
    rfl
  rw [Canon.Link.Crosses, hg, turnsLeft_iff hD]
  refine and_congr_right fun h => ?_
  by_cases hne : SameParam i j s t
  · obtain ⟨rfl, k, hk⟩ := id hne
    have hL : L i s = L i t := by
      rw [show s = t + k * (2 * π) by linarith]
      exact (L.periodic i).int_mul k t
    simp [hL, hne]
  have hd := D.planeDet_deriv_ne_zero h hne
  have hxor := D.isOver_xor h hne
  cases o
  · rw [if_neg Bool.false_ne_true, ← hD.2 j i t s h.symm (mt SameParam.symm hne)]
    by_cases ho : D.IsOver j t
    · rw [h, D.localWrithe_of_over h.symm (mt SameParam.symm hne) ho,
        planeDet_swap (deriv (D i) s) (deriv (D j) t)]
      by_cases hde : d = e <;> rcases hd.lt_or_gt with hδ | hδ <;>
        simp [hde, hδ, hδ.not_gt, ho, hne, hxor]
    · simp [ho, hxor]
  · rw [if_pos rfl, ← hD.2 i j s t h hne]
    by_cases ho : D.IsOver i s
    · rw [D.localWrithe_of_over h hne ho]
      by_cases hde : d = e <;> rcases hd.lt_or_gt with hδ | hδ <;>
        simp [hde, hδ, hδ.not_gt, ho, hne]
    · simp [ho]

end Published3.Links.LocalWrithe
