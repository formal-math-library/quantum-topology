import Canon.Lemmas.Khovanov.LeeCubeSaddle
import Canon.Lemmas.Links3.Khovanov.SaddleChainMap

/-!
# The saddle map of Lee's theory

For two cubes of resolutions with the same states and the same points,
`KhovanovB.LeeCube.saddleMatrix` is the matrix of the edge maps from the first cube to the second,
with the structure constants of `ℚ[X]/(X² - 1)`.  A crossing `c` of a diagram gives two such cubes,
the two faces of the cube of the diagram in the direction of `c`, and the matrix is then the
official map `Published3.rankTwoSaddleMap` for `h = 0`, `t = 1`.

## Main results

* `Published3.Links.LeeSaddle.rankTwoSaddleMap_comp_stateEquiv`
-/

open Diagram KhovanovB

namespace Published3.Links.LeeSaddle

variable (D : PD) (c : D.Crossing)

/-- The state of `D` with the smoothing `e` at `c` and the smoothings `s` at the other crossings. -/
def faceState (e : Bool) (s : Fin (D.numCrossings - 1) → Bool) : D.State :=
  D.insertState c e s

/-- The enhanced states of the diagram smoothed at `c` are the labellings of the circles of `D` in
the states with this smoothing at `c`. -/
noncomputable def stateEquiv (e : Bool) :
    (Σ s : Fin (D.numCrossings - 1) → Bool, D.Circle (faceState D c e s) → Bool) ≃
      EnhancedState (D.resolve c e) :=
  .ofBijective (fun x => EnhancedState.restrict ⟨faceState D c e x.1, x.2⟩ c e) <| by
    have hr : ∀ x : Σ s : Fin (D.numCrossings - 1) → Bool, D.Circle (faceState D c e s) → Bool,
        IsResolveLift D c e _ ⟨faceState D c e x.1, x.2⟩ := fun x =>
      isResolveLift_restrict _ (D.insertState_self c e x.1)
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h1 := (hr x).unique_right ((congrArg (IsResolveLift D c e · _) h).mpr (hr y))
      obtain ⟨s, κ⟩ := x
      obtain ⟨s', κ'⟩ := y
      obtain rfl : s = s' := funext fun k => (D.insertState_skip c e s k).symm.trans
        ((congrFun (congrArg EnhancedState.state h1) _).trans (D.insertState_skip c e s' k))
      simpa using h1
    · obtain ⟨⟨s, κ⟩, hS⟩ := exists_isResolveLift y
      obtain rfl : s = faceState D c e y.state := hS.1
      exact ⟨⟨y.state, κ⟩, (hr _).unique_left hS⟩

private theorem leeMul_eq (a b d : Bool) :
    (LeeCube.leeMul a b d : ℚ) = rankTwoMulCoeff 0 1 a b d := by
  cases a <;> cases b <;> cases d <;> simp [LeeCube.leeMul, rankTwoMulCoeff]

private theorem leeComul_eq (a b d : Bool) :
    (LeeCube.leeComul a b d : ℚ) = rankTwoComulCoeff 0 1 a b d := by
  cases a <;> cases b <;> cases d <;> simp [LeeCube.leeComul, rankTwoComulCoeff]

/-- **The maps of a saddle agree**: on the two faces of the cube of a diagram in the direction of a
crossing, the saddle matrix is the map of the saddle between the two smoothings of the crossing. -/
theorem rankTwoSaddleMap_comp_stateEquiv (f : EnhancedState (D.resolve c false) → ℚ) :
    rankTwoSaddleMap 0 1 D c f ∘ stateEquiv D c true =
      Matrix.vecMul (f ∘ stateEquiv D c false) (LeeCube.saddleMatrix
        (fun s => D.circleOf (faceState D c false s))
        (fun s => D.circleOf (faceState D c true s)) (D.edgeOf (c, 0)) (D.edgeOf (c, 2))) := by
  have hl : ∀ e x, (stateEquiv D c e x).lift = ⟨faceState D c e x.1, x.2⟩ := fun e x =>
    EnhancedState.lift_restrict _ (D.insertState_self c e x.1)
  funext y
  refine (rankTwoSaddleMap_apply 0 1 f _).trans
    ((Fintype.sum_equiv (stateEquiv D c false) _ _ fun x => ?_).symm)
  refine congrArg (f _ * ·) ?_
  rw [hl, hl]
  obtain ⟨s, κ⟩ := x
  obtain ⟨s', κ'⟩ := y
  have hc := D.insertState_self c false s
  have hu : faceState D c true s = Function.update (faceState D c false s) c true :=
    D.insertState_of_skip c true _ (Function.update_self ..) s fun k =>
      (Function.update_of_ne (PD.skip_ne c k) _ _).trans (D.insertState_skip c false s k)
  have hms := isMergeSplit_of_isPlanar D.isPlanar (faceState D c false s) c hc
  rw [← hu] at hms
  change (if s' = s then ((if _ then _ else 0 : ℤ) : ℚ) else 0) = if _ then _ else 0
  by_cases hs : s' = s
  · subst hs
    rw [if_pos rfl, Int.cast_ite, Int.cast_zero]
    refine if_congr ((label_condition_iff c _ _ κ κ').symm.trans
      ⟨fun h => ⟨hc, hu, h⟩, fun h => h.2.2⟩) ?_ rfl
    rcases hms with ⟨k1, k2, -⟩ | ⟨k1, k2, -⟩
    · refine (congrArg Int.cast (if_neg k1)).trans (Eq.trans ?_ (if_pos ⟨k1, k2⟩).symm)
      exact leeMul_eq _ _ _
    · refine (congrArg Int.cast (if_pos k2)).trans (Eq.trans ?_
        ((if_neg fun h => h.1 k2).trans (if_pos ⟨k2, k1⟩)).symm)
      exact leeComul_eq _ _ _
  · rw [if_neg hs]
    refine (if_neg fun h => hs (funext fun k => ?_)).symm
    have h1 := congrFun (h.2.1.trans hu.symm) (PD.skip c k)
    exact (D.insertState_skip c true s' k).symm.trans (h1.trans (D.insertState_skip c true s k))

end Published3.Links.LeeSaddle
