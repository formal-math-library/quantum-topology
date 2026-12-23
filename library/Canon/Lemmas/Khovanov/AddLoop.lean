/-
Enhanced states and the Khovanov differential of a diagram with a disjoint circle added.
-/
import Canon.Khovanov.CircleTensor
import Canon.Lemmas.Khovanov.Incidence

/-!
# The Khovanov complex of a diagram with a disjoint circle added

The enhanced states of `D.addLoop` are the enhanced states of `D` together with a label of the
added circle, and the matrix of the Khovanov differential of `D.addLoop` is the matrix of `D` on
the enhanced states with the same label of the added circle.

## Main definitions and results

* `KhovanovB.EnhancedState.removeLoop` (defined in `Canon.Khovanov.CircleTensor`): the enhanced
  state of `D` given by an enhanced state of `D.addLoop`; its properties are proved here.
* `KhovanovB.EnhancedState.addLoop`, `KhovanovB.EnhancedState.loopLabel`: the enhanced state of
  `D.addLoop` with a given label on the added circle, and the label of the added circle.
* `KhovanovB.incidence_addLoop`: the matrix of the differential.
* `KhovanovB.EnhancedState.qDegree_eq_removeLoop`: the degree.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- The circle through a dart of `D` is the circle through the same dart of `D.addLoop`. -/
theorem addLoopCircle_dartCircle (s : D.State) (d : D.Dart) :
    addLoopCircle D s (D.dartCircle s d) = D.addLoop.dartCircle s d :=
  (D.addLoop.dartCircle_eq_iff s _ _).2
    ((D.addLoop.circleSetoid s).symm (D.addLoop.circleRel_circleRoot s d))

/-- Two darts lie on one circle of `D.addLoop` exactly when they lie on one circle of `D`. -/
theorem dartCircle_addLoop_eq_iff (s : D.State) (d d' : D.Dart) :
    D.addLoop.dartCircle s d = D.addLoop.dartCircle s d' ↔ D.dartCircle s d = D.dartCircle s d' :=
  (D.addLoop.dartCircle_eq_iff s d d').trans (D.dartCircle_eq_iff s d d').symm

namespace EnhancedState

/-- The label of the added circle. -/
def loopLabel (S : EnhancedState D.addLoop) : Bool :=
  S.label (D.addLoop.loopCircle S.state (Fin.last D.loops))

/-- The enhanced state of `D.addLoop` given by an enhanced state of `D` and a label of the added
circle. -/
def addLoop (y : EnhancedState D) (ℓ : Bool) : EnhancedState D.addLoop where
  state := y.state
  label := Sum.elim (fun d => y.label (Sum.inl d))
    (Fin.lastCases ℓ (fun l => y.label (Sum.inr l)))

/-- The labels of the circles through the darts are kept when the added circle is forgotten. -/
theorem removeLoop_label_dartCircle (S : EnhancedState D.addLoop) (d : D.Dart) :
    S.removeLoop.label (D.dartCircle S.state d) = S.label (D.addLoop.dartCircle S.state d) :=
  congrArg S.label (addLoopCircle_dartCircle (D := D) S.state d)

/-- The labels of the components without crossings of `D` are kept when the added circle is
forgotten. -/
theorem removeLoop_label_loopCircle (S : EnhancedState D.addLoop) (l : Fin D.loops) :
    S.removeLoop.label (D.loopCircle S.state l) =
      S.label (D.addLoop.loopCircle S.state l.castSucc) :=
  rfl

theorem loopLabel_addLoop (y : EnhancedState D) (ℓ : Bool) : (y.addLoop ℓ).loopLabel = ℓ := by
  show Fin.lastCases (motive := fun _ => Bool) ℓ (fun l => y.label (Sum.inr l))
    (Fin.last D.loops) = ℓ
  exact Fin.lastCases_last

theorem removeLoop_addLoop (y : EnhancedState D) (ℓ : Bool) : (y.addLoop ℓ).removeLoop = y := by
  refine (eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => ?_⟩
  · exact (removeLoop_label_dartCircle (y.addLoop ℓ) d).trans rfl
  · exact (removeLoop_label_loopCircle (y.addLoop ℓ) l).trans
      (Fin.lastCases_castSucc (motive := fun _ => Bool) l)

theorem addLoop_removeLoop (S : EnhancedState D.addLoop) :
    S.removeLoop.addLoop S.loopLabel = S := by
  refine (eq_iff_label _ _).2 ⟨rfl, fun d => ?_, fun l => ?_⟩
  · exact removeLoop_label_dartCircle S d
  · induction l using Fin.lastCases with
    | last =>
      show Fin.lastCases (motive := fun _ => Bool) S.loopLabel
        (fun l => S.removeLoop.label (Sum.inr l)) (Fin.last D.loops) = _
      exact Fin.lastCases_last
    | cast l =>
      show Fin.lastCases (motive := fun _ => Bool) S.loopLabel
        (fun l => S.removeLoop.label (Sum.inr l)) l.castSucc = _
      exact Fin.lastCases_castSucc (motive := fun _ => Bool) l

/-- The enhanced states of `D.addLoop` are the enhanced states of `D` together with a label of
the added circle. -/
def addLoopEquiv (D : PD) : EnhancedState D × Bool ≃ EnhancedState D.addLoop where
  toFun p := p.1.addLoop p.2
  invFun S := (S.removeLoop, S.loopLabel)
  left_inv p := Prod.ext (removeLoop_addLoop p.1 p.2) (loopLabel_addLoop p.1 p.2)
  right_inv S := addLoop_removeLoop S

/-- A sum over the enhanced states of `D.addLoop` is the sum over the enhanced states of `D` of
the terms of the two labels of the added circle. -/
theorem sum_addLoop {M : Type*} [AddCommMonoid M] (f : EnhancedState D.addLoop → M) :
    ∑ S, f S = ∑ x : EnhancedState D, (f (x.addLoop false) + f (x.addLoop true)) := by
  rw [← (addLoopEquiv D).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    (Fintype.sum_bool fun ℓ => f (x.addLoop ℓ)).trans (add_comm _ _)

/-- A sum over the circles of an enhanced state of `D.addLoop` is the sum over the circles of
`D` plus the term of the added circle. -/
theorem sum_circle_eq_removeLoop {M : Type*} [AddCommMonoid M] (S : EnhancedState D.addLoop)
    (f : D.addLoop.Circle S.state → M) :
    ∑ C : D.addLoop.Circle S.state, f C =
      ∑ C : D.Circle S.removeLoop.state, f (addLoopCircle D S.removeLoop.state C) +
        f (D.addLoop.loopCircle S.state (Fin.last D.loops)) := by
  have h1 : ∑ C : D.addLoop.Circle S.state, f C =
      ∑ d : {d : D.Dart // D.IsFirstOnCircle S.removeLoop.state d}, f (Sum.inl d) +
        ∑ l : Fin (D.loops + 1), f (Sum.inr l) :=
    Fintype.sum_sum_type _
  have h2 : ∑ C : D.Circle S.removeLoop.state, f (addLoopCircle D S.removeLoop.state C) =
      ∑ d : {d : D.Dart // D.IsFirstOnCircle S.removeLoop.state d},
          f (addLoopCircle D S.removeLoop.state (Sum.inl d)) +
        ∑ l : Fin D.loops, f (addLoopCircle D S.removeLoop.state (Sum.inr l)) :=
    Fintype.sum_sum_type _
  have h3 : ∀ d : {d : D.Dart // D.IsFirstOnCircle S.removeLoop.state d},
      addLoopCircle D S.removeLoop.state (Sum.inl d) = Sum.inl d := fun d =>
    congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff S.removeLoop.state d.1).2 d.2))
  rw [h1, h2, Fin.sum_univ_castSucc, add_assoc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun d _ => (congrArg f (h3 d)).symm) rfl

/-- The height does not change when the added circle is forgotten. -/
theorem height_removeLoop (S : EnhancedState D.addLoop) : S.removeLoop.height = S.height :=
  rfl

/-- The degree of an enhanced state of `D.addLoop`: the label `1` of the added circle adds one
and the label `x` subtracts one. -/
theorem qDegree_eq_removeLoop (S : EnhancedState D.addLoop) :
    S.qDegree = S.removeLoop.qDegree + if S.loopLabel = true then -1 else 1 := by
  rw [qDegree_eq_cube, qDegree_eq_cube]
  unfold CubeDegree.qDegree CubeDegree.labelSum
  rw [← height_eq_cube, ← height_eq_cube, height_removeLoop]
  have key' : ∑ C : D.addLoop.Circle S.state, (if S.label C = true then (-1 : ℤ) else 1) =
      ∑ C : D.Circle S.removeLoop.state, (if S.removeLoop.label C = true then (-1 : ℤ) else 1) +
        if S.loopLabel = true then -1 else 1 :=
    sum_circle_eq_removeLoop S fun C => if S.label C = true then (-1 : ℤ) else 1
  show ∑ C : D.addLoop.Circle S.state, (if S.label C = true then (-1 : ℤ) else 1) + S.height =
    ∑ C : D.Circle S.removeLoop.state, (if S.removeLoop.label C = true then (-1 : ℤ) else 1) +
      S.height + if S.loopLabel = true then -1 else 1
  rw [key']
  ring

end EnhancedState

open EnhancedState

/-- The edge maps of `D.addLoop` are those of `D` on the enhanced states with the same label of
the added circle, and vanish between enhanced states with different labels of it. -/
theorem edgeIncidence_addLoop (m Δ : Bool → Bool → Bool → ℤ) (c : D.Crossing)
    (X Y : EnhancedState D.addLoop) :
    edgeIncidence m Δ D.addLoop c X Y =
      if Y.loopLabel = X.loopLabel then edgeIncidence m Δ D c X.removeLoop Y.removeLoop
      else 0 := by
  have hne : ∀ (S : EnhancedState D.addLoop) (d d' : D.Dart),
      D.addLoop.dartCircle S.state d ≠ D.addLoop.dartCircle S.state d' ↔
        D.dartCircle S.removeLoop.state d ≠ D.dartCircle S.removeLoop.state d' := fun S d d' =>
    not_congr (dartCircle_addLoop_eq_iff (D := D) S.removeLoop.state d d')
  have hcond : (X.state c = false ∧ Y.state = Function.update X.state c true ∧
      (∀ d : D.addLoop.Dart,
        D.addLoop.dartCircle X.state d ≠ D.addLoop.dartCircle X.state (c, 0) →
        D.addLoop.dartCircle X.state d ≠ D.addLoop.dartCircle X.state (c, 2) →
        Y.label (D.addLoop.dartCircle Y.state d) = X.label (D.addLoop.dartCircle X.state d)) ∧
      ∀ l : Fin D.addLoop.loops,
        Y.label (D.addLoop.loopCircle Y.state l) = X.label (D.addLoop.loopCircle X.state l)) ↔
      (Y.loopLabel = X.loopLabel ∧ (X.removeLoop.state c = false ∧
        Y.removeLoop.state = Function.update X.removeLoop.state c true ∧
        (∀ d : D.Dart,
          D.dartCircle X.removeLoop.state d ≠ D.dartCircle X.removeLoop.state (c, 0) →
          D.dartCircle X.removeLoop.state d ≠ D.dartCircle X.removeLoop.state (c, 2) →
          Y.removeLoop.label (D.dartCircle Y.removeLoop.state d) =
            X.removeLoop.label (D.dartCircle X.removeLoop.state d)) ∧
        ∀ l : Fin D.loops, Y.removeLoop.label (D.loopCircle Y.removeLoop.state l) =
          X.removeLoop.label (D.loopCircle X.removeLoop.state l))) := by
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h4 (Fin.last D.loops), h1, h2, fun d hd0 hd2 => ?_, fun l => h4 l.castSucc⟩
      exact (removeLoop_label_dartCircle Y d).trans ((h3 d ((hne X d _).2 hd0)
        ((hne X d _).2 hd2)).trans (removeLoop_label_dartCircle X d).symm)
    · rintro ⟨h0, h1, h2, h3, h4⟩
      refine ⟨h1, h2, fun d hd0 hd2 => ?_, fun l => ?_⟩
      · exact (removeLoop_label_dartCircle Y d).symm.trans ((h3 d ((hne X d _).1 hd0)
          ((hne X d _).1 hd2)).trans (removeLoop_label_dartCircle X d))
      · induction l using Fin.lastCases with
        | last => exact h0
        | cast l => exact h4 l
  unfold edgeIncidence
  by_cases hA : Y.loopLabel = X.loopLabel ∧ (X.removeLoop.state c = false ∧
        Y.removeLoop.state = Function.update X.removeLoop.state c true ∧
        (∀ d : D.Dart,
          D.dartCircle X.removeLoop.state d ≠ D.dartCircle X.removeLoop.state (c, 0) →
          D.dartCircle X.removeLoop.state d ≠ D.dartCircle X.removeLoop.state (c, 2) →
          Y.removeLoop.label (D.dartCircle Y.removeLoop.state d) =
            X.removeLoop.label (D.dartCircle X.removeLoop.state d)) ∧
        ∀ l : Fin D.loops, Y.removeLoop.label (D.loopCircle Y.removeLoop.state l) =
          X.removeLoop.label (D.loopCircle X.removeLoop.state l))
  · rw [if_pos (hcond.2 hA), if_pos hA.1, if_pos hA.2]
    have e0 : ∀ S : EnhancedState D.addLoop, S.removeLoop.label
        (D.dartCircle S.removeLoop.state (c, 0)) = S.label (D.addLoop.dartCircle S.state (c, 0)) :=
      fun S => removeLoop_label_dartCircle S (c, 0)
    have e2 : ∀ S : EnhancedState D.addLoop, S.removeLoop.label
        (D.dartCircle S.removeLoop.state (c, 2)) = S.label (D.addLoop.dartCircle S.state (c, 2)) :=
      fun S => removeLoop_label_dartCircle S (c, 2)
    rw [e0 X, e2 X, e0 Y, e2 Y]
    refine if_congr (and_congr (hne X _ _) (dartCircle_addLoop_eq_iff (D := D) _ _ _)) rfl
      (if_congr (and_congr (dartCircle_addLoop_eq_iff (D := D) _ _ _) (hne Y _ _)) rfl rfl)
  · rw [if_neg (fun h => hA (hcond.1 h))]
    by_cases h0 : Y.loopLabel = X.loopLabel
    · rw [if_pos h0, if_neg (fun h => hA ⟨h0, h⟩)]
    · rw [if_neg h0]

/-- **The differential of a diagram with a circle added.**  The matrix of the Khovanov
differential of `D.addLoop` is the matrix of `D` on the enhanced states with the same label of
the added circle, and vanishes between enhanced states with different labels of it. -/
theorem incidence_addLoop (X Y : EnhancedState D.addLoop) :
    incidence D.addLoop X Y =
      if Y.loopLabel = X.loopLabel then incidence D X.removeLoop Y.removeLoop else 0 := by
  unfold incidence cubeIncidence
  have key : ∀ c : D.Crossing,
      edgeSign X.state c * edgeIncidence mulCoeff comulCoeff D.addLoop c X Y =
        if Y.loopLabel = X.loopLabel then
          edgeSign X.removeLoop.state c *
            edgeIncidence mulCoeff comulCoeff D c X.removeLoop Y.removeLoop
        else 0 := by
    intro c
    rw [edgeIncidence_addLoop]
    by_cases h : Y.loopLabel = X.loopLabel
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, mul_zero]
  by_cases h : Y.loopLabel = X.loopLabel
  · rw [if_pos h]
    exact Finset.sum_congr rfl fun c _ => (key c).trans (if_pos h)
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun c _ => (key c).trans (if_neg h)

end KhovanovB
