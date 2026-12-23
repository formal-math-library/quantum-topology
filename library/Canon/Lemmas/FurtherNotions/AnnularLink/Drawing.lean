/-
Annular diagrams with circles, drawn outwards from a fixed inner circle.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Pairs

/-!
# Drawings

An annular diagram is drawn outwards from its inner circle: new curves are added between
neighbouring outer points, neighbouring outer points are joined, and the outer circle is turned.

## Main definitions

* `FurtherNotions.AnnularLink.Drawing n`: an annular diagram from `n` inner points with some circles.
* `FurtherNotions.AnnularLink.Drawing.add`, `FurtherNotions.AnnularLink.Drawing.join`,
  `FurtherNotions.AnnularLink.Drawing.turn`: the three ways to continue a drawing.
* `FurtherNotions.AnnularLink.Drawing.wrap`: a new curve across the cut between the periods.

## Main results

* `FurtherNotions.AnnularLink.Drawing.join_zero_wrap_wrap`: two curves across the cut, joined on one
  side of it, are a new curve on the other side.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL

variable {n m p s i j : ℕ}

/-- An annular diagram from `n` inner points together with a number of circles that bound discs;
the number of outer points is not fixed. -/
abbrev Drawing (n : ℕ) : Type :=
  Σ m : ℕ, Diagram n m × ℕ

namespace Drawing

/-- A diagram glued outside a diagram with circles. -/
def glue (E : Diagram m s) (X : Diagram n m × ℕ) : Diagram n s × ℕ :=
  (E.comp X.1, X.2 + E.circles X.1)

/-- Two diagrams glued one after the other, and the circles between them. -/
theorem glue_glue (F : Diagram p s) (E : Diagram m p) (X : Diagram n m × ℕ) :
    glue F (glue E X) = ((glue (F.comp E) X).1, (glue (F.comp E) X).2 + F.circles E) := by
  have h := Diagram.circles_assoc F E X.1
  refine Prod.ext (Diagram.comp_assoc F E X.1).symm ?_
  simp only [glue]
  omega

/-- Equal composites without circles glue in the same way. -/
theorem glue_glue_eq {p' : ℕ} {F : Diagram p s} {E : Diagram m p} {F' : Diagram p' s}
    {E' : Diagram m p'} (h : F.comp E = F'.comp E') (h₀ : F.circles E = 0)
    (h₀' : F'.circles E' = 0) (X : Diagram n m × ℕ) : glue F (glue E X) = glue F' (glue E' X) := by
  rw [glue_glue, glue_glue, h, h₀, h₀']

/-- Radial curves glued outside change nothing. -/
theorem glue_id (X : Diagram n m × ℕ) : glue (Diagram.id m) X = X :=
  Prod.ext (Diagram.id_comp _) (by simp [glue, Diagram.circles_id_left])

/-- A new curve between the neighbouring outer points numbered `i` and `i + 1`. -/
def add (i : ℕ) (X : Drawing n) : Drawing n :=
  if h : i ≤ X.1 then ⟨X.1 + 2, glue (newPair X.1 i h) X.2⟩ else X

/-- The outer points numbered `i` and `i + 1` joined on the outside. -/
def join (i : ℕ) : Drawing n → Drawing n
  | ⟨m + 2, X⟩ => if h : i ≤ m then ⟨m, glue (newPair m i h).adjoint X⟩ else ⟨m + 2, X⟩
  | X => X

/-- The outer circle turned by `c` marked points. -/
def turn (c : ℤ) (X : Drawing n) : Drawing n :=
  ⟨X.1, glue (Diagram.rotation X.1 c) X.2⟩

/-- One more circle that bounds a disc. -/
def circle (X : Drawing n) : Drawing n :=
  ⟨X.1, X.2.1, X.2.2 + 1⟩

/-- A new curve on a diagram with a known number of outer points. -/
theorem add_mk (h : i ≤ m) (X : Diagram n m × ℕ) :
    add i (⟨m, X⟩ : Drawing n) = ⟨m + 2, glue (newPair m i h) X⟩ :=
  dif_pos h

/-- Joined points on a diagram with a known number of outer points. -/
theorem join_mk (h : i ≤ m) (X : Diagram n (m + 2) × ℕ) :
    join i (⟨m + 2, X⟩ : Drawing n) = ⟨m, glue (newPair m i h).adjoint X⟩ :=
  dif_pos h

/-- A new curve adds two outer points. -/
theorem size_add {X : Drawing n} (h : i ≤ X.1) : (add i X).1 = X.1 + 2 := by
  rw [add, dif_pos h]

/-- Joining removes two outer points. -/
theorem size_join {X : Drawing n} (h : i + 2 ≤ X.1) : (join i X).1 + 2 = X.1 := by
  obtain ⟨_ | _ | m, X⟩ := X
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rw [join_mk (by simpa using h)]

/-- Two new curves can be drawn in either order. -/
theorem add_add {X : Drawing n} (hij : i ≤ j) (hj : j ≤ X.1) :
    add (j + 2) (add i X) = add i (add j X) := by
  obtain ⟨m, X⟩ := X
  have hj' : j ≤ m := hj
  rw [add_mk (hij.trans hj'), add_mk hj', add_mk (by omega), add_mk (by omega)]
  exact congrArg (Sigma.mk _) (glue_glue_eq (newPair_newPair hij hj')
    (newPair_comp_circles _ _).1 (newPair_comp_circles _ _).1 X)

/-- A new curve and joined points after it can be drawn in either order. -/
theorem join_add_of_le {X : Drawing n} (hij : i ≤ j) (hj : j + 2 ≤ X.1) :
    join (j + 2) (add i X) = add i (join j X) := by
  obtain ⟨_ | _ | m, X⟩ := X
  · exact absurd hj (by simp)
  · exact absurd hj (by simp)
  have hj' : j ≤ m := by simpa using hj
  rw [add_mk (by omega), join_mk (by omega), join_mk hj', add_mk (by omega)]
  exact congrArg (Sigma.mk _) (glue_glue_eq (joinPair_newPair hij hj').1
    (joinPair_newPair hij hj').2 (newPair_comp_circles _ _).1 X)

/-- A new curve and joined points before it can be drawn in either order. -/
theorem join_add_of_ge {X : Drawing n} (hij : i ≤ j) (hj : j + 2 ≤ X.1) :
    join i (add (j + 2) X) = add j (join i X) := by
  obtain ⟨_ | _ | m, X⟩ := X
  · exact absurd hj (by simp)
  · exact absurd hj (by simp)
  have hj' : j ≤ m := by simpa using hj
  rw [add_mk (by omega), join_mk (by omega), join_mk (by omega), add_mk hj']
  refine congrArg (Sigma.mk _) (glue_glue_eq ?_ ?_ (newPair_comp_circles _ _).1 X)
  · have := congrArg Diagram.adjoint (joinPair_newPair hij hj').1
    rwa [Diagram.adjoint_comp, Diagram.adjoint_comp, Diagram.adjoint_adjoint,
      Diagram.adjoint_adjoint] at this
  · have := Diagram.circles_adjoint (newPair (m + 2) (j + 2) (by omega)).adjoint
      (newPair (m + 2) i (by omega))
    rwa [Diagram.adjoint_adjoint, (joinPair_newPair hij hj').2] at this

/-- Two pairs of points can be joined in either order. -/
theorem join_join {X : Drawing n} (hij : i ≤ j) (hj : j + 4 ≤ X.1) :
    join i (join (j + 2) X) = join j (join i X) := by
  obtain ⟨m', X⟩ := X
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 2 + 2 := ⟨m' - 4, by simp at hj; omega⟩
  have hj' : j ≤ m := by simpa using hj
  rw [join_mk (by omega), join_mk (by omega), join_mk (by omega), join_mk hj']
  refine congrArg (Sigma.mk _) (glue_glue_eq ?_ ?_ ?_ X)
  · have := congrArg Diagram.adjoint (newPair_newPair hij hj')
    rwa [Diagram.adjoint_comp, Diagram.adjoint_comp] at this
  · exact (Diagram.circles_adjoint _ _).trans (newPair_comp_circles _ _).1
  · exact (Diagram.circles_adjoint _ _).trans (newPair_comp_circles _ _).1

/-- A zigzag, its middle part going back: it can be pulled straight. -/
theorem join_succ_add {X : Drawing n} (h : i + 1 ≤ X.1) : join (i + 1) (add i X) = X := by
  obtain ⟨m, X⟩ := X
  have h' : i + 1 ≤ m := h
  rw [add_mk (by omega), join_mk h', glue_glue, (joinPair_zigzag h').1, (joinPair_zigzag h').2,
    glue_id]
  rfl

/-- A zigzag, its middle part going forwards: it can be pulled straight. -/
theorem join_add_succ {X : Drawing n} (h : i + 1 ≤ X.1) : join i (add (i + 1) X) = X := by
  obtain ⟨m, X⟩ := X
  have h' : i + 1 ≤ m := h
  have h₁ := congrArg Diagram.adjoint (joinPair_zigzag h').1
  rw [Diagram.adjoint_comp, Diagram.adjoint_adjoint, Diagram.adjoint_id] at h₁
  have h₂ := Diagram.circles_adjoint (newPair m (i + 1) h').adjoint (newPair m i (by omega))
  rw [Diagram.adjoint_adjoint, (joinPair_zigzag h').2] at h₂
  rw [add_mk h', join_mk (by omega), glue_glue, h₁, h₂, glue_id]
  rfl

/-- A new curve with joined ends is a circle. -/
theorem join_add_self {X : Drawing n} (h : i ≤ X.1) : join i (add i X) = X.circle := by
  obtain ⟨m, X⟩ := X
  have h' : i ≤ m := h
  rw [add_mk h', join_mk h', glue_glue, (joinPair_circle h').1, (joinPair_circle h').2, glue_id]
  rfl

/-! ### Turning the outer circle -/

/-- Turning twice. -/
theorem turn_turn (a b : ℤ) (X : Drawing n) : turn a (turn b X) = turn (a + b) X := by
  obtain ⟨m, X⟩ := X
  have h := glue_glue (Diagram.rotation m a) (Diagram.rotation m b) X
  rw [(Diagram.rotation_comp_rotation b a).1, (Diagram.rotation_comp_rotation b a).2] at h
  exact congrArg (Sigma.mk m) h

/-- Turning by no point. -/
theorem turn_zero (X : Drawing n) : turn 0 X = X := by
  refine congrArg (Sigma.mk X.1) ?_
  rw [Diagram.rotation_zero, glue_id]

/-- A new curve moves to the next place when the outer circle turns. -/
theorem turn_add {X : Drawing n} (h : i + 1 ≤ X.1) :
    turn 1 (add i X) = add (i + 1) (turn 1 X) := by
  obtain ⟨m, X⟩ := X
  have h' : i + 1 ≤ m := h
  rw [add_mk (by omega), turn, turn, add_mk h']
  exact congrArg (Sigma.mk _) (glue_glue_eq (turn_newPair h') (rotation_comp_circles _ _).1
    (newPair_comp_circles _ _).1 X)

/-- The reflection of a turned circle. -/
theorem adjoint_rotation (c : ℤ) :
    (Diagram.rotation m c).adjoint = Diagram.rotation m (-c) := by
  refine Diagram.ext (funext fun x => ?_) rfl
  rcases x with a | a
  · rfl
  · show Sum.inl (a.shift c) = Sum.inl (a.shift (- -c))
    rw [neg_neg]

/-- Joined points move to the next place when the outer circle turns. -/
theorem turn_join {X : Drawing n} (h : i + 3 ≤ X.1) :
    turn 1 (join i X) = join (i + 1) (turn 1 X) := by
  obtain ⟨m', X⟩ := X
  obtain ⟨m, rfl⟩ : ∃ m, m' = m + 2 := ⟨m' - 2, by simp at h; omega⟩
  have h' : i + 1 ≤ m := by simpa using h
  have e : ∀ Y : Drawing n, Y.1 = m + 2 → join i (turn (-1) Y) = turn (-1) (join (i + 1) Y) := by
    rintro ⟨_, Y⟩ rfl
    have h₁ := congrArg Diagram.adjoint (turn_newPair h')
    rw [Diagram.adjoint_comp, Diagram.adjoint_comp, adjoint_rotation, adjoint_rotation] at h₁
    rw [join_mk h', turn, turn, join_mk (by omega)]
    refine congrArg (Sigma.mk _) (glue_glue_eq h₁ ?_ (rotation_comp_circles _ _).1 Y)
    have h₂ := Diagram.circles_adjoint (Diagram.rotation (m + 2) 1) (newPair m i (by omega))
    rwa [adjoint_rotation, (rotation_comp_circles _ _).1] at h₂
  have := congrArg (turn 1) (e (turn 1 ⟨m + 2, X⟩) rfl)
  rwa [turn_turn, turn_turn, neg_add_cancel, add_neg_cancel, turn_zero, turn_zero] at this

/-- A new curve across the cut between the periods: its ends become the last outer point of one
period and the first one of the next. -/
def wrap (X : Drawing n) : Drawing n :=
  turn (-1) (add 0 X)

/-- The curve across the cut, drawn from the other side of the cut. -/
theorem wrap_eq (X : Drawing n) : wrap X = turn 1 (add X.1 X) := by
  obtain ⟨m, X⟩ := X
  rw [wrap, add_mk (Nat.zero_le m), add_mk le_rfl]
  exact congrArg (Sigma.mk _) (glue_glue_eq turn_newPair_last (rotation_comp_circles _ _).1
    (rotation_comp_circles _ _).1 X).symm

/-- A curve across the cut adds two outer points. -/
theorem size_wrap (X : Drawing n) : (wrap X).1 = X.1 + 2 :=
  size_add (Nat.zero_le _)

/-- A new curve can be drawn before or after the curve across the cut. -/
theorem wrap_add {X : Drawing n} (h : i ≤ X.1) : wrap (add i X) = add (i + 1) (wrap X) := by
  have h₁ : turn 1 (wrap (add i X)) = turn 1 (add (i + 1) (wrap X)) := by
    rw [turn_add (by rw [size_wrap]; omega), wrap, wrap, turn_turn, turn_turn, add_neg_cancel,
      turn_zero, turn_zero, ← add_add (Nat.zero_le i) h]
  have := congrArg (turn (-1)) h₁
  rwa [turn_turn, turn_turn, neg_add_cancel, turn_zero, turn_zero] at this

/-- Points can be joined before or after the curve across the cut is drawn. -/
theorem wrap_join {X : Drawing n} (h : i + 2 ≤ X.1) : wrap (join i X) = join (i + 1) (wrap X) := by
  have h₁ : turn 1 (wrap (join i X)) = turn 1 (join (i + 1) (wrap X)) := by
    rw [turn_join (by rw [size_wrap]; omega), wrap, wrap, turn_turn, turn_turn, add_neg_cancel,
      turn_zero, turn_zero, join_add_of_le (Nat.zero_le i) h]
  have := congrArg (turn (-1)) h₁
  rwa [turn_turn, turn_turn, neg_add_cancel, turn_zero, turn_zero] at this

/-- The curve across the cut joined to the first point turns the circle backwards. -/
theorem join_zero_wrap {X : Drawing n} (h : 1 ≤ X.1) : join 0 (wrap X) = turn (-1) X := by
  have h₁ := turn_join (i := 0) (X := wrap X) (by rw [size_wrap]; omega)
  rw [wrap, turn_turn, add_neg_cancel, turn_zero, join_succ_add h] at h₁
  have := congrArg (turn (-1)) h₁
  rwa [turn_turn, neg_add_cancel, turn_zero] at this

/-- The curve across the cut joined to the last point turns the circle forwards. -/
theorem join_last_wrap {X : Drawing n} (h : 1 ≤ X.1) : join X.1 (wrap X) = turn 1 X := by
  obtain ⟨m, hm⟩ : ∃ m, X.1 = m + 1 := ⟨X.1 - 1, by omega⟩
  rw [wrap_eq, hm, ← turn_join (by rw [size_add (by omega)]; omega), join_add_succ (by omega)]

/-- Two curves across the cut, joined on one side of it, are a new pair on the other side. -/
theorem join_zero_wrap_wrap (X : Drawing n) : join 0 (wrap (wrap X)) = add X.1 X := by
  rw [join_zero_wrap (by rw [size_wrap]; omega), wrap_eq, turn_turn, neg_add_cancel, turn_zero]

/-- Two curves across the cut, joined behind it, are a new pair before it. -/
theorem join_last_wrap_wrap (X : Drawing n) : join (X.1 + 2) (wrap (wrap X)) = add 0 X := by
  have := join_last_wrap (X := wrap X) (by rw [size_wrap]; omega)
  rw [size_wrap] at this
  rw [this, wrap, turn_turn, add_neg_cancel, turn_zero]

end Drawing

end FurtherNotions.AnnularLink
