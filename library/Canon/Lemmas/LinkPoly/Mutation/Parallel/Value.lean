/-
The HOMFLY-PT value of glued codes.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Smoothing
import Canon.Lemmas.LinkPoly.Mutation.Valley
import Canon.Lemmas.Diagram.MoveWrithe

/-!
# The value of glued codes

The inside of a marked code acts as a functional on outsides, by the HOMFLY-PT value of the glued
code.  This functional obeys the skein relation at every crossing inside and at every crossing
outside.  The crossings of either side can be given any prescribed over strands.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.value`: the value of the glued code.
* `LinkPoly.Mutation.MarkedCode.setOver`: prescribed over strands on one side.

## Main statements

* `LinkPoly.Mutation.MarkedCode.value_skein_left`, `value_skein_right`,
  `value_setOver_update_left`, `value_setOver_update_right`.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

namespace MarkedCode

variable {N : ℕ} [NeZero N] {T U : MarkedCode N}

/-- The value of the inside of one code glued to the outside of another, and zero if the
directions at the marked crossings differ. -/
noncomputable def value (a : Rˣ) (z δ : R) (T U : MarkedCode N) : R :=
  if h : ∀ p, T.dir p = U.dir p then homflyValue a z δ (T.glue U h).diagram else 0

/-- The value of codes with the same directions at the marked crossings. -/
theorem value_eq (h : T.Matches U) : value a z δ T U = homflyValue a z δ (T.glue U h).diagram :=
  dif_pos h

/-- The sign of an inside crossing in a glued code. -/
theorem sign_glue_left (h : T.Matches U) {c : T.code.Crossing} (hc : T.OnSide true c) :
    (T.glue U h).code.sign (T.glue U h).ori (T.leftCrossing U h c hc) = T.code.sign T.ori c := by
  simp [PD.sign, glue, glueOri, leftCrossing, glueEquiv, glueSplit, glueOut, glueOver, PD.oddOver]

/-- The sign of an outside crossing in a glued code. -/
theorem sign_glue_right (h : T.Matches U) {c : U.code.Crossing} (hc : U.OnSide false c) :
    (T.glue U h).code.sign (T.glue U h).ori (T.rightCrossing U h c hc) = U.code.sign U.ori c := by
  simp [PD.sign, glue, glueOri, rightCrossing, glueEquiv, glueSplit, glueOut, glueOver, PD.oddOver]

/-- Relabelled diagrams have one value. -/
theorem homflyValue_congr (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {X Y : Σ D : PD, D.Orientation}
    (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out) : homflyValue a z δ X = homflyValue a z δ Y :=
  (invariantUpTo hδ _).iso X Y X.1.isPlanar le_rfl h

/-- **The skein relation inside.** -/
theorem value_skein_left (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {c : T.code.Crossing} (hc : T.OnSide true c) :
    value a z δ T U = coeffSwitch a (T.code.sign T.ori c) * value a z δ (T.switchAt c hc.1) U +
      coeffSmooth a z (T.code.sign T.ori c) * value a z δ (T.smoothAt c hc.1) U := by
  by_cases h : T.Matches U
  swap
  · have hz : ∀ T' U' : MarkedCode N, ¬ T'.Matches U' → value a z δ T' U' = 0 := fun _ _ e =>
      dif_neg e
    have h1 : ¬ Matches (T.switchAt c hc.1) U := h
    have h2 : ¬ Matches (T.smoothAt c hc.1) U := fun h' => h fun p =>
        (T.dir_smoothAt c hc.1 p).symm.trans (h' p)
    rw [hz T U h, hz _ _ h1, hz _ _ h2, mul_zero, mul_zero, add_zero]
  have e1 := homflyValue_congr (a := a) hδ (X := ((T.switchAt c hc.1).glue U
      (h.switchAt_left c hc.1)).diagram)
    (Y := switched (T.glue U h).diagram (T.leftCrossing U h c hc))
    (isoCarrying_glue_switchAt_left (h := h) hc)
  have e2 := homflyValue_congr (a := a) hδ (X := ((T.smoothAt c hc.1).glue U
      (h.smoothAt_left c hc.1)).diagram)
    (Y := smoothed (T.glue U h).diagram (T.leftCrossing U h c hc))
    (isoCarrying_glue_smoothAt_left (h := h) hc)
  rw [value_eq h, value_eq (h.switchAt_left c hc.1), value_eq (h.smoothAt_left c hc.1), e1, e2,
    ← sign_glue_left h hc]
  exact (invariantUpTo hδ _).skein (T.glue U h).diagram (T.glue U h).code.isPlanar le_rfl _

/-- **The skein relation outside.** -/
theorem value_skein_right (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {c : U.code.Crossing} (hc : U.OnSide false c) :
    value a z δ T U = coeffSwitch a (U.code.sign U.ori c) * value a z δ T (U.switchAt c hc.1) +
      coeffSmooth a z (U.code.sign U.ori c) * value a z δ T (U.smoothAt c hc.1) := by
  by_cases h : T.Matches U
  swap
  · have hz : ∀ T' U' : MarkedCode N, ¬ T'.Matches U' → value a z δ T' U' = 0 := fun _ _ e =>
      dif_neg e
    have h1 : ¬ Matches T (U.switchAt c hc.1) := h
    have h2 : ¬ Matches T (U.smoothAt c hc.1) := fun h' => h fun p => (h' p).trans
        (U.dir_smoothAt c hc.1 p)
    rw [hz T U h, hz _ _ h1, hz _ _ h2, mul_zero, mul_zero, add_zero]
  have e1 := homflyValue_congr (a := a) hδ (X := (T.glue (U.switchAt c hc.1)
      (h.switchAt_right c hc.1)).diagram)
    (Y := switched (T.glue U h).diagram (T.rightCrossing U h c hc))
    (isoCarrying_glue_switchAt_right (h := h) hc)
  have e2 := homflyValue_congr (a := a) hδ (X := (T.glue (U.smoothAt c hc.1)
      (h.smoothAt_right c hc.1)).diagram)
    (Y := smoothed (T.glue U h).diagram (T.rightCrossing U h c hc))
    (isoCarrying_glue_smoothAt_right (h := h) hc)
  rw [value_eq h, value_eq (h.switchAt_right c hc.1), value_eq (h.smoothAt_right c hc.1), e1, e2,
    ← sign_glue_right h hc]
  exact (invariantUpTo hδ _).skein (T.glue U h).diagram (T.glue U h).code.isPlanar le_rfl _

variable (T)

/-- A marked code with other over strands, the circle staying on top. -/
@[reducible]
def withOver (f : T.code.Dart → Bool) (hf : ∀ c i, f (c, i + 1) = !f (c, i))
    (hcirc : ∀ p, f (T.mark p, 1) = true) : MarkedCode N where
  code := { T.code with isOver := f, isOver_rot := hf }
  ori := ⟨T.ori.out, T.ori.out_edge, T.ori.out_opp, T.ori.loopDir⟩
  mark := T.mark
  inner := T.inner
  mark_injective := T.mark_injective
  edge_circle := T.edge_circle
  edge_region := T.edge_region
  circle_over := hcirc
  circle_out := T.circle_out

/-- Equal over strands give equal codes. -/
theorem withOver_congr {f g : T.code.Dart → Bool} (e : f = g) (hf hcirc hg hcirc') :
    T.withOver f hf hcirc = T.withOver g hg hcirc' := by
  subst e
  rfl

/-- The over strands that `o` prescribes at the crossings on the side `b`. -/
def overOf (b : Bool) (o : T.code.Crossing → Bool) (d : T.code.Dart) : Bool :=
  if T.OnSide b d.1 then (decide (d.2 = 1 ∨ d.2 = 3) == o d.1) else T.code.isOver d

/-- The over strands alternate around every crossing. -/
theorem overOf_rot (b : Bool) (o : T.code.Crossing → Bool) (c : T.code.Crossing) (i : ZMod 4) :
    T.overOf b o (c, i + 1) = !T.overOf b o (c, i) := by
  unfold overOf
  dsimp only
  split_ifs
  · have key : ∀ (i : ZMod 4) (b : Bool), (decide (i + 1 = 1 ∨ i + 1 = 3) == b) =
        !(decide (i = 1 ∨ i = 3) == b) := by decide
    exact key i (o c)
  · exact T.code.isOver_rot c i

/-- The circle stays on top. -/
theorem overOf_mark (b : Bool) (o : T.code.Crossing → Bool) (p : ZMod N) :
    T.overOf b o (T.mark p, 1) = true :=
  (if_neg fun h => h.1 (T.isMarked_mark p)).trans (T.circle_over p)

/-- **The marked code with the over strands on the side `b`
prescribed by `o`**: at a crossing `c` of that side
the strand through the darts `1` and `3` is over exactly if `o c` is true. -/
@[reducible]
def setOver (b : Bool) (o : T.code.Crossing → Bool) : MarkedCode N :=
  T.withOver (T.overOf b o) (T.overOf_rot b o) (T.overOf_mark b o)

/-- The over strand at a crossing inside. -/
theorem oddOver_setOver {b : Bool} {o : T.code.Crossing → Bool} {c : T.code.Crossing}
    (hc : T.OnSide b c) :
    (T.setOver b o).code.oddOver c = o c := by
  show T.overOf b o (c, 1) = o c
  rw [overOf, if_pos hc]
  cases o c <;> rfl

/-- A code has the over strands that it has. -/
theorem setOver_self {b : Bool} {o : T.code.Crossing → Bool}
    (h : ∀ c, T.OnSide b c → T.code.oddOver c = o c) : T.setOver b o = T := by
  refine (T.withOver_congr (g := T.code.isOver) (funext fun d => ?_) _ _ T.code.isOver_rot
    T.circle_over).trans rfl
  unfold overOf
  split_ifs with hd
  · rw [← h d.1 hd]
    exact (T.code.isOver_eq d.1 d.2).symm
  · rfl

/-- A switch of a prescribed over strand. -/
theorem switchAt_setOver {b : Bool} {o : T.code.Crossing → Bool} {c : T.code.Crossing}
    (hc : T.OnSide b c) :
    (T.setOver b o).switchAt c hc.1 = T.setOver b (Function.update o c (!o c)) := by
  refine (T.withOver_congr (f := fun d => if d.1 = c then !T.overOf b o d else T.overOf b o d)
    (funext fun d => ?_) ((T.setOver b o).switchAt c hc.1).code.isOver_rot
    ((T.setOver b o).switchAt c hc.1).circle_over _ _).trans rfl
  unfold overOf
  by_cases hd : d.1 = c
  · rw [if_pos hd, if_pos (hd ▸ hc), if_pos (hd ▸ hc), hd, Function.update_self]
    cases o c <;> cases decide (d.2 = 1 ∨ d.2 = 3) <;> rfl
  · rw [if_neg hd, Function.update_of_ne hd]

/-- Prescribing keeps the directions at the marked crossings. -/
theorem Matches.setOver {T U : MarkedCode N} (h : T.Matches U) (b : Bool)
    (o : T.code.Crossing → Bool) :
    (T.setOver b o).Matches U :=
  h

variable {T}

/-- **The skein relation between prescriptions that differ at one crossing
inside.** -/
theorem value_setOver_update_left (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (U : MarkedCode N)
    (o : T.code.Crossing → Bool) {c : T.code.Crossing} (hc : T.OnSide true c) :
    value a z δ (T.setOver true o) U =
      coeffSwitch a ((T.setOver true o).code.sign (T.setOver true o).ori c) *
          value a z δ (T.setOver true (Function.update o c (!o c))) U +
        coeffSmooth a z ((T.setOver true o).code.sign (T.setOver true o).ori c) *
          value a z δ ((T.setOver true o).smoothAt c hc.1) U := by
  rw [← T.switchAt_setOver hc]
  exact value_skein_left (T := T.setOver true o) hδ (c := c) hc

/-- **The skein relation between prescriptions that differ at one crossing
outside.** -/
theorem value_setOver_update_right (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (T : MarkedCode N)
    (o : U.code.Crossing → Bool) {c : U.code.Crossing} (hc : U.OnSide false c) :
    value a z δ T (U.setOver false o) =
      coeffSwitch a ((U.setOver false o).code.sign (U.setOver false o).ori c) *
          value a z δ T (U.setOver false (Function.update o c (!o c))) +
        coeffSmooth a z ((U.setOver false o).code.sign (U.setOver false o).ori c) *
          value a z δ T ((U.setOver false o).smoothAt c hc.1) := by
  rw [← U.switchAt_setOver hc]
  exact value_skein_right (U := U.setOver false o) hδ (c := c) hc

end MarkedCode

end Mutation

end LinkPoly
