/-
The weights of the membranes between two uprights, case by case.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepRing

/-!
# Membranes between two uprights

A membrane that moves one pigment between two neighbouring uprights at one height changes a coloured
ladder only there. Its weight is a sign times a power of the difference of the two variables. Both
exponents, and which pigments can move, depend on the pigments on the two uprights above, at and
below the membrane and on the parity of a height. The finitely many cases are checked.

* `FoamCat.Sl2.PairState`: the pigments on two uprights at one height.
* `FoamCat.Sl2.PairState.Fits`: the pigments that can move.
* `FoamCat.Sl2.PairState.stepExp`: the exponents of a membrane.
* `FoamCat.Sl2.PairState.gaugeExp`: the exponents of the factor of a rung.
-/

open GlFoam.Brick

namespace FoamCat.Sl2

/-- Exponents of `-1` and of the difference of the variables that give the same value. -/
def SameExp (e e' : ℤ × ℤ) : Prop := (e.1 - e'.1) % 2 = 0 ∧ e.2 = e'.2

instance (e e' : ℤ × ℤ) : Decidable (SameExp e e') := inferInstanceAs (Decidable (_ ∧ _))

/-- The sign of a direction: `true` is to the left. -/
def dirSign (d : Bool) : ℤ := if d then 1 else -1

/-- The exponents of the difference of the variables across a step in the direction `d`, of the
pigment `t` at its end and the other one at its beginning. -/
def acrossExp (d t : Bool) : ℤ × ℤ := ((!d).toNat + t.toNat, 1)

/-- The heights `g` of two pigments at a brick with the heights `G` at its neighbours are those of a
coloured web. -/
def RingFits (G : Bool → Fin 6 → ℤ) (g : Bool → ℤ) : Prop := ∀ k p, g p - G p k = 0 ∨
  g p - G p k = (g false - G false k + (g true - G true k)).sign

instance (G : Bool → Fin 6 → ℤ) (g : Bool → ℤ) : Decidable (RingFits G g) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The exponents of the weight of a membrane that changes the heights of two pigments at a brick
from `g` to `g'`, with the heights `G` at its neighbours, those of the second pigment less `c`. -/
def ringExp (c : ℤ) (G : Bool → Fin 6 → ℤ) (g g' : Bool → ℤ) : ℤ × ℤ :=
  let F := fun k => c + G true k
  (ringTurn (G false) (g false) (g' false) +
      ringEuler (G false) F (g false) (c + g true) (g' false) (c + g' true),
    -ringTurn (fun k => G false k - F k) (g false - (c + g true)) (g' false - (c + g' true)))

/-- The pigments on two neighbouring uprights: for each of the two pigments, whether it is on the
left and on the right one. -/
abbrev PairState : Type := (Bool × Bool) × (Bool × Bool)

namespace PairState

/-- The two uprights for one pigment. -/
def pigment (S : PairState) (p : Bool) : Bool × Bool := if p then S.2 else S.1

/-- A pigment on one of two uprights, the left one for `true`. -/
def only (d : Bool) : Bool × Bool := if d then (true, false) else (false, true)

/-- The two uprights are different. -/
theorem only_ne : ∀ d : Bool, only d ≠ only (!d) := by decide

/-- The state with one pigment put on one of the uprights. -/
def put (S : PairState) (p d : Bool) : PairState := if p then (S.1, only d) else (only d, S.2)

/-- The pigments after one is put on an upright. -/
theorem pigment_put (S : PairState) (p q d : Bool) :
    (S.put q d).pigment p = if p = q then only d else S.pigment p := by
  cases p <;> cases q <;> rfl

/-- A pigment that is moved and moved back. -/
theorem put_put : ∀ (S : PairState) (q d : Bool), S.pigment q = only d →
    (S.put q (!d)).put q d = S := by
  decide

/-- Different pigments move to different states. -/
theorem eq_of_put_eq : ∀ (S : PairState) (p q d : Bool), S.pigment p = only d →
    S.put p (!d) = S.put q (!d) → p = q := by
  decide

/-- The heights of a pigment at the neighbours of a brick between two uprights, less that on the
left of both, from the uprights above, beside and below the brick. -/
def ring (U M D : Bool × Bool) : Fin 6 → ℤ :=
  ![U.1.toNat, U.1.toNat + U.2.toNat, M.1.toNat + M.2.toNat, D.1.toNat, 0, 0]

/-- The exponents of the weight of a membrane that changes the state `M` to `M'` between the states
`U` above and `D` below, with the height `c` of the second pigment on the left. -/
def stepExp (c : ℤ) (U M M' D : PairState) : ℤ × ℤ :=
  ringExp c (fun p => ring (U.pigment p) (M.pigment p) (D.pigment p))
    (fun p => (M.pigment p).1.toNat) fun p => (M'.pigment p).1.toNat

/-- The exponents of the factor of a rung in the direction `d` above the state `R`. -/
def gaugeExp (c : ℤ) (d : Bool) (R : PairState) : ℤ × ℤ :=
  let t := fun p => if d then (R.pigment p).1 else (R.pigment p).2
  if t false = t true then (0, 0) else if t true = d then (c + R.2.1.toNat, 0) else (0, 1)

/-- The pigment `q` can be moved by `ε` between the uprights in the state `M`. -/
def Fits (ε : ℤ) (q : Bool) (U M D : PairState) : Prop :=
  RingFits (fun p => ring (U.pigment p) (M.pigment p) (D.pigment p))
    fun p => (M.pigment p).1.toNat + if p = q then ε else 0

instance (ε : ℤ) (q : Bool) (U M D : PairState) : Decidable (Fits ε q U M D) :=
  inferInstanceAs (Decidable (RingFits _ _))

/-- The labels of the two uprights are not negative after a change by `ε`. -/
def IsLabelled (ε : ℤ) (M : PairState) : Prop :=
  0 ≤ (M.1.1.toNat : ℤ) + M.2.1.toNat + ε ∧ 0 ≤ (M.1.2.toNat : ℤ) + M.2.2.toNat - ε

instance (ε : ℤ) (M : PairState) : Decidable (IsLabelled ε M) := inferInstanceAs (Decidable (_ ∧ _))

/-- The pigments that a creation moves. -/
theorem fits_create : ∀ (d q : Bool) (R : PairState), IsLabelled (-dirSign d) R →
    (Fits (-dirSign d) q R R R ↔ R.pigment q = only d) := by
  decide +kernel

/-- The weight of a creation. -/
theorem stepExp_create : ∀ (c : Fin 2) (d q : Bool) (R : PairState), R.pigment q = only d →
    SameExp (stepExp c R R (R.put q (!d)) R + gaugeExp c d (R.put q (!d)) + gaugeExp c (!d) R)
      (if (if d then (R.pigment (!q)).2 else (R.pigment (!q)).1) then acrossExp d q else 0) := by
  decide +kernel

/-- The pigments that an annihilation moves. -/
theorem fits_annihilate : ∀ (d p p' q : Bool) (D : PairState), D.pigment p = only d →
    (D.put p (!d)).pigment p' = only (!d) →
      (Fits (dirSign d) q ((D.put p (!d)).put p' d) (D.put p (!d)) D ↔
        ((D.put p (!d)).put p' d = D ∧ D.put p (!d) = D.put q (!d))) := by
  decide +kernel

/-- The weight of an annihilation. -/
theorem stepExp_annihilate : ∀ (c : Fin 2) (d q : Bool) (R : PairState), R.pigment q = only d →
    SameExp (stepExp c R (R.put q (!d)) R R) (gaugeExp c d (R.put q (!d)) + gaugeExp c (!d) R +
      if (if d then (R.pigment (!q)).1 else (R.pigment (!q)).2) then ((acrossExp d (!q)).1, -1)
      else 0) := by
  decide +kernel

/-- The weight of the opening of a rung, at which either pigment can move first. -/
theorem stepExp_split : ∀ (c : Fin 2) (d q : Bool),
    let D : PairState := (only (!d), only (!d))
    let U : PairState := (only d, only d)
    Fits (dirSign d) q U D D ∧
      SameExp (stepExp c U D (D.put q d) D + gaugeExp c d (D.put q d) + gaugeExp c d D) 0 := by
  decide +kernel

/-- The weight of the closing of a rung, at which the pigment that has moved moves back. -/
theorem stepExp_merge : ∀ (c : Fin 2) (d p q : Bool),
    let D : PairState := (only (!d), only (!d))
    let U : PairState := (only d, only d)
    (Fits (-dirSign d) q U (D.put p d) D ↔ p = q) ∧ SameExp (stepExp c U (D.put q d) D D)
      (gaugeExp c d (D.put q d) + gaugeExp c d D + ((acrossExp d q).1, -1)) := by
  decide +kernel

/-- The weight of a rung labelled `1` that moves up: the membrane moves its pigment back. -/
theorem stepExp_up : ∀ (c : Fin 2) (d p q : Bool) (D : PairState), D.pigment p = only (!d) →
    (Fits (-dirSign d) q (D.put p d) (D.put p d) D ↔ p = q) ∧
      SameExp (stepExp c (D.put p d) (D.put p d) D D) 0 := by
  decide +kernel

/-- The weight of a rung labelled `1` that moves down. -/
theorem stepExp_down : ∀ (c : Fin 2) (d p q : Bool) (D : PairState), D.pigment p = only (!d) →
    (Fits (dirSign d) q (D.put p d) D D ↔ p = q) ∧
      SameExp (stepExp c (D.put p d) D (D.put p d) D) 0 := by
  decide +kernel

/-- The weight of a rung labelled `2` that moves up or down. -/
theorem stepExp_double : ∀ (c : Fin 2) (d : Bool),
    let D : PairState := (only (!d), only (!d))
    let U : PairState := (only d, only d)
    SameExp (stepExp c U U D D) 0 ∧ SameExp (stepExp c U D U D) 0 := by
  decide +kernel

end PairState

end FoamCat.Sl2
