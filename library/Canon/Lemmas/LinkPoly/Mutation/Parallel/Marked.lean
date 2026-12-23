/-
Diagram codes with a circle that lies over everything and crosses the link at marked crossings.
-/
import Canon.Diagram.Resolve
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Codes with a marked circle

A disc in the plane of a link diagram is recorded by adding its boundary circle to the diagram, on
top of everything.  The crossings of the circle with the link are marked, in counterclockwise
order; their darts `0` point into the disc and their darts `2` out of it.  A marked code therefore
contains a tangle code, the part inside, together with one way to complete it to a diagram, and
all constructions on codes, smoothings and potentials of flows, are available for it.

## Main definitions

* `LinkPoly.Mutation.MarkedCode N`: a code with a circle over everything that has `N` marked
  crossings, and `LinkPoly.Mutation.MarkedCode.region` of its darts.

## Main statements

* `LinkPoly.Mutation.MarkedCode.exists_potential_of_side`: a flow that vanishes on one side of
  the circle has a potential that vanishes there along the circle.
-/

namespace LinkPoly

namespace Mutation

open Diagram

/-- The region of a dart with respect to the marked crossings `mark` of a circle and the crossings
`inner` inside it: inside (`some true`), outside (`some false`), or on the circle (`none`). -/
def regionOf {N : ℕ} [NeZero N] {D : PD} (mark : ZMod N → D.Crossing) (inner : D.Crossing → Bool)
    (d : D.Dart) : Option Bool :=
  if ∃ p, mark p = d.1 then
    if d.2 = 0 then some true else if d.2 = 2 then some false else none
  else some (inner d.1)

/-- An oriented diagram code with a circle that lies over everything and crosses the rest in the
`N` marked crossings, counterclockwise in their order, and a side for every other crossing. -/
structure MarkedCode (N : ℕ) [NeZero N] where
  /-- The code, with the circle. -/
  code : PD
  /-- The directions of its components, the circle running counterclockwise. -/
  ori : code.Orientation
  /-- The crossings of the circle. -/
  mark : ZMod N → code.Crossing
  /-- Whether a crossing that is not marked lies inside. -/
  inner : code.Crossing → Bool
  /-- Different marks are different crossings. -/
  mark_injective : Function.Injective mark
  /-- The circle runs from one marked crossing to the next. -/
  edge_circle : ∀ p, code.edge (mark p, 3) = (mark (p + 1), 1)
  /-- An arc does not cross the circle away from the marked crossings. -/
  edge_region : ∀ d, regionOf mark inner (code.edge d) = regionOf mark inner d
  /-- The circle lies on top. -/
  circle_over : ∀ p, code.isOver (mark p, 1) = true
  /-- The circle runs counterclockwise. -/
  circle_out : ∀ p, ori.out (mark p, 3) = true

namespace MarkedCode

variable {N : ℕ} [NeZero N] (T : MarkedCode N)

/-- The oriented diagram of a marked code. -/
@[reducible]
def diagram : Σ D : PD, D.Orientation :=
  ⟨T.code, T.ori⟩

/-- The region of a dart. -/
def region (d : T.code.Dart) : Option Bool :=
  regionOf T.mark T.inner d

/-- A crossing of the circle. -/
def IsMarked (c : T.code.Crossing) : Prop :=
  ∃ p, T.mark p = c

instance (c : T.code.Crossing) : Decidable (T.IsMarked c) := by
  unfold IsMarked; infer_instance

/-- The marked crossings are marked. -/
theorem isMarked_mark (p : ZMod N) : T.IsMarked (T.mark p) :=
  ⟨p, rfl⟩

/-- Away from the circle the region is the side of the crossing. -/
theorem region_of_not_isMarked {d : T.code.Dart} (h : ¬ T.IsMarked d.1) :
    T.region d = some (T.inner d.1) :=
  if_neg h

/-- The regions of the darts at a marked crossing. -/
theorem region_mark (p : ZMod N) (i : ZMod 4) :
    T.region (T.mark p, i) =
      if i = 0 then some true else if i = 2 then some false else none :=
  if_pos (T.isMarked_mark p)

/-- An arc keeps the region. -/
@[simp]
theorem region_edge (d : T.code.Dart) : T.region (T.code.edge d) = T.region d :=
  T.edge_region d

/-- The two darts of a passage are both on the circle or both off it. -/
theorem region_opp_eq_none_iff (d : T.code.Dart) :
    T.region (T.code.opp d) = none ↔ T.region d = none := by
  obtain ⟨c, i⟩ := d
  by_cases hm : T.IsMarked c
  · obtain ⟨p, rfl⟩ := hm
    show T.region (T.mark p, i + 2) = none ↔ T.region (T.mark p, i) = none
    rw [T.region_mark, T.region_mark]
    revert i
    decide
  · rw [T.region_of_not_isMarked (d := T.code.opp (c, i)) hm,
      T.region_of_not_isMarked (d := (c, i)) hm]
    simp

/-- The circle backwards. -/
theorem edge_circle' (p : ZMod N) : T.code.edge (T.mark p, 1) = (T.mark (p - 1), 3) := by
  conv_lhs => rw [← sub_add_cancel p 1]
  rw [← T.edge_circle, T.code.edge_edge]

/-- The darts on the circle. -/
theorem region_eq_none_iff {d : T.code.Dart} :
    T.region d = none ↔ ∃ p, d = (T.mark p, 1) ∨ d = (T.mark p, 3) := by
  constructor
  · intro h
    by_cases hd : T.IsMarked d.1
    · obtain ⟨p, hp⟩ := hd
      obtain ⟨c, i⟩ := d
      obtain rfl : T.mark p = c := hp
      rw [T.region_mark] at h
      have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · simp at h
      · exact ⟨p, Or.inl rfl⟩
      · simp +decide at h
      · exact ⟨p, Or.inr rfl⟩
    · rw [T.region_of_not_isMarked hd] at h
      cases h
  · rintro ⟨p, rfl | rfl⟩ <;> rw [T.region_mark] <;> decide

/-- The direction of the strand at a marked point: `true` if it enters the disc there. -/
def dir (p : ZMod N) : Bool :=
  T.ori.out (T.mark p, 0)

/-- The directions at a marked crossing. -/
theorem out_mark (p : ZMod N) (i : ZMod 4) :
    T.ori.out (T.mark p, i) =
      if i = 0 then T.dir p else if i = 2 then !T.dir p else decide (i = 3) := by
  have h := T.ori.out_opp
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · rfl
  · have := h (T.mark p, 3)
    rw [T.circle_out] at this
    exact this
  · exact h (T.mark p, 0)
  · exact T.circle_out p

/-- A flow that vanishes on one side has a potential that vanishes along the circle on that
side. -/
theorem exists_potential_of_side (b : Bool) (z : T.code.Dart → ℤ)
    (hz : ∀ d, z (T.code.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0)
    (hside : ∀ d, T.region d = some (!b) → z d = 0) :
    ∃ g : T.code.Dart → ℚ, (∀ d, g (T.code.rot (T.code.edge d)) = g d) ∧
      (∀ d, (z d : ℚ) = g d - g (T.code.edge d)) ∧
      ∀ p, g (T.mark p, if b then 3 else 1) = 0 := by
  obtain ⟨g, hface, hpot⟩ : ∃ g : T.code.Dart → ℚ, (∀ d, g (T.code.rot (T.code.edge d)) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (T.code.edge d) :=
    exists_flow_potential T.code.edge T.code.edge_edge T.code.edge_ne
      ((isPlanarPairing_iff T.code.edge_edge).1 T.code.planar.out) z hz hc
  have hrot : ∀ d, g (T.code.rot d) = g (T.code.edge d) := fun d => by
    have h' := hface (T.code.edge d)
    rwa [T.code.edge_edge] at h'
  -- the potential takes one value along the circle on the side on which the flow vanishes
  have step : ∀ p, g (T.mark (p + 1), if b then 3 else 1) = g (T.mark p, if b then 3 else 1) := by
    intro p
    cases b
    · have h1 := hrot (T.mark (p + 1), 1)
      have h2 := hrot (T.mark p, 3)
      have h0 : z (T.mark p, 0) = 0 := hside _ (by rw [T.region_mark]; rfl)
      have h3 := hpot (T.mark p, 0)
      have h4 := hrot (T.mark p, 0)
      rw [T.edge_circle] at h2
      simp only [PD.rot, show (3 : ZMod 4) + 1 = 0 from rfl] at h2
      rw [h0] at h3
      simp only [PD.rot, zero_add] at h4
      simp only [Bool.false_eq_true, if_false]
      rw [← h2, h4]
      push_cast at h3
      linarith
    · have h2 := hrot (T.mark (p + 1), 1)
      have h0 : z (T.mark (p + 1), 2) = 0 := hside _ (by rw [T.region_mark]; rfl)
      have h3 := hpot (T.mark (p + 1), 2)
      have h4 := hrot (T.mark (p + 1), 2)
      rw [T.edge_circle', add_sub_cancel_right] at h2
      simp only [PD.rot, show (1 : ZMod 4) + 1 = 2 from rfl] at h2
      rw [h0] at h3
      simp only [PD.rot, show (2 : ZMod 4) + 1 = 3 from rfl] at h4
      simp only [if_true]
      rw [← h2, h4]
      push_cast at h3
      linarith
  have hconst : ∀ p, g (T.mark p, if b then 3 else 1) = g (T.mark 0, if b then 3 else 1) := by
    intro p
    have hn : ∀ n : ℕ, g (T.mark (n : ZMod N), if b then 3 else 1) =
        g (T.mark 0, if b then 3 else 1) := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero]
      | succ n ih => rw [Nat.cast_succ, step, ih]
    have := hn p.val
    rwa [ZMod.natCast_zmod_val] at this
  refine ⟨fun d => g d - g (T.mark 0, if b then 3 else 1), fun d => ?_, fun d => ?_, fun p => ?_⟩
  · simp only [hface]
  · rw [hpot]
    ring
  · show _ - _ = (0 : ℚ)
    rw [hconst p, sub_self]

end MarkedCode

end Mutation

end LinkPoly
