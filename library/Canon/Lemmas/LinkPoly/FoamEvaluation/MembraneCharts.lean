/-
The charts of the links in a membrane foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkChart
import Canon.Lemmas.LinkPoly.FoamEvaluation.FiniteCheck
import Canon.Lemmas.LinkPoly.FoamEvaluation.StarGlue
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Membrane charts

Besides circles two kinds of drawn graphs occur as links in a membrane foam: the star of two or
three legs at a point of the bounding planes, and at a point of the middle plane the graph made of
the walls below and above with, at a corner of the membrane, two arcs of the membrane.

* `GlFoam.planeChart`, `GlFoam.MiddleShape.chart`: the two charts.
* `GlFoam.planeChart_laws`, `GlFoam.MiddleShape.chart_laws`: their
  graphs are links and their regions are as many as Euler's formula asks.
-/

namespace GlFoam

open Triangulation FiniteCheck

/-- The chart at a point of a bounding plane: from the tip a leg of two arcs for every segment,
the legs met in the order of their numbers. -/
def planeChart (n : ℕ) [NeZero n] : LinkChart (Unit ⊕ Fin n ⊕ Fin n) (Fin n × Bool) where
  node x := if x.2 then .inr (.inl x.1.1) else if x.1.2 then .inr (.inr x.1.1) else .inl ()
  turn x :=
    if x.2 then ((x.1.1, !x.1.2), true)
    else if x.1.2 then x else ((x.1.1 + 1, false), false)

/-- Which walls and which membrane meet at a point of the middle plane, whose segments are
numbered counterclockwise, those along the membrane first. -/
structure MiddleShape where
  /-- The wall below is there. -/
  lower : Fin 3 → Bool
  /-- The wall above is there. -/
  upper : Fin 3 → Bool
  /-- The membrane is there, between the segments numbered `0` and `1`. -/
  membrane : Bool

namespace MiddleShape

variable (S : MiddleShape)

/-- The wall on the given side, `true` for the upper one, over a segment. -/
def wall (s : Bool) (i : Fin 3) : Bool := if s then S.upper i else S.lower i

/-- There are as many walls and segments as at a point of a membrane foam. -/
def IsValid : Prop :=
  (∀ s, (Finset.univ.filter fun i => S.wall s i = true).card ≠ 1) ∧
    (∃ i, S.lower i = true ∨ S.upper i = true) ∧
    (if S.membrane then (S.lower 0 = true ∨ S.upper 0 = true) ∧
      (S.lower 1 = true ∨ S.upper 1 = true) ∧ S.lower 2 = S.upper 2
    else ∀ i, S.lower i = S.upper i)

instance : Decidable S.IsValid :=
  inferInstanceAs (Decidable ((∀ s, (Finset.univ.filter fun i => S.wall s i = true).card ≠ 1) ∧
    (∃ i, S.lower i = true ∨ S.upper i = true) ∧ _))

/-- The points that occur. -/
def HasPoint : GluedPoint (Fin 3) ⊕ Unit → Prop
  | .inl (.inl s) => ∃ i, S.wall s i = true
  | .inl (.inr (.inl i)) => S.lower i = true ∨ S.upper i = true
  | .inl (.inr (.inr x)) => S.wall x.1 x.2 = true
  | .inr _ => S.membrane = true

instance : DecidablePred S.HasPoint
  | .inl (.inl s) => inferInstanceAs (Decidable (∃ i, S.wall s i = true))
  | .inl (.inr (.inl i)) => inferInstanceAs (Decidable (S.lower i = true ∨ S.upper i = true))
  | .inl (.inr (.inr x)) => inferInstanceAs (Decidable (S.wall x.1 x.2 = true))
  | .inr _ => inferInstanceAs (Decidable (S.membrane = true))

/-- The arcs that occur: of the wall on a side over a segment the one at the segment (`true`) and
the one at the tip, and of the membrane those to the segments `0` (`false`) and `1`. -/
def HasArc : (Fin 3 × Bool × Bool) ⊕ Bool → Prop
  | .inl a => S.wall a.2.1 a.1 = true
  | .inr _ => S.membrane = true

instance : DecidablePred S.HasArc
  | .inl a => inferInstanceAs (Decidable (S.wall a.2.1 a.1 = true))
  | .inr _ => inferInstanceAs (Decidable (S.membrane = true))

instance : DecidableEq {x // S.HasPoint x} := Subtype.instDecidableEq

instance : DecidableEq {a // S.HasArc a} := Subtype.instDecidableEq

instance : Fintype {x // S.HasPoint x} := Subtype.fintype _

instance : Fintype {a // S.HasArc a} := Subtype.fintype _

/-- The point of an arc end among all possible ones. -/
def pointOf : ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool → GluedPoint (Fin 3) ⊕ Unit
  | (.inl (i, s, _), true) => .inl (.inr (.inr (s, i)))
  | (.inl (i, _, true), false) => .inl (.inr (.inl i))
  | (.inl (_, s, false), false) => .inl (.inl s)
  | (.inr _, true) => .inr ()
  | (.inr b, false) => .inl (.inr (.inl (if b then 1 else 0)))

/-- The turn at a point: at a tip the segments counterclockwise above and clockwise below, at a
segment below, membrane, above at the segment `0` and below, above, membrane at the segment `1`,
leaving out what is absent. -/
def turnOf : ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool → ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool
  | (.inl (i, s, t), true) => (.inl (i, s, !t), true)
  | (.inl (i, s, false), false) =>
    let j := if s then i + 1 else i - 1
    let k := if s then i + 2 else i - 2
    (.inl (if S.wall s j then j else if S.wall s k then k else i, s, false), false)
  | (.inl (i, false, true), false) =>
    if i = 0 ∧ S.membrane = true then (.inr false, false)
    else if S.upper i then (.inl (i, true, true), false)
    else if i = 1 ∧ S.membrane = true then (.inr true, false)
    else (.inl (i, false, true), false)
  | (.inl (i, true, true), false) =>
    if i = 1 ∧ S.membrane = true then (.inr true, false)
    else if S.lower i then (.inl (i, false, true), false)
    else if i = 0 ∧ S.membrane = true then (.inr false, false)
    else (.inl (i, true, true), false)
  | (.inr b, true) => (.inr (!b), true)
  | (.inr false, false) =>
    if S.upper 0 then (.inl (0, true, true), false)
    else if S.lower 0 then (.inl (0, false, true), false) else (.inr false, false)
  | (.inr true, false) =>
    if S.lower 1 then (.inl (1, false, true), false)
    else if S.upper 1 then (.inl (1, true, true), false) else (.inr true, false)

/-- Arc ends at walls that are there lie at points that are there, and turn to such walls. -/
theorem pointOf_turnOf (h : S.IsValid) (x : ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool)
    (hx : S.HasArc x.1) : S.HasPoint (pointOf x) ∧ S.HasArc (S.turnOf x).1 := by
  obtain ⟨L, U, M⟩ := S
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨⟨i, s, t⟩ | b, e⟩ := x
  · have hi : L i = true ∨ U i = true := by cases s <;> simp_all [HasArc, wall]
    cases e <;> cases t <;> cases s <;>
      simp only [pointOf, turnOf, HasPoint, HasArc] at hx ⊢ <;>
      (constructor <;> first
        | exact hx
        | exact hi
        | exact ⟨i, hx⟩
        | (split_ifs <;> simp_all [wall]))
  · cases e <;> cases b <;> simp only [pointOf, turnOf, HasPoint, HasArc] at hx ⊢ <;>
      (constructor <;> first
        | exact hx
        | (simp_all; done)
        | (split_ifs <;> simp_all [wall]))

/-- A number for every arc end. -/
def code : ((Fin 3 × Bool × Bool) ⊕ Bool) × Bool → ℕ
  | (.inl (i, s, t), b) => 2 * (i.val + 3 * s.toNat + 6 * t.toNat) + b.toNat
  | (.inr c, b) => 2 * (12 + c.toNat) + b.toNat

/-- Different arc ends have different numbers. -/
theorem code_injective : Function.Injective code := by
  rintro ⟨⟨i, s, t⟩ | c, a⟩ ⟨⟨j, s', t'⟩ | c', b⟩ h <;>
    simp only [code] at h <;>
    (try have := i.isLt) <;> (try have := j.isLt) <;>
    cases a <;> cases b <;> (try cases s) <;> (try cases t) <;> (try cases s') <;>
    (try cases t') <;> (try cases c) <;> (try cases c') <;>
    simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
    first
      | (exfalso; omega)
      | rfl
      | exact congrArg (fun k => (Sum.inl (k, _), _)) (Fin.ext (by omega))

/-- The chart at a point of the middle plane. -/
def chart (h : S.IsValid) :
    LinkChart {x // S.HasPoint x} {a // S.HasArc a} where
  node x := ⟨pointOf (x.1.1, x.2), (S.pointOf_turnOf h (x.1.1, x.2) x.1.2).1⟩
  turn x := (⟨(S.turnOf (x.1.1, x.2)).1, (S.pointOf_turnOf h (x.1.1, x.2) x.1.2).2⟩,
    (S.turnOf (x.1.1, x.2)).2)

end MiddleShape

/-- The laws of a chart that give compatibility. -/
def ChartLaws {N A : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    (C : LinkChart N A) : Prop :=
  C.IsSound ∧ Function.Surjective C.node ∧
    Nat.card C.Region + Fintype.card N = Fintype.card A + 2

/-- A number for every arc end of a star. -/
def planeCode {n : ℕ} (x : (Fin n × Bool) × Bool) : ℕ :=
  4 * x.1.1.val + 2 * x.1.2.toNat + x.2.toNat

/-- Different arc ends of a star have different numbers. -/
theorem planeCode_injective {n : ℕ} : Function.Injective (planeCode (n := n)) := by
  rintro ⟨⟨i, s⟩, b⟩ ⟨⟨j, t⟩, c⟩ h
  simp only [planeCode] at h
  cases s <;> cases t <;> cases b <;> cases c <;>
    simp only [Bool.toNat_true, Bool.toNat_false] at h <;>
    first
      | (exfalso; omega)
      | exact congrArg (fun k => ((k, _), _)) (Fin.ext (by omega))

/-- At a point of a bounding plane: a star, with one region. -/
theorem planeChart_laws :
    (IsBoundaryLink (planeChart 2).graph ∧ ChartLaws (planeChart 2)) ∧
      IsBoundaryLink (planeChart 3).graph ∧ ChartLaws (planeChart 3) :=
  have s2 : (planeChart 2).IsSound := by decide +kernel
  have n2 : ∀ n, ∃ x, (planeChart 2).node x = n := by decide +kernel
  have s3 : (planeChart 3).IsSound := by decide +kernel
  have n3 : ∀ n, ∃ x, (planeChart 3).node x = n := by decide +kernel
  ⟨⟨isBoundaryLink_of_check _ 5 (.inl ()) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), s2, n2,
      LinkChart.RegionCheck.count (planeChart 2) (code := planeCode) (k := 8) planeCode_injective
        (by decide +kernel)⟩,
    isBoundaryLink_of_check _ 7 (.inl ()) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel), s3, n3,
      LinkChart.RegionCheck.count (planeChart 3) (code := planeCode) (k := 12) planeCode_injective
        (by decide +kernel)⟩

namespace MiddleShape

/-- The first segment that is there. -/
def first (S : MiddleShape) : Fin 3 :=
  if S.lower 0 || S.upper 0 then 0 else if S.lower 1 || S.upper 1 then 1 else 2

/-- The first segment that is there is there. -/
theorem first_spec (S : MiddleShape) (h : S.IsValid) :
    S.HasPoint (.inl (.inr (.inl S.first))) := by
  obtain ⟨i, hi⟩ := h.2.1
  fin_cases i <;> simp only [first, HasPoint] <;> split_ifs <;> simp_all

/-- Where three arc ends meet: at a tip with all three walls, or at one of the segments `0`, `1`
with both walls and the membrane. -/
def ThreeAt (S : MiddleShape) : GluedPoint (Fin 3) ⊕ Unit → Bool
  | .inl (.inl s) => decide (∀ i, S.wall s i = true)
  | .inl (.inr (.inl i)) => S.membrane && decide (i ≠ 2) && S.lower i && S.upper i
  | _ => false

/-- What is decided about the chart at a point of the middle plane. -/
def ShapeCheck (S : MiddleShape) : Prop :=
  ∀ h : S.IsValid, (∀ n, ∃ x, (S.chart h).node x = n) ∧
    (S.chart h).RegionCheck (fun x => code (x.1.1, x.2)) 10 ∧
    (S.chart h).InteriorCheck ⟨_, S.first_spec h⟩ 10 ∧
    ∀ x, (S.chart h).turn ((S.chart h).turn x) ≠ x → S.ThreeAt (pointOf (x.1.1, x.2)) = true

instance (S : MiddleShape) : Decidable S.ShapeCheck :=
  inferInstanceAs (Decidable (∀ h : S.IsValid, (∀ n, ∃ x, (S.chart h).node x = n) ∧
    (S.chart h).RegionCheck _ _ ∧ (S.chart h).InteriorCheck _ _ ∧ _))

/-- The shapes without membrane pass. -/
theorem shapeCheck_false (l0 l1 l2 u0 u1 u2 : Bool) :
    ShapeCheck ⟨![l0, l1, l2], ![u0, u1, u2], false⟩ := by
  cases l0 <;> cases l1 <;> cases l2 <;> cases u0 <;> cases u1 <;> cases u2 <;>
    decide +kernel

/-- The shapes at a corner without a segment outside the membrane pass. -/
theorem shapeCheck_two (l0 l1 u0 u1 u2 : Bool) :
    ShapeCheck ⟨![l0, l1, false], ![u0, u1, u2], true⟩ := by
  cases l0 <;> cases l1 <;> cases u0 <;> cases u1 <;> cases u2 <;> decide +kernel

/-- The shapes at a corner with a segment outside the membrane and both walls below pass. -/
theorem shapeCheck_three (l1 u0 u1 u2 : Bool) :
    ShapeCheck ⟨![true, l1, true], ![u0, u1, u2], true⟩ := by
  cases l1 <;> cases u0 <;> cases u1 <;> cases u2 <;> decide +kernel

/-- The other shapes at a corner with a segment outside the membrane pass. -/
theorem shapeCheck_other (l1 u0 u1 u2 : Bool) :
    ShapeCheck ⟨![false, l1, true], ![u0, u1, u2], true⟩ := by
  cases l1 <;> cases u0 <;> cases u1 <;> cases u2 <;> decide +kernel

/-- The shapes pass. -/
theorem shapeCheck (S : MiddleShape) : S.ShapeCheck := by
  have hall : ∀ l0 l1 l2 u0 u1 u2 m, ShapeCheck ⟨![l0, l1, l2], ![u0, u1, u2], m⟩ := by
    intro l0 l1 l2 u0 u1 u2 m
    cases m
    · exact shapeCheck_false _ _ _ _ _ _
    cases l2
    · exact shapeCheck_two _ _ _ _ _
    cases l0
    · exact shapeCheck_other _ _ _ _
    · exact shapeCheck_three _ _ _ _
  obtain ⟨L, U, m⟩ := S
  have hL : L = ![L 0, L 1, L 2] := by funext i; fin_cases i <;> rfl
  have hU : U = ![U 0, U 1, U 2] := by funext i; fin_cases i <;> rfl
  rw [hL, hU]
  exact hall _ _ _ _ _ _ _

/-- The points with three arc ends. -/
theorem threeAt_of_card (S : MiddleShape) (h : S.IsValid)
    (x : {a // S.HasArc a} × Bool) (hx : ((S.chart h).endsWith x).card = 3) :
    S.ThreeAt (pointOf (x.1.1, x.2)) = true := by
  obtain ⟨-, -, ⟨h1, -⟩, h5⟩ := S.shapeCheck h
  refine h5 x fun e => ?_
  rw [(h1 x).2.1, e, Finset.pair_comm, Finset.insert_eq_of_mem (by simp)] at hx
  exact absurd (hx.symm.trans_le Finset.card_le_two) (by decide)

/-- At a point of the middle plane: an interior link, with the regions of a drawn graph. -/
theorem chart_laws (S : MiddleShape) (h : S.IsValid) :
    IsInteriorLink (S.chart h).graph ∧ ChartLaws (S.chart h) := by
  obtain ⟨h2, h3, h4, -⟩ := S.shapeCheck h
  refine ⟨LinkChart.InteriorCheck.isInteriorLink _ h2 h4, h4.1, h2,
    LinkChart.RegionCheck.count _ (fun x y e => ?_) h3⟩
  have := code_injective e
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (Subtype.ext this.1) this.2

end MiddleShape

end GlFoam
