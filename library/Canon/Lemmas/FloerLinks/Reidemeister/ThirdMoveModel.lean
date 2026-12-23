/-
The standard third move as a model of positive third moves.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Models
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Numbering
import Canon.Lemmas.FloerLinks.Reidemeister.StandardArcs
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveDiagrams

/-!
# The standard third move as a model

The two sides of the standard braid-like third move keep the ends and the layers of their three
arcs, have three positive crossings and pass them in opposite orders along each arc.  So maps
whatever lies outside make them a model of positive third moves.

* `FloerLinks.ThirdMove.touchesRimAtEnds_side`: they reach the rim at the ends of the arcs.
* `FloerLinks.ThirdMove.isStepShape_side`: they differ as the sides of a positive move.
* `FloerLinks.ThirdMove.exists_triangleModel_of_localMaps`: the model.
-/

open GlFoam GlFoam.Witness FoamCat

namespace FloerLinks.ThirdMove

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open MovePlacement

attribute [local instance 5000] QuickDecide.forallFin QuickDecide.existsFin QuickDecide.forallBool

/-- A segment of a side, by its number. -/
abbrev Segment (l : Bool) : Type := Fin (Lattice.segments (places l) (others l)).length

/-- The ends of a segment of a side. -/
abbrev sideSeg {l : Bool} (e : Segment l) : (ℤ × ℤ) × ℤ × ℤ :=
  Lattice.seg (places l) (others l) e

/-- The segment with which a side goes on after a segment. -/
def next {l : Bool} (e : Segment l) : Segment l :=
  Fin.ofNat _ <| List.getD
    (bif l then [28, 21, 22, 29, 30, 25, 7, 8, 23, 10, 11, 24, 13, 14, 26, 16, 17, 27, 0, 1, 3, 4,
        9, 12, 15, 39, 34, 31, 2, 5, 6, 32, 33, 20, 35, 36, 37, 38, 19, 40, 41, 42, 43, 18]
      else [22, 29, 30, 25, 24, 23, 7, 8, 21, 10, 11, 28, 13, 14, 26, 16, 17, 27, 6, 9, 1, 2, 5,
        12, 15, 39, 34, 31, 0, 3, 4, 32, 33, 20, 35, 36, 37, 38, 19, 40, 41, 42, 43, 18]) e 0

/-- It starts where the segment ends. -/
theorem sideSeg_next : ∀ {l : Bool} (e : Segment l), (sideSeg (next e)).1 = (sideSeg e).2 := by
  decide +kernel

/-- It is the only one. -/
theorem eq_next {l : Bool} {e f : Segment l} (h : (sideSeg f).1 = (sideSeg e).2) : f = next e :=
  (isPicture_side l).tail_injective _ _ (h.trans (sideSeg_next e).symm)

/-- Every segment follows just one. -/
theorem exists_eq_next {l : Bool} (f : Segment l) :
    ∃ e, f = next e ∧ ∀ e', (sideSeg e').2 = (sideSeg f).1 → e' = e := by
  obtain ⟨e, he⟩ := (isPicture_side l).exists_prev f
  exact ⟨e, eq_next he.symm, fun e' h => (isPicture_side l).head_injective _ _ (h.trans he.symm)⟩

/-- The diagonal of a crossing of a side, from the lower left (`true`) or right. -/
abbrev diagonal (l : Bool) (c : Fin (places l).length) (b : Bool) : Segment l :=
  Lattice.strandIndex (places l) (others l) (c, b)

/-- The segments of a side reach the rim of the disc only where segments outside go on. -/
theorem touchesRimAtEnds_side (l : Bool) : TouchesRimAtEnds (side l) disc := by
  have key : ∀ (l : Bool) (e : Segment l),
      ((sideSeg e).2.1 - 4) ^ 2 + ((sideSeg e).2.2 - 12) ^ 2 < 169 ∨
        ¬Inside (sideSeg e) ∨ ¬Inside (sideSeg (next e)) := by
    decide +kernel
  have meets : ∀ e : Segment l, (side l).head e ∈ interior disc ∨
      ¬InDisc (side l) disc e ∨ ¬InDisc (side l) disc (next e) := fun e => by
    rw [inDisc_iff, inDisc_iff]
    exact (key l e).imp_left intPoint_mem_interior
  intro f hf
  obtain ⟨e, rfl, -⟩ := exists_eq_next f
  have h : (side l).tail (next e) = (side l).head e := congrArg intPoint (sideSeg_next e)
  exact ⟨h ▸ (meets e).imp_right fun h' => ⟨e, h'.resolve_right (not_not.2 hf), rfl⟩,
    (meets (next e)).imp_right fun h' =>
      ⟨_, h'.resolve_left (not_not.2 hf), congrArg intPoint (sideSeg_next _)⟩⟩

/-- The segment `f` is reached from `e` in at most `n` steps inside the disc. -/
def Reaches (l : Bool) : ℕ → Segment l → Segment l → Prop
  | 0, e, f => e = f
  | n + 1, e, f => e = f ∨
      Inside (sideSeg e) ∧ Inside (sideSeg (next e)) ∧ Reaches l n (next e) f

instance decidableReaches (l : Bool) : ∀ n e f, Decidable (Reaches l n e f)
  | 0, _, _ => by unfold Reaches; infer_instance
  | n + 1, e, f => by
    unfold Reaches
    haveI : Decidable (Reaches l n (next e) f) := decidableReaches l n _ f
    infer_instance

/-- What is reached comes after. -/
theorem precedes_of_reaches {l : Bool} : ∀ {n} {e f}, Reaches l n e f →
    Precedes (side l) disc e f
  | 0, _, _, h => h ▸ .refl
  | _ + 1, _, _, h => by
    obtain rfl | ⟨he, hg, h⟩ := h
    · exact .refl
    · exact .head ⟨(inDisc_iff _).2 he, (inDisc_iff _).2 hg, congrArg intPoint (sideSeg_next _)⟩
        (precedes_of_reaches h)

/-- An arc enters the disc where the last segment outside ends. -/
theorem isEntry_next {l : Bool} (e : Segment l) : IsEntry (side l) disc (next e) ↔
    Inside (sideSeg (next e)) ∧ ¬Inside (sideSeg e) := by
  rw [IsEntry, inDisc_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h e' he => ?_⟩
  · exact mt (inDisc_iff e).2 (h e (congrArg intPoint (sideSeg_next e)).symm)
  · have := (isPicture_side l).head_injective _ _ ((intPoint_injective he).trans (sideSeg_next e))
    exact this ▸ mt (inDisc_iff e).1 h

/-- An arc leaves the disc where its first segment outside starts. -/
theorem isExit_iff {l : Bool} (e : Segment l) :
    IsExit (side l) disc e ↔ Inside (sideSeg e) ∧ ¬Inside (sideSeg (next e)) := by
  rw [IsExit, inDisc_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h f hf => ?_⟩
  · exact mt (inDisc_iff _).2 (h _ (congrArg intPoint (sideSeg_next e)))
  · exact eq_next (intPoint_injective hf) ▸ mt (inDisc_iff _).1 h

/-- The first segment of an arc in the disc, by its number. -/
def arcEntry (l : Bool) (i : Fin 3) : Segment l :=
  ⟨18 + i, by have := i.isLt; cases l <;> simp [places, others, Lattice.segments,
    Lattice.diagonals, smoothed, links] <;> omega⟩

/-- The last segment of an arc in the disc, by its number. -/
def arcExit (l : Bool) (i : Fin 3) : Segment l :=
  ⟨27 - i, by cases l <;> simp [places, others, Lattice.segments,
    Lattice.diagonals, smoothed, links] <;> omega⟩

/-- The arcs go from their first segments to their last. -/
theorem precedes_arc (l : Bool) (i : Fin 3) :
    Precedes (side l) disc (arcEntry l i) (arcExit l i) := by
  have key : ∀ l i, Reaches l 20 (arcEntry l i) (arcExit l i) := by decide +kernel
  exact precedes_of_reaches (key l i)

/-- The points that a side joins. -/
theorem joins_side_iff (l : Bool) (p q : ℝ × ℝ) :
    Joins (side l) disc p q ↔
      ∃ i, (side l).tail (arcEntry l i) = p ∧ (side l).head (arcExit l i) = q := by
  have key : ∀ l : Bool,
      (∀ x : Segment l, Inside (sideSeg (next x)) ∧ ¬Inside (sideSeg x) ↔
          ∃ i, next x = arcEntry l i) ∧
      (∀ x : Segment l, Inside (sideSeg x) ∧ ¬Inside (sideSeg (next x)) ↔ ∃ i, x = arcExit l i) ∧
      ∀ i : Fin 3, arcOf l (arcEntry l i) = i ∧ arcOf l (arcExit l i) = i := by
    decide +kernel
  obtain ⟨hentry, hexit, hnum⟩ := key l
  refine joins_iff_of_arcs (D := side l) (U := disc) (arcEntry l) (arcExit l)
    (fun e => (⟨arcOf l e % 3, by omega⟩ : Fin 3))
    (fun x => ?_) (fun x => (isExit_iff x).trans (hexit x)) (precedes_arc l) (fun i => ?_)
    (fun x y hx hy h => ?_) p q
  · obtain ⟨x, rfl, -⟩ := exists_eq_next x
    exact (isEntry_next x).trans (hentry x)
  · obtain ⟨h₁, h₂⟩ := hnum i
    constructor <;> exact Fin.ext (by simp [h₁, h₂, Nat.mod_eq_of_lt i.isLt])
  · exact Fin.ext (by simp [arcOf_eq_of_sameArc (.tail .refl ⟨hx, hy, .inl h⟩)])

/-- The crossings of the top with the middle, the top with the bottom and the middle with the
bottom arc. -/
def layerCrossing : ∀ l : Bool, Fin 3 → Fin (places l).length
  | true => ![(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]
  | false => ![(2 : Fin 3), (1 : Fin 3), (0 : Fin 3)]

/-- The crossings of a side are layered, each arc passing them in the order given. -/
theorem isLayered_side (l : Bool) :
    IsLayered (side l) disc 0 (layerCrossing l 0) (layerCrossing l 1) (layerCrossing l 2) := by
  have key : ∀ (l : Bool), layerCrossing l 0 ≠ layerCrossing l 1 ∧
      layerCrossing l 0 ≠ layerCrossing l 2 ∧ layerCrossing l 1 ≠ layerCrossing l 2 ∧
        Reaches l 20 (arcEntry l 0) (diagonal l (layerCrossing l 0) true) ∧
        Reaches l 20 (arcEntry l 0) (diagonal l (layerCrossing l 1) true) ∧
        Reaches l 20 (arcEntry l 1) (diagonal l (layerCrossing l 0) false) ∧
        Reaches l 20 (arcEntry l 1) (diagonal l (layerCrossing l 2) true) ∧
        Reaches l 20 (arcEntry l 2) (diagonal l (layerCrossing l 1) false) ∧
        Reaches l 20 (arcEntry l 2) (diagonal l (layerCrossing l 2) false) := by
    intro l
    revert l
    decide +kernel
  obtain ⟨h₁, h₂, h₃, r₁, r₂, r₃, r₄, r₅, r₆⟩ := key l
  have same : ∀ {a b}, Reaches l 20 a b → SameArc (side l) disc a b :=
    fun h => sameArc_of_precedes (precedes_of_reaches h)
  exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, h₁, h₂, h₃,
    (sameArc_symm (same r₁)).trans (same r₂), (sameArc_symm (same r₃)).trans (same r₄),
    (sameArc_symm (same r₅)).trans (same r₆)⟩

/-- Along each arc the crossings come in opposite orders on the two sides. -/
theorem precedes_side :
    Precedes (side true) disc ((side true).overEdge (layerCrossing true 0))
        ((side true).overEdge (layerCrossing true 1)) ∧
      Precedes (side false) disc ((side false).overEdge (layerCrossing false 1))
        ((side false).overEdge (layerCrossing false 0)) ∧
      Precedes (side true) disc ((side true).underEdge (layerCrossing true 0))
        ((side true).overEdge (layerCrossing true 2)) ∧
      Precedes (side false) disc ((side false).overEdge (layerCrossing false 2))
        ((side false).underEdge (layerCrossing false 0)) ∧
      Precedes (side true) disc ((side true).underEdge (layerCrossing true 1))
        ((side true).underEdge (layerCrossing true 2)) ∧
      Precedes (side false) disc ((side false).underEdge (layerCrossing false 2))
        ((side false).underEdge (layerCrossing false 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine precedes_of_reaches (n := 20) ?_ <;> decide +kernel

/-- **The sides differ as those of a positive third move.** -/
theorem isStepShape_side : IsStepShape (side true) (side false) disc 0 := by
  refine ⟨3, 3, 3, .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))), isMoveShape_side _,
    isMoveShape_side _, fun p q => ?_, fun h => absurd h (by norm_num), fun _ => ?_⟩
  · have key : ∀ i : Fin 3,
        (sideSeg (arcEntry true i)).1 = (sideSeg (arcEntry false i)).1 ∧
          (sideSeg (arcExit true i)).2 = (sideSeg (arcExit false i)).2 := by
      decide +kernel
    rw [joins_side_iff, joins_side_iff]
    refine exists_congr fun i => ?_
    rw [show (side true).tail (arcEntry true i) = (side false).tail (arcEntry false i) from
        congrArg intPoint (key i).1,
      show (side true).head (arcExit true i) = (side false).head (arcExit false i) from
        congrArg intPoint (key i).2]
  have start : ∀ (e : Segment true)
      (e' : Segment false) (i : Fin 3),
      Reaches true 20 (arcEntry true i) e → Reaches false 20 (arcEntry false i) e' →
      StartsTogether (side true) (side false) disc e e' := by
    intro e e' i h h'
    have isEntry : ∀ l, IsEntry (side l) disc (arcEntry l i) := fun l => by
      have key : ∀ (l : Bool) (i : Fin 3), ∃ x, next x = arcEntry l i ∧
          Inside (sideSeg (next x)) ∧ ¬Inside (sideSeg x) := by
        decide +kernel
      obtain ⟨x, hx, h⟩ := key l i
      exact hx ▸ (isEntry_next x).2 h
    have tails : ∀ i : Fin 3,
        (sideSeg (arcEntry true i)).1 = (sideSeg (arcEntry false i)).1 := by
      decide +kernel
    exact ⟨_, _, isEntry true, isEntry false, congrArg intPoint (tails i),
      precedes_of_reaches h, precedes_of_reaches h'⟩
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := precedes_side
  refine ⟨_, _, _, _, _, _, isLayered_side true, isLayered_side false,
    start _ _ 0 (by decide +kernel) (by decide +kernel),
    start _ _ 1 (by decide +kernel) (by decide +kernel),
    start _ _ 2 (by decide +kernel) (by decide +kernel), ?_, iff_of_true p₁ p₂,
    iff_of_true p₃ p₄, iff_of_true p₅ p₆⟩
  have det : ∀ c, 0 < crossingDet (side true) c := fun c => by
    simp [crossingDet, det2, intPoint, (isPicture_side true).strand]
  exact ⟨det _, det _, det _⟩

/-- **The first side is a positive triangle.** -/
theorem hasTriangleType_side : HasTriangleType (side true) disc 0 true true true := by
  intro x y z h
  obtain ⟨-, hxy, hxz, hyz, h₁, h₂, h₃⟩ := h
  have a₁ := arcOf_eq_of_sameArc h₁
  have a₂ := arcOf_eq_of_sameArc h₂
  have a₃ := arcOf_eq_of_sameArc h₃
  have key : ∀ x y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      arcOf true (diagonal true x true) = arcOf true (diagonal true y true) ∧
      arcOf true (diagonal true x false) = arcOf true (diagonal true z true) ∧
      arcOf true (diagonal true y false) = arcOf true (diagonal true z false) →
      x = (0 : Fin 3) ∧ y = (1 : Fin 3) := by
    decide +kernel
  obtain ⟨rfl, rfl⟩ := key x y z ⟨hxy, hxz, hyz, a₁, a₂, a₃⟩
  exact ⟨⟨iff_of_true (isPositive_side _ _) rfl, iff_of_true (isPositive_side _ _) rfl,
    iff_of_true (isPositive_side _ _) rfl⟩, precedes_side.1⟩

/-- **Maps whatever lies outside make the standard third move a model.** -/
theorem exists_triangleModel_of_localMaps {N : ℕ}
    (h : HasLocalMaps N (side true) (side false) disc) :
    ∃ S S' c r, IsMoveModel N S S' c r ∧ IsMoveShape S (roundDisc c r) 0 3 3 ∧
      HasTriangleType S (roundDisc c r) 0 true true true :=
  ⟨side true, side false, (4, 12), 13,
    ⟨by norm_num, agreeOutside_side, crossingsApart_side _, crossingsApart_side _,
      touchesRimAtEnds_side _, touchesRimAtEnds_side _, isStepShape_side, h⟩,
    isMoveShape_side _, hasTriangleType_side⟩

end FloerLinks.ThirdMove
