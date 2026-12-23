/-
The crossing of the two standing strands of the standard third move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveModel

/-!
# The standing strands of the standard third move

The three strands of the standard third move lie in layers, the same at the rim on both sides.  If
the top one moves, it passes the crossing of the two others: the upper of them meets it after this
crossing on one side and before it on the other.

## Main definitions and results

* `FloerLinks.StagedLoops.standingCrossing`: that crossing, among the three of a side.
* `FloerLinks.StagedLoops.lieInSameLayers_side`: the layers.
* `FloerLinks.StagedLoops.isInternalCrossing_side`: the top strand makes the other crossings.
* `FloerLinks.StagedLoops.meetsLater_side`: the side on which it is met later.
-/

open GlFoam GlFoam.Witness FoamCat FloerLinks.ThirdMove

namespace FloerLinks.StagedLoops

/-- The number of the crossing of the standing strands on the side `l`, the moving strand on top
exactly if `top`. -/
def standingCrossing (top l : Bool) : Fin 3 :=
  if top = l then 2 else 0

attribute [local instance 5000] QuickDecide.forallFin QuickDecide.existsFin QuickDecide.forallBool

/-- The segment is in the disc and ends at the point. -/
private def EndsAt {l : Bool} (e : Segment l) (p : ℝ × ℝ) : Prop :=
  InDisc (side l) disc e ∧ ((side l).tail e = p ∨ (side l).head e = p)

/-- Segments in the disc with a common end lie on one arc. -/
private theorem EndsAt.arcOf_eq {l : Bool} {e f : Segment l} {p : ℝ × ℝ} (he : EndsAt e p)
    (hf : EndsAt f p) : arcOf l e = arcOf l f := by
  obtain ⟨he, h⟩ := he
  obtain ⟨hf, h'⟩ := hf
  obtain h | h := h <;> obtain h' | h' := h' <;> have h := h.trans h'.symm
  · exact congrArg _ ((isPicture_side l).tail_injective _ _ (intPoint_injective h))
  · exact arcOf_eq_of_sameArc (.single ⟨he, hf, .inr h⟩)
  · exact arcOf_eq_of_sameArc (.single ⟨he, hf, .inl h.symm⟩)
  · exact congrArg _ ((isPicture_side l).head_injective _ _ (intPoint_injective h))

/-- Minus the number of the arc of a side through a point. -/
private noncomputable def height (l : Bool) (p : ℝ × ℝ) : ℤ :=
  open scoped Classical in if h : ∃ e : Segment l, EndsAt e p then -arcOf l h.choose else 0

private theorem EndsAt.height_eq {l : Bool} {e : Segment l} {p : ℝ × ℝ} (he : EndsAt e p) :
    height l p = -arcOf l e := by
  rw [height, dif_pos ⟨e, he⟩,
    (Exists.choose_spec (p := fun e : Segment l => EndsAt e p) ⟨e, he⟩).arcOf_eq he]

/-- **The strands lie in layers**, the same at the rim on both sides. -/
theorem lieInSameLayers_side : LieInSameLayers (side true) (side false) disc := by
  have layered : ∀ l, LiesInLayers (side l) disc (height l) := by
    intro l
    have key : ∀ (l : Bool) (c : Fin (places l).length),
        arcOf l (diagonal l c true) < arcOf l (diagonal l c false) := by
      decide +kernel
    refine ⟨fun e he => ?_, fun c _ => ?_⟩
    · rw [EndsAt.height_eq ⟨he, .inl rfl⟩, EndsAt.height_eq ⟨he, .inr rfl⟩]
    · obtain ⟨h, h'⟩ := (fitsDisc_side l).2.2.2 c (Nat.zero_le _)
      rw [EndsAt.height_eq ⟨h, .inl rfl⟩, EndsAt.height_eq ⟨h', .inl rfl⟩]
      exact neg_lt_neg (Int.ofNat_lt.2 (key l c))
  refine ⟨_, _, layered true, layered false, fun p hp => ?_⟩
  have key : ∀ (l : Bool) (e : Segment l), Inside (sideSeg e) →
      (169 ≤ ((sideSeg e).1.1 - 4) ^ 2 + ((sideSeg e).1.2 - 12) ^ 2 → ∃ i, e = arcEntry l i) ∧
      (169 ≤ ((sideSeg e).2.1 - 4) ^ 2 + ((sideSeg e).2.2 - 12) ^ 2 → ∃ i, e = arcExit l i) := by
    decide +kernel
  have ends : ∀ (l : Bool) (i : Fin 3),
      ((sideSeg (arcEntry l i)).1 = (sideSeg (arcEntry (!l) i)).1 ∧
        (sideSeg (arcExit l i)).2 = (sideSeg (arcExit (!l) i)).2) ∧
      (Inside (sideSeg (arcEntry l i)) ∧ Inside (sideSeg (arcExit l i))) ∧
        arcOf l (arcEntry l i) = i ∧ arcOf l (arcExit l i) = i := by
    decide +kernel
  have same : ∀ (l : Bool) (e : Segment l), EndsAt e p → height l p = height (!l) p := by
    intro l e he
    have out : ∀ z, intPoint z = p → 169 ≤ (z.1 - 4) ^ 2 + (z.2 - 12) ^ 2 := fun z hz =>
      not_lt.1 fun h => hp (hz ▸ intPoint_mem_interior h)
    have hk := key l e ((inDisc_iff e).1 he.1)
    rw [he.height_eq]
    obtain h | h := he.2
    · obtain ⟨i, rfl⟩ := hk.1 (out _ h)
      rw [EndsAt.height_eq (e := arcEntry (!l) i) ⟨(inDisc_iff _).2 (ends (!l) i).2.1.1,
        .inl ((congrArg intPoint (ends l i).1.1).symm.trans h)⟩, (ends l i).2.2.1,
        (ends (!l) i).2.2.1]
    · obtain ⟨i, rfl⟩ := hk.2 (out _ h)
      rw [EndsAt.height_eq (e := arcExit (!l) i) ⟨(inDisc_iff _).2 (ends (!l) i).2.1.2,
        .inr ((congrArg intPoint (ends l i).1.2).symm.trans h)⟩, (ends l i).2.2.2,
        (ends (!l) i).2.2.2]
  by_cases h : ∃ e : Segment true, EndsAt e p
  · exact same true _ h.choose_spec
  by_cases h' : ∃ e : Segment false, EndsAt e p
  · exact (same false _ h'.choose_spec).symm
  · rw [height, height, dif_neg h, dif_neg h']

/-- The top strand runs from the lower left above the two others. -/
theorem isInternalCrossing_side {l : Bool} {c : Fin (side l).numCrossings}
    (hc : (c : ℕ) = standingCrossing true l) : IsInternalCrossing (side l) disc c := by
  obtain ⟨-, -, -, -, h₁, -, -⟩ := isLayered_side l
  have left : ∀ b, (side l).leftStrand b = (side l).overEdge b := fun b =>
    if_pos (isPositive_side l b)
  have key : ∀ (l : Bool) (b c : Fin (places l).length), (c : ℕ) = standingCrossing true l →
      b ≠ c → b = layerCrossing l 1 ∨ b = layerCrossing l 0 := by
    decide +kernel
  refine ⟨((fitsDisc_side l).2.2.2 c (Nat.zero_le _)).1, fun b b' _ _ hb hb' =>
    ⟨?_, iff_of_true (isPositive_side l b) (isPositive_side l b')⟩⟩
  rw [left, left]
  rcases key l b c hc hb with rfl | rfl <;> rcases key l b' c hc hb' with rfl | rfl
  exacts [.refl, MovePlacement.sameArc_symm h₁, h₁, .refl]

/-- **The upper standing strand meets the top one after the standing crossing** on one side of
the move. -/
theorem meetsLater_side {l : Bool} {c : Fin (side l).numCrossings}
    (hc : (c : ℕ) = standingCrossing true l) : MeetsLater (side l) disc c ↔ l = false := by
  have key : ∀ (l : Bool) (x : Segment l), Inside (sideSeg x) → Inside (sideSeg (next x)) →
      8 * (sideSeg x).1.2 + (sideSeg x).1.1 <
        8 * (sideSeg (next x)).1.2 + (sideSeg (next x)).1.1 ∧ arcOf l x = arcOf l (next x) := by
    decide +kernel
  have later : ∀ {x y : Segment l}, LeadsOn (side l) disc x y →
      8 * (sideSeg x).1.2 + (sideSeg x).1.1 < 8 * (sideSeg y).1.2 + (sideSeg y).1.1 ∧
        arcOf l x = arcOf l y := by
    intro x y h
    induction h with
    | single h =>
      obtain rfl := eq_next (intPoint_injective h.2.2)
      exact key l x ((inDisc_iff _).1 h.1) ((inDisc_iff _).1 h.2.1)
    | tail _ h ih =>
      obtain rfl := eq_next (intPoint_injective h.2.2)
      have h := key l _ ((inDisc_iff _).1 h.1) ((inDisc_iff _).1 h.2.1)
      exact ⟨ih.1.trans h.1, ih.2.trans h.2⟩
  cases l
  · refine iff_of_true ?_ rfl
    have some : ∀ c : Fin (places false).length, (c : ℕ) = standingCrossing true false →
        ∃ b s, diagonal false b s ≠ diagonal false c true ∧
          Reaches false 20 (diagonal false c true) (diagonal false b s) := by
      decide +kernel
    obtain ⟨b, s, hne, hr⟩ := some c hc
    have h := (Relation.reflTransGen_iff_eq_or_transGen.1 (precedes_of_reaches hr)).resolve_left hne
    cases s
    exacts [⟨b, .inr h⟩, ⟨b, .inl h⟩]
  · refine iff_of_false ?_ Bool.noConfusion
    have none : ∀ (s : Bool) (c b : Fin (places true).length),
        (c : ℕ) = standingCrossing true true →
        ¬(8 * (sideSeg (diagonal true c true)).1.2 + (sideSeg (diagonal true c true)).1.1 <
            8 * (sideSeg (diagonal true b s)).1.2 + (sideSeg (diagonal true b s)).1.1 ∧
          arcOf true (diagonal true c true) = arcOf true (diagonal true b s)) := by
      decide +kernel
    rintro ⟨b, h | h⟩
    exacts [none true c b hc (later h), none false c b hc (later h)]

end FloerLinks.StagedLoops
