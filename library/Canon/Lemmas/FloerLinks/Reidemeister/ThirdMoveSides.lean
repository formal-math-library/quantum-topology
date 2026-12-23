/-
Diagrams that are one side of a standard third move inside the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveWebs
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelTop

/-!
# The two sides inside the disc

A side of the standard third move has in the disc the segments of the five crossings with two of
them smoothed.  So in any diagram that is a side inside the disc the three crossings come after
the outer ones, and a choice at them leaves in the disc the segments of a web of the local model.
Around any such diagram the five crossings fit.

* `FloerLinks.ThirdMove.agreeOutside_ambient`: each side agrees with the five crossings outside.
* `FloerLinks.ThirdMove.splitSide`: the crossings, outer and inner.
* `FloerLinks.ThirdMove.innerSegments_side`: the segments inside of the resolutions.
* `FloerLinks.ThirdMove.exists_placed`: the five crossings in the place of a side.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- **A side agrees with the five crossings outside the disc.** -/
theorem agreeOutside_ambient (l : Bool) : AgreeOutside (side l) ambient disc 0 := by
  refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, nonempty_interior_disc,
    fun _ => rfl, fun _ => rfl, fitsDisc_side l, fitsDisc_ambient, ?_,
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have key : ∀ l : Bool, (∀ e : Fin (Lattice.segments (places l) (others l)).length,
        ¬Inside (Lattice.seg (places l) (others l) e) →
        ∃ f, ¬Inside (Lattice.seg allPlaces links f) ∧
          Lattice.seg allPlaces links f = Lattice.seg (places l) (others l) e) ∧
      ∀ e : Fin (Lattice.segments allPlaces links).length,
        ¬Inside (Lattice.seg allPlaces links e) →
        ∃ f, ¬Inside (Lattice.seg (places l) (others l) f) ∧
          Lattice.seg (places l) (others l) f = Lattice.seg allPlaces links e := by
    decide +kernel
  obtain ⟨h₁, h₂⟩ := key l
  ext x
  constructor <;> rintro ⟨e, he, rfl⟩
  · obtain ⟨f, hf, hfe⟩ := h₁ e fun h => he ((inDisc_iff e).2 h)
    exact ⟨f, fun h => hf ((inDisc_iff f).1 h),
      (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩
  · obtain ⟨f, hf, hfe⟩ := h₂ e fun h => he ((inDisc_iff e).2 h)
    exact ⟨f, fun h => hf ((inDisc_iff f).1 h),
      (congrArg (fun s => (intPoint s.1, intPoint s.2)) hfe).symm⟩

/-- A side has three places. -/
theorem length_places : ∀ l, (places l).length = 3 := by
  decide

/-- A crossing of a side by its number. -/
def sideCrossing (l : Bool) (i : Fin 3) : Fin (places l).length :=
  ⟨i, (length_places l).symm ▸ i.isLt⟩

/-- The places of a side are those of a cube. -/
theorem get_sideCrossing (l : Bool) (i : Fin 3) :
    (places l).get (sideCrossing l i) = origin (braidThree l i) := by
  cases l <;> fin_cases i <;> rfl

variable {l : Bool} {E : DrawnDiagram} {m : ℕ} (hs : SameInside (side l) E disc 0 m)

include hs in
/-- There are three crossings more. -/
theorem numCrossings_side : E.numCrossings = m + 3 := by
  have h : (places l).length + m = E.numCrossings + 0 := hs.2.1
  rw [length_places] at h
  omega

/-- **The crossings**: the outer ones, then the three. -/
def splitSide : Fin m ⊕ Fin 3 ≃ Fin E.numCrossings :=
  finSumFinEquiv.trans (finCongr (numCrossings_side hs).symm)

/-- The crossings are numbered outer first. -/
theorem val_splitSide (x : Fin m ⊕ Fin 3) : (splitSide hs x : ℕ) = finSumFinEquiv x :=
  rfl

/-- The number of an inner crossing. -/
theorem val_splitSide_inr (i : Fin 3) : (splitSide hs (.inr i) : ℕ) = m + i :=
  rfl

/-- The inner crossings are positive with the standard ladders. -/
theorem node_side (i : Fin 3) :
    (∀ k, E.node (splitSide hs (.inr i)) k =
        intPoint (Lattice.innerNode (origin (braidThree l i)) k)) ∧
      E.IsPositive (splitSide hs (.inr i)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs.2.2 (sideCrossing l i) (splitSide hs (.inr i)) (Nat.zero_le _)
    (by simp [sideCrossing, val_splitSide_inr]; omega)
  obtain ⟨hn, hp⟩ := node_congr h₁ h₂ h₃ h₄
  refine ⟨fun k => ?_, hp.1 (isPositive_side l _)⟩
  rw [← congrFun hn k, Lattice.node_diagram, get_sideCrossing]

/-- The choices inside of a state of the split. -/
theorem innerState_splitSide (hu : E.IsUncoloured) (o : Fin m → Fin 2) (v : Fin 3 → Fin 2)
    (i : ℕ) : innerState E m (splitState hu (splitSide hs) (o, v)) i =
      if h : i < 3 then (v ⟨i, h⟩ : ℕ) else 0 := by
  have hn := numCrossings_side hs
  unfold innerState
  by_cases h : i < 3
  · rw [dif_pos (show m + i < E.numCrossings by omega), dif_pos h]
    exact (congrArg (fun c => (splitState hu (splitSide hs) (o, v) c : ℕ))
      (Fin.ext rfl : _ = splitSide hs (.inr ⟨i, h⟩))).trans (val_splitState _ _ _ _)
  · rw [dif_neg (by omega), dif_neg h]

/-- **The segments inside of a resolution of a side** are those of a web of the model. -/
theorem innerSegments_side (hf : FitsDisc E disc m) (hu : E.IsUncoloured) (o : Fin m → Fin 2)
    (x : BraidCorner) :
    innerSegments disc (E.resolution (splitState hu (splitSide hs) (o, x.mask))) =
      {s | ∃ y, innerThickness (stateWeb (cornerState l x)) y ≠ 0 ∧
        s = (intPoint (innerTail y), intPoint (innerHead y),
          innerThickness (stateWeb (cornerState l x)) y)} := by
  have hs₀ : SameInside (side l) (side l) disc 0 0 := sameInside_refl _ _ _
  have hu₀ : (side l).IsUncoloured := fun _ => rfl
  set r₀ := splitState hu₀ (splitSide hs₀) (Fin.elim0, x.mask)
  rw [← innerSegments_resolution_congr convex_disc nonempty_interior_disc hu₀ hu hs
    (fitsDisc_side l) hf r₀ _ fun i => by rw [innerState_splitSide, innerState_splitSide]]
  have ladder : ∀ (l : Bool) (x : BraidCorner) (i : Fin 3) (k : Fin 8),
      innerThickness (stateWeb (cornerState l x)) (.inl (braidThree l i, k)) =
        ladderLabel 1 1 (x.mask i) k := by
    decide +kernel
  have plain : ∀ (l : Bool) (e : Fin (Lattice.segments (places l) (others l)).length),
      Inside (Lattice.seg (places l) (others l) e) →
      (∀ c, Lattice.strandIndex (places l) (others l) c ≠ e) →
      ∃ y, (innerTail y, innerHead y) = Lattice.seg (places l) (others l) e ∧
        ∀ x, innerThickness (stateWeb (cornerState l x)) y = 1 := by
    decide +kernel
  have back : ∀ (l : Bool) (y : InnerPiece), (∃ i k, y = .inl (braidThree l i, k)) ∨
      (∀ x, innerThickness (stateWeb (cornerState l x)) y = 0) ∨
      ∃ e, (innerTail y, innerHead y) = Lattice.seg (places l) (others l) e ∧
        (∀ c, Lattice.strandIndex (places l) (others l) c ≠ e) ∧
        ∀ x, innerThickness (stateWeb (cornerState l x)) y = 1 := by
    decide +kernel
  have cross : ∀ c : Fin (places l).length, ∃ i, c = sideCrossing l i :=
    fun c => ⟨⟨c, length_places l ▸ c.isLt⟩, rfl⟩
  have hval : ∀ i, (r₀ (sideCrossing l i) : ℕ) = x.mask i := fun i =>
    (congrArg (fun c => (r₀ c : ℕ)) (show sideCrossing l i = splitSide hs₀ (.inr i) from
      Fin.ext (Nat.zero_add _).symm)).trans (val_splitState _ _ _ _)
  have hnode : ∀ i k, (side l).node (sideCrossing l i) k =
      intPoint (Lattice.innerNode (origin (braidThree l i)) k) := fun i k => by
    rw [Lattice.node_diagram, get_sideCrossing]
  ext s
  rw [mem_innerSegments_resolution]
  constructor
  · rintro ⟨z, hz, ht, hh, rfl⟩
    rcases z with e | ⟨c, k⟩
    · have hp := (side l).isPlain_of_present r₀ hz
      obtain ⟨y, hyseg, hy⟩ := plain l e ((inDisc_iff e).1 ⟨ht, hh⟩) (by
        rintro ⟨c, b⟩
        cases b
        exacts [(hp c).2, (hp c).1])
      refine ⟨y, by simp [hy], Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · exact congrArg intPoint (congrArg Prod.fst hyseg).symm
      · exact congrArg intPoint (congrArg Prod.snd hyseg).symm
      · simp [pieceThickness, hp, hy]
    · obtain ⟨i, rfl⟩ := cross c
      rw [pieceThickness_ladder hu₀, hval] at hz
      exact ⟨.inl (braidThree l i, k), (ladder l x i k).symm ▸ hz, Prod.ext (hnode i _)
        (Prod.ext (hnode i _) ((pieceThickness_ladder hu₀ _ _ _).trans (by rw [hval, ladder])))⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i₁, i₂⟩ := inLattice_inner y
    rcases back l y with ⟨i, k, rfl⟩ | h₀ | ⟨e, hseg, hne, h₁⟩
    · have et : intPoint (innerTail (.inl (braidThree l i, k))) =
          (side l).pieceTail (.inr (sideCrossing l i, k)) := (hnode i _).symm
      have eh : intPoint (innerHead (.inl (braidThree l i, k))) =
          (side l).pieceHead (.inr (sideCrossing l i, k)) := (hnode i _).symm
      have el : (side l).pieceThickness r₀ (.inr (sideCrossing l i, k)) =
          innerThickness (stateWeb (cornerState l x)) (.inl (braidThree l i, k)) :=
        (pieceThickness_ladder hu₀ _ _ _).trans (by rw [hval, ladder])
      exact ⟨.inr (sideCrossing l i, k), el ▸ hy, et ▸ intPoint_mem.2 i₁,
        eh ▸ intPoint_mem.2 i₂, by rw [et, eh, el]⟩
    · exact absurd (h₀ x) hy
    · have hp : (side l).IsPlain e := fun c => ⟨hne (c, true), hne (c, false)⟩
      have et : intPoint (innerTail y) = (side l).pieceTail (.inl e) :=
        congrArg intPoint (congrArg Prod.fst hseg)
      have eh : intPoint (innerHead y) = (side l).pieceHead (.inl e) :=
        congrArg intPoint (congrArg Prod.snd hseg)
      have el : (side l).pieceThickness r₀ (.inl e) =
          innerThickness (stateWeb (cornerState l x)) y := by
        simp [pieceThickness, hp, h₁]
      exact ⟨.inl e, el ▸ hy, et ▸ intPoint_mem.2 i₁, eh ▸ intPoint_mem.2 i₂,
        by rw [et, eh, el]⟩

omit hs in
/-- **The five crossings fit in the place of a side.** -/
theorem exists_placed {E : DrawnDiagram} (hs : SameInside (side l) E disc 0 m)
    (hf : FitsDisc E disc m) (hu : E.IsUncoloured) :
    ∃ P : Placed, P.m = m ∧ AgreeOutside E P.E disc m := by
  obtain ⟨E₅, hA, hi⟩ :=
    exists_insertion (agreeOutside_ambient l) hs touchesRimAtEnds_ambient hu hf
  exact ⟨⟨E₅, m, hA.2.2.2.2.1, hi, hA.2.2.2.2.2.2.1⟩, rfl, hA⟩

end FloerLinks.ThirdMove
