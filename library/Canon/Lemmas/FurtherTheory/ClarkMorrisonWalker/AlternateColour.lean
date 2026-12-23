/-
Alternate colours of the darts of an oriented code, and the surfaces that they orient.
-/
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours
import Canon.Lemmas.Diagram.Checkerboard

/-!
# Alternate colours

An alternate colour of an oriented code is constant along its edges and is told at each crossing
by one sign: at the dart `d` it is that sign, changed when the dart after `d` arrives.  It is then
constant along the oriented smoothing of every crossing and changes at both marks of the
disoriented one.  Planar codes have such colours.  A surface between two states has regions
oriented against each other along its seams when its seams join marks of one sign and its joins
points of one colour.

## Main results

* `FurtherTheory.exists_isAlternate`: planar codes have alternate colours.
* `FurtherTheory.isColouredBy_of_isAlternate`: the criterion for surfaces between states.
* `FurtherTheory.sides_ne_of_colouring`: then the two sides of a seam are two regions.
-/

noncomputable section

namespace FurtherTheory

open Diagram Diagram.PD ClarkMorrisonWalker Function Sum

/-- A colour of the points of an oriented code is constant along the edges and is, at a dart, the
sign of its crossing changed when the dart after it arrives. -/
def IsAlternate (D : PD) (o : D.Orientation) (γ : D.Crossing → Bool)
    (g : D.Dart ⊕ Fin D.loops → Bool) : Prop :=
  (∀ d, g (inl (D.edge d)) = g (inl d)) ∧ ∀ d : D.Dart, g (inl d) = (γ d.1 ^^ !o.out (D.rot d))

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}
  {γ : D.Crossing → Bool} {γ' : D'.Crossing → Bool}
  {g : D.Dart ⊕ Fin D.loops → Bool} {g' : D'.Dart ⊕ Fin D'.loops → Bool}

/-- On the side of a mark the colour is the sign, changed on the side away from the fringe. -/
theorem IsAlternate.apply_sideDart (hg : IsAlternate D o γ g) (c : D.Crossing) (k b : Bool) :
    g (inl (D.sideDart o c k b)) = (γ c ^^ !b) := by
  rw [hg.2, (D.out_sideDart o c k b).2, sideDart_fst]

/-- The oriented smoothing keeps the colour. -/
theorem IsAlternate.apply_markStop (hg : IsAlternate D o γ g) (d : D.Dart) :
    g (inl (D.markStop o s d)) = g (inl d) := by
  by_cases hd : D.IsDisorientedAt o s d.1
  · rw [markStop, if_pos hd]
  · obtain ⟨k, b, hkb⟩ := D.exists_sideDart o d
    rw [markStop, if_neg hd, D.smooth_eq_of_not_isDisorientedAt o s hd, hkb,
      D.smooth_sideDart, hg.apply_sideDart, hg.apply_sideDart]

/-- A planar code has an alternate colour. -/
theorem exists_isAlternate (D : PD) (o : D.Orientation) :
    ∃ (γ : D.Crossing → Bool) (g : D.Dart ⊕ Fin D.loops → Bool), IsAlternate D o γ g := by
  obtain ⟨χ, hface, hflip⟩ := D.isPlanar.exists_checkerboard
  have hrot : ∀ d, χ (D.rot d) = !χ d := fun d => by
    conv_lhs => rw [← D.edge_edge d]
    rw [hface, hflip]
  refine ⟨fun c => (o.out (c, 0) ^^ χ (c, 0)) ^^ !o.out (c, 1),
    Sum.elim (fun d => o.out d ^^ χ d) fun _ => true, fun d => ?_, fun ⟨c, i⟩ => ?_⟩
  · show (o.out (D.edge d) ^^ χ (D.edge d)) = (o.out d ^^ χ d)
    rw [o.out_edge, hflip]
    cases o.out d <;> cases χ d <;> rfl
  · have key : ∀ f x : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → (∀ j, x (j + 1) = !x j) →
        ∀ j, (f j ^^ x j) = (((f 0 ^^ x 0) ^^ !f 1) ^^ !f (j + 1)) := by
      decide
    exact key (fun j => o.out (c, j)) (fun j => χ (c, j)) (fun j => o.out_opp (c, j))
      (fun j => hrot (c, j)) i

/-- **Alternate colours orient a surface between states**: if its seams join marks of one sign
and its joins points of one colour, two colours fit on its regions that differ across every
seam, and they are the given ones at its ends. -/
theorem isColouredBy_of_isAlternate
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate)) {join : TwoPoint D D' → TwoPoint D D' → Prop}
    (hg : IsAlternate D o γ g) (hg' : IsAlternate D' o' γ' g')
    (hmate : ∀ m, Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) (mate m) =
      Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) m)
    (hjoin : ∀ p q, join p q → Sum.elim g g' p = Sum.elim g g' q) :
    (stateSurface h join).IsColouredBy (endColour D o s g) (endColour D' o' s' g') := by
  have hmark : ∀ (m : D.StateMark o s ⊕ D'.StateMark o' s') (b : Bool),
      Sum.elim g g' (markPoint m b) =
        (Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) m ^^ !b) := by
    rintro (x | x) b
    · show g (inl (D.markDart o s (x, b)).1) = _
      rw [markDart_eq_sideDart, hg.apply_sideDart]
      rfl
    · show g' (inl (D'.markDart o' s' (x, b)).1) = _
      rw [markDart_eq_sideDart, hg'.apply_sideDart]
      rfl
  suffices hstep : ∀ p, Sum.elim g g' (D.pointEdge D' p) = Sum.elim g g' p ∧
      Sum.elim g g' (D.pointStop D' o o' s s' p) = Sum.elim g g' p ∧
      Sum.elim g g' (pointSeam mate p) = Sum.elim g g' p by
    exact isColouredBy_stateSurface h g g' hstep hjoin fun m => by
      rw [hmark, hmark]
      cases Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) m <;> rfl
  refine fun p => ⟨?_, ?_, ?_⟩
  · rcases p with (d | l) | (d | l)
    exacts [hg.1 d, rfl, hg'.1 d, rfl]
  · rcases p with (d | l) | (d | l)
    exacts [hg.apply_markStop d, rfl, hg'.apply_markStop d, rfl]
  · rcases p with (d | l) | (d | l)
    · by_cases hd : D.IsDisorientedAt o s d.1
      · simp only [pointSeam]
        rw [dif_pos hd, hmark, hmate, ← hmark]
        simp [markPoint, markDart_markSide]
      · simp only [pointSeam]
        rw [dif_neg hd]
    · rfl
    · by_cases hd : D'.IsDisorientedAt o' s' d.1
      · simp only [pointSeam]
        rw [dif_pos hd, hmark, hmate, ← hmark]
        simp [markPoint, markDart_markSide]
      · simp only [pointSeam]
        rw [dif_neg hd]
    · rfl

/-- A saddle has all alternate colours. -/
theorem isColouredBy_saddleSurface (hg : IsAlternate D o γ g) (s t : D.State) :
    (D.saddleSurface o s t).IsColouredBy (endColour D o s g) (endColour D o t g) := by
  refine isColouredBy_of_isAlternate _ hg hg ?_ ?_
  · rintro (⟨⟨c, hc⟩, b⟩ | ⟨⟨c, hc⟩, b⟩) <;> simp only [saddleMate] <;> split_ifs <;> rfl
  · rintro p q ⟨u, rfl, rfl⟩
    rfl

/-- Where two colours fit, the two sides of every seam are two regions. -/
theorem sides_ne_of_colouring {S T : DisorientedSmoothing} {Y : DisorientedSurface S T}
    (h : Nonempty Y.Colouring) (z : Y.Seam) :
    Y.regionOf (inr (inr (z, true))) ≠ Y.regionOf (inr (inr (z, false))) := by
  obtain ⟨col, hcol⟩ := h
  intro e
  have := hcol z
  rw [e] at this
  exact (Bool.eq_not_self _).1 this

end FurtherTheory

end
