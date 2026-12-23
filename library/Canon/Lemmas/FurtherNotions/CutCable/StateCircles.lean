/-
The circles into which a cut cable falls in a state of its crossings.
-/
import Canon.Khovanov.ColouredHomology.CutCable
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.FurtherNotions.CutCable.Arcs

/-!
# The circles of a cut cable

A link diagram whose components have colours becomes a picture in which each component is replaced
by parallel strands that run through boxes.  Such a picture exists for every diagram and all
colours, and it can be drawn in the plane.  When all crossings are smoothed and the boxes are filled
with flat diagrams, closed curves remain.

For the circle without crossings, with any colour and any number of boxes, the boxes are joined in
series, and with straight strands in them there are as many curves as the colour says.

## Main definitions

* `FurtherNotions.CutCable.stateHoles`: what is put into the holes of the picture in a state.
* `FurtherNotions.CutCable.numStateCircles`: the number of curves with straight strands in the boxes.
* `FurtherNotions.CutCable.circleMarks`: the circle with `r` boxes.

## Main results

* `FurtherNotions.CutCable.exists_isDrawable`: every coloured link diagram has a planar picture.
* `FurtherNotions.CutCable.pair_circleMarks`: the boxes of a circle are joined in series.
* `FurtherNotions.CutCable.numStateCircles_circle`: the circle of colour `c` becomes `c` curves.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD

section States

variable {P : PD} {o : P.Orientation} {k : ℕ} {e : P.Component ≃ Fin k} {n : Fin k → ℕ}

variable (o e n) in
/-- **Every coloured link diagram has a picture**, whatever its colours are, and this can be drawn
in the plane. -/
theorem exists_isDrawable : ∃ (r : ℕ) (l : Fin r → ℕ) (Ω : MarkedPoints o (colourMult e n) l),
    ((cutCable e n).1 Ω).IsDrawable := by
  have h : ∀ i, ∃ t : Band o (colourMult e n), bandComponent t = i := by
    intro i
    by_cases hi : ∃ d, P.componentOf d = i ∧ P.InCable (colourMult e n) d.1
    · obtain ⟨d, rfl, hd⟩ := hi
      by_cases ho : o.out d = true
      · exact ⟨Sum.inl ⟨d, ho, hd⟩, rfl⟩
      · exact ⟨Sum.inl ⟨P.opp d, by simp [o.out_opp, ho], hd⟩, P.componentOf_opp d⟩
    · exact ⟨Sum.inr ⟨i, fun d hd hc => hi ⟨d, hd, hc⟩⟩, rfl⟩
  choose t ht using h
  exact ⟨k, fun j => colourMult e n (e.symm j), ⟨fun j => t (e.symm j), fun j => by rw [ht],
    fun i => ⟨e i, by rw [ht, Equiv.symm_apply_apply]⟩⟩, isDrawable _⟩

/-- What is put into the holes of a picture in a state `s`: at each crossing the smoothing that the
state prescribes for the strand on top there, and the diagram `E j` in the box number `j`. -/
def stateHoles (D : BoxedDiagram o e n) {r : ℕ} {l : Fin r → ℕ}
    (s : (P.cable (colourMult e n)).State) (E : ∀ j, TemperleyLiebB.Diagram (l j) (l j)) :
    ∀ i : Fin (P.cable (colourMult e n)).numCrossings ⊕ₗ Fin r,
      Smoothing (cutSizes (fun _ => 4) l i)
  | Sum.inl x => crossingSmoothing (D.2 x) (s x)
  | Sum.inr j => Smoothing.ofDiagram (E j)

/-- The number of curves of the cut cable in a state, with straight strands in the boxes. -/
def numStateCircles {r : ℕ} {l : Fin r → ℕ} (Ω : MarkedPoints o (colourMult e n) l)
    (s : (P.cable (colourMult e n)).State) : ℕ :=
  (((cutCable e n).1 Ω).smoothing (stateHoles (cutCable (o := o) e n) s fun j =>
    TemperleyLiebB.Diagram.id (l j))).loopCount

end States

/-! ### The circle -/

variable {P : PD} [IsEmpty P.Crossing] {o : P.Orientation} {e : P.Component ≃ Fin 1}

variable (o e) in
/-- The circle of colour `c` with `r` marked points. -/
def circleMarks (c r : ℕ) (hr : 0 < r) : MarkedPoints o (colourMult e fun _ => c)
    (fun _ : Fin r => c) :=
  ⟨fun _ => Sum.inr ⟨e.symm 0, fun d => isEmptyElim d.1⟩, fun _ => rfl,
    fun _ => ⟨⟨0, hr⟩, e.injective (Subsingleton.elim _ _)⟩⟩

/-- The cable of a diagram without crossings has none either. -/
instance isEmpty_cable_crossing (m : P.Component → ℕ) : IsEmpty (P.cable m).Crossing :=
  ⟨fun x => isEmptyElim (P.cableTriple m x).1⟩

/-- **Boxes on a circle** are joined in series, and the last one to the first: the top point `q` of
each to the bottom point opposite on the next. -/
theorem pair_circleMarks (c r : ℕ) (hr : 0 < r) (j : Fin r) (q : Fin c) :
    ((cutCable e fun _ => c).1 (circleMarks o e c r hr)).pair
        (Sum.inr ⟨toLex (Sum.inr j), Fin.natAdd c q⟩) =
      Sum.inr ⟨toLex (Sum.inr (finRotate r j)), Fin.castAdd c q.rev⟩ := by
  let Ω := circleMarks o e c r hr
  have hs : stops Ω.1 (Ω.1 j) = (List.finRange r).map Sum.inr := by
    have : (List.finRange r).filter (fun i => Ω.1 i = Ω.1 j) = List.finRange r :=
      List.filter_eq_self.2 fun i _ => decide_eq_true rfl
    rw [stops, this]
    rfl
  have hn : next Ω.1 (Sum.inr j) = Sum.inr (finRotate r j) := by
    have h : next Ω.1 (Sum.inr j) = (stops Ω.1 (Ω.1 j)).formPerm (Sum.inr j) := rfl
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have h' := List.formPerm_apply_getElem (stops Ω.1 (Ω.1 j))
      (hs ▸ (List.nodup_finRange _).map Sum.inr_injective) j (by simpa [hs] using j.isLt)
    have h2 : (stops Ω.1 (Ω.1 j)).formPerm (Sum.inr j) =
        Sum.inr ⟨(j + 1) % (r + 1), Nat.mod_lt _ hr⟩ := by simpa [hs] using h'
    rw [h, h2]
    exact congrArg Sum.inr (Fin.ext (by simp [finRotate_apply, Fin.val_add]))
  exact pair_leaving_of_inr Ω hn q q.isLt

/-- The number of the strand through a point of a box with straight strands. -/
def strandNumber (c : ℕ) : Fin (c + c) → Fin c := Fin.addCases Fin.rev id

theorem rev_castAdd_self {c : ℕ} (p : Fin c) : (Fin.castAdd c p).rev = Fin.natAdd c p.rev :=
  Fin.ext (by simp [Fin.val_rev]; omega)

theorem strandNumber_castAdd {c : ℕ} (p : Fin c) : strandNumber c (Fin.castAdd c p) = p.rev :=
  Fin.addCases_left p

theorem strandNumber_natAdd {c : ℕ} (p : Fin c) : strandNumber c (Fin.natAdd c p) = p :=
  Fin.addCases_right p

theorem strandNumber_rev (c : ℕ) (q : Fin (c + c)) : strandNumber c q.rev = strandNumber c q := by
  induction q using Fin.addCases with
  | left p => rw [rev_castAdd_self, strandNumber_natAdd, strandNumber_castAdd]
  | right p =>
    rw [← Fin.rev_rev p, ← rev_castAdd_self, Fin.rev_rev, rev_castAdd_self, strandNumber_natAdd,
      strandNumber_castAdd]

/-- The points of the circle of colour `c` with `r` boxes and of the strands in these. -/
abbrev CirclePoint (e : P.Component ≃ Fin 1) (c r : ℕ) : Type :=
  SubstEnd (Fin (P.cable (colourMult e fun _ => c)).numCrossings ⊕ₗ Fin r)
    (cutSizes (fun _ => 4) fun _ => c) 0 (fun _ => Fin 0) (fun _ i => i.elim0)

/-- **The circle of colour `c`** becomes `c` curves, wherever its marked points are and however many
there are. -/
theorem numStateCircles_circle (c r : ℕ) (l : Fin r → ℕ)
    (Ω : MarkedPoints o (colourMult e fun _ => c) l) (s : (P.cable _).State) :
    numStateCircles Ω s = c := by
  obtain rfl : l = fun _ => c := funext fun j => (Ω.2.1 j).symm
  obtain ⟨j₀, -⟩ := Ω.2.2 (e.symm 0)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j₀.pos.ne'
  obtain rfl : Ω = circleMarks o e c (r + 1) r.succ_pos := Subtype.ext (funext fun j => by
    rcases h : Ω.1 j with d | i
    · exact isEmptyElim d.1.1
    · exact congrArg Sum.inr (Subtype.ext (e.injective (Subsingleton.elim _ _))))
  let D := (cutCable e fun _ => c).1 (circleMarks o e c (r + 1) r.succ_pos)
  let O := stateHoles (cutCable (o := o) e fun _ => c) s fun _ : Fin (r + 1) =>
    TemperleyLiebB.Diagram.id c
  let E := fun i => (O i).toArcDiagram
  have : IsEmpty (Fin D.loops) := inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty (Σ i, (O i).Loop) := isEmpty_sigma.2 fun
    | Sum.inl x => isEmptyElim x
    | Sum.inr j => inferInstanceAs (IsEmpty (Fin 0))
  refine (Fintype.card_congr ((Equiv.emptySum _ _).trans (Equiv.emptySum _ _)) :
    (D.smoothing O).loopCount = Fintype.card (D.SubstLoop E)).trans ?_
  let b : Fin (r + 1) → Fin (c + c) →
      ArcEnd (Fin (P.cable (colourMult e fun _ => c)).numCrossings ⊕ₗ Fin (r + 1))
        (cutSizes (fun _ => 4) fun _ => c) 0 := fun j q => Sum.inr ⟨toLex (Sum.inr j), q⟩
  have htop : ∀ j p, D.pair (b j (Fin.natAdd c p)) =
      b (finRotate (r + 1) j) (Fin.castAdd c p.rev) := pair_circleMarks c (r + 1) r.succ_pos
  -- the number of the strand is constant along every curve
  let Φ : CirclePoint e c (r + 1) → Fin c
    | Sum.inl (Sum.inl q) => q.elim0
    | Sum.inl (Sum.inr ⟨Sum.inl x, _⟩) => isEmptyElim x
    | Sum.inl (Sum.inr ⟨Sum.inr _, q⟩) => strandNumber c q
    | Sum.inr ⟨Sum.inl x, _⟩ => isEmptyElim x
    | Sum.inr ⟨Sum.inr _, Sum.inl q⟩ => strandNumber c q
    | Sum.inr ⟨Sum.inr _, Sum.inr y⟩ => y.1.elim0
  have hpair : ∀ j q, Φ (Sum.inl (D.pair (b j q))) = strandNumber c q := by
    intro j q
    induction q using Fin.addCases with
    | left p =>
      obtain ⟨i, rfl⟩ := (finRotate (r + 1)).surjective j
      rw [← Fin.rev_rev p, ← htop, D.pair_pair, strandNumber_castAdd, Fin.rev_rev]
      exact strandNumber_natAdd _
    | right p =>
      rw [htop, strandNumber_natAdd]
      exact (strandNumber_castAdd p.rev).trans p.rev_rev
  have hseam : ∀ z, Φ (substSeam z) = Φ z := by
    rintro ((q | ⟨i | j, p⟩) | ⟨i | j, (p | y)⟩)
    exacts [q.elim0, isEmptyElim i, rfl, isEmptyElim i, isEmptyElim i, rfl, y.1.elim0]
  have hfree : ∀ z : CirclePoint e c (r + 1), substSeam z ≠ z := by
    rintro ((q | ⟨i | j, p⟩) | ⟨i | j, (p | y)⟩)
    exacts [q.elim0, isEmptyElim i, Sum.inr_ne_inl, isEmptyElim i, isEmptyElim i, Sum.inl_ne_inr,
      y.1.elim0]
  have harc : ∀ z, Φ (substArc D E z) = Φ z := by
    rintro ((q | ⟨i | j, p⟩) | ⟨i | j, (p | y)⟩)
    exacts [q.elim0, isEmptyElim i, hpair j p, isEmptyElim i, isEmptyElim i,
      (congrArg (strandNumber c) (ofDiagram_id_pair_eq_rev c p)).trans (strandNumber_rev c p),
      y.1.elim0]
  -- the points with one number in all boxes lie on one curve
  let w : Fin (r + 1) → Fin (c + c) → CirclePoint e c (r + 1) :=
    fun j q => Sum.inr ⟨toLex (Sum.inr j), Sum.inl q⟩
  have hbox : ∀ j q, SubstRel D E (w j q) (w j (Fin.natAdd c (strandNumber c q))) := by
    intro j q
    induction q using Fin.addCases with
    | left p =>
      rw [strandNumber_castAdd, ← rev_castAdd_self]
      exact substRel_arc (toLex (Sum.inr j)) (congrArg Sum.inl (ofDiagram_id_pair_eq_rev c _))
    | right p => rw [strandNumber_natAdd]
  have hzero : ∀ j p, SubstRel D E (w j (Fin.natAdd c p)) (w 0 (Fin.natAdd c p)) := by
    intro j p
    induction j using Fin.induction with
    | zero => exact Setoid.refl' _ _
    | succ i ih =>
      have h := (substRel_rim_rim (D := D) (E := E) (htop i.castSucc p)).trans
        (hbox (finRotate (r + 1) i.castSucc) (Fin.castAdd c p.rev))
      rw [strandNumber_castAdd, Fin.rev_rev, finRotate_apply, Fin.coeSucc_eq_succ] at h
      exact h.symm.trans ih
  let f : Fin c → D.SubstLoop E := fun p =>
    ClosedCurve.ofPoint _ _ (w 0 (Fin.natAdd c p)) fun x _ => hfree x
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun x => ?_⟩
    · have := apply_eq_of_curveSetoid _ _ Φ harc hseam (Quotient.exact (congrArg Subtype.val h))
      exact (strandNumber_natAdd p).symm.trans (this.trans (strandNumber_natAdd q))
    · obtain ⟨z, hz, rfl⟩ := ClosedCurve.exists_ofPoint _ _ x
      have h : ∀ j q, SubstRel D E (w 0 (Fin.natAdd c (strandNumber c q))) (w j q) :=
        fun j q => ((hbox j q).trans (hzero j _)).symm
      refine ⟨Φ z, Subtype.ext (Quotient.sound ?_)⟩
      rcases z with (q | ⟨i | j, p⟩) | ⟨i | j, (p | y)⟩
      exacts [q.elim0, isEmptyElim i, (h j p).trans (curveSetoid_apply_seam
        (substArc_involutive D E) substSeam_involutive (w j p)),
        isEmptyElim i, isEmptyElim i, h j p, y.1.elim0]
  exact (Fintype.card_of_bijective hf).symm.trans (Fintype.card_fin c)

end FurtherNotions.CutCable
