/-
Smoothings of coloured codes: the two forms agree.
-/
import Canon.Lemmas.Diagram.TrackedChain
import Canon.Lemmas.Links3.Proofs.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.BypassCode

/-!
# Smoothings of coloured codes of link diagrams

A coloured code `E` is the coloured code `D` smoothed at the crossing `c`, in the sense of
`Canon.LinkDiagram.IsBypassCode`, exactly if the official code read from `E` is the official
smoothing `Diagram.PD.resolve` of the code read from `D`, up to a relabelling that keeps the colours
of all strands and the directions of the strands of other colours than the given one, and the new
circles have the given colour.

## Main result

* `Published3.Links.BypassCode.exists_isBypassCode_iff`: the smoothings of coloured codes agree.
-/

noncomputable section

namespace Published3.Links.BypassCode

open Diagram Diagram.PD Canon.LinkDiagram

variable {κ : Type}

open Classical in
/-- The colour of the strand at a slot together with its direction, the latter only if the colour
is not `k₀`. -/
def tag (D : Canon.LinkDiagram) [D.Colouring κ] (k₀ : κ) (x : Fin D.numCrossings × Fin 4) :
    κ × Option Bool :=
  (D.colour x, if D.colour x = k₀ then none else some (D.isOutgoing x))

section Moved

variable {D E : Canon.LinkDiagram} {c : Fin D.numCrossings}
  {e : {d // d ≠ c} ≃ Fin E.numCrossings} {r : Fin D.numCrossings × Bool → Bool}

/-- The direction at a slot of a smoothed code: turned round if the strand is run backwards. -/
theorem isOutgoing_movedSlot
    (hs : ∀ d, E.isPositive (e d) = (D.isPositive d.1 ^^ (r (d.1, true) ^^ r (d.1, false))))
    (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    E.isOutgoing (movedSlot e r x) = (D.isOutgoing x.1 ^^ r (x.1.1, isUpper x.1)) := by
  obtain ⟨⟨d, s⟩, hd⟩ := x
  have h := hs ⟨d, hd⟩
  simp only [Canon.LinkDiagram.isOutgoing, movedSlot, isUpper, h]
  generalize D.isPositive d = u
  cases h₀ : r (d, false) <;> cases h₁ : r (d, true) <;> cases u <;> fin_cases s <;>
    simp [h₀, h₁]

variable {e' : Fin (D.numCrossings - 1) ≃ Fin E.numCrossings}
  {r' : Fin (D.numCrossings - 1) → ZMod 4}

/-- The two numberings of the slots of a smoothed code. -/
theorem movedSlot_skip (he : ∀ i, e ⟨skip c i, skip_ne c i⟩ = e' i)
    (hr : ∀ i, (if r (skip c i, false) then 2 else 0) = r' i) (i : Fin (D.numCrossings - 1))
    (s : ZMod 4) : movedSlot e r ⟨(skip c i, s), skip_ne c i⟩ = (e' i, s + r' i) := by
  rw [movedSlot, he, ← hr]
  rfl

/-- Every slot away from a crossing is one of the smoothed code. -/
theorem exists_eq_skip (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    ∃ (i : Fin (D.numCrossings - 1)) (s : ZMod 4), x = ⟨(skip c i, s), skip_ne c i⟩ :=
  ⟨unskip c x.1.1 x.2, x.1.2, Subtype.ext (Prod.ext (skip_unskip c _ _).symm rfl)⟩

/-- The edges of the two smoothings correspond in the same way. -/
theorem edge_movedSlot_iff (hD : D.IsPlanar) (b : Bool)
    (he : ∀ i, e ⟨skip c i, skip_ne c i⟩ = e' i)
    (hr : ∀ i, (if r (skip c i, false) then 2 else 0) = r' i) :
    (∀ x, E.edge (movedSlot e r x) = movedSlot e r (D.bypassPerm c b x)) ↔
      ∀ (i : Fin (D.numCrossings - 1)) (s : ZMod 4), E.edge (e' i, s + r' i) =
        (e' (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).1,
          (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).2 +
            r' (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).1) := by
  have h (i : Fin (D.numCrossings - 1)) (s : ZMod 4) :
      movedSlot e r (D.bypassPerm c b ⟨(skip c i, s), skip_ne c i⟩) =
        (e' (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).1,
          (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).2 +
            r' (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).1) := by
    refine (congrArg (movedSlot e r) (Subtype.ext ?_)).trans (movedSlot_skip he hr _ _)
    refine (CodeSmoothing.resolveEdge_ofUnoriented D.toUnorientedDiagram hD c b (skip c i, s)
      (skip_ne c i)).symm.trans ?_
    exact Prod.ext (skip_unskip c _ ((ofUnoriented D.toUnorientedDiagram hD).resolveEdge_fst_ne c b
      (skip c i, s) (skip_ne c i))).symm rfl
  constructor
  · intro H i s
    exact (congrArg E.edge (movedSlot_skip he hr i s)).symm.trans ((H _).trans (h i s))
  · intro H x
    obtain ⟨i, s, rfl⟩ := exists_eq_skip x
    exact (congrArg E.edge (movedSlot_skip he hr i s)).trans ((H i s).trans (h i s).symm)

/-- Colours are kept and only strands of colour `k₀` are turned round exactly if the colours with
the directions of the other strands are kept. -/
theorem tag_movedSlot_iff [D.Colouring κ] [E.Colouring κ] {k₀ : κ}
    (hs : ∀ d, E.isPositive (e d) = (D.isPositive d.1 ^^ (r (d.1, true) ^^ r (d.1, false))))
    (he : ∀ i, e ⟨skip c i, skip_ne c i⟩ = e' i)
    (hr : ∀ i, (if r (skip c i, false) then 2 else 0) = r' i) :
    ((∀ x, E.colour (movedSlot e r x) = D.colour x.1) ∧
      ∀ x : Fin D.numCrossings × Fin 4, x.1 ≠ c → r (x.1, isUpper x) = true → D.colour x = k₀) ↔
        ∀ (i : Fin (D.numCrossings - 1)) (s : ZMod 4),
          tag E k₀ (e' i, s + r' i) = tag D k₀ (skip c i, s) := by
  have h (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
      tag E k₀ (movedSlot e r x) = tag D k₀ x.1 ↔ E.colour (movedSlot e r x) = D.colour x.1 ∧
        (r (x.1.1, isUpper x.1) = true → D.colour x.1 = k₀) := by
    rw [tag, tag, Prod.mk.injEq, isOutgoing_movedSlot hs]
    refine and_congr_right fun hc => ?_
    rw [hc]
    by_cases hk : D.colour x.1 = k₀
    · simp [hk]
    · cases r (x.1.1, isUpper x.1) <;> simp [hk]
  constructor
  · rintro ⟨h1, h2⟩ i s
    exact (congrArg (tag E k₀) (movedSlot_skip he hr i s)).symm.trans
      ((h _).2 ⟨h1 _, h2 _ (skip_ne c i)⟩)
  · intro H
    have H' (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
        tag E k₀ (movedSlot e r x) = tag D k₀ x.1 := by
      obtain ⟨i, s, rfl⟩ := exists_eq_skip x
      exact (congrArg (tag E k₀) (movedSlot_skip he hr i s)).trans (H i s)
    exact ⟨fun x => ((h x).1 (H' x)).1, fun x hx => ((h ⟨x, hx⟩).1 (H' ⟨x, hx⟩)).2⟩

end Moved

/-- A relabelling of the official smoothing that keeps colours, and directions of strands of other
colours than `k₀`, makes a coloured code a smoothing of the other one. -/
theorem exists_isBypassCode {D E : Canon.LinkDiagram} [D.Colouring κ] [E.Colouring κ]
    (hD : D.IsPlanar) {k₀ : κ} {c : Fin D.numCrossings} {b : Bool}
    (e' : Fin (D.numCrossings - 1) ≃ Fin E.numCrossings) (r' : Fin (D.numCrossings - 1) → ZMod 4)
    (h1 : ∀ (i : Fin (D.numCrossings - 1)) (s : ZMod 4), E.edge (e' i, s + r' i) =
        (e' (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).1,
          (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).2 +
            r' (((ofUnoriented D.toUnorientedDiagram hD).resolve c b).edge (i, s)).1))
    (h2 : ∀ i, (if decide (r' i = 2) then 2 else 0) = r' i)
    (h3 : ∀ (i : Fin (D.numCrossings - 1)) (s : ZMod 4),
      tag E k₀ (e' i, s + r' i) = tag D k₀ (skip c i, s))
    (h4 : E.circleColours = D.circleColours + Multiset.replicate (D.loopsAt c b) k₀) :
    ∃ (e : {d // d ≠ c} ≃ Fin E.numCrossings) (r : Fin D.numCrossings × Bool → Bool),
      IsBypassCode D E k₀ c b e r := by
  set e := (Canon.skipEquiv c).trans e' with he
  have he' (i : Fin (D.numCrossings - 1)) : e ⟨skip c i, skip_ne c i⟩ = e' i := by
    have heq : (Canon.skipEquiv c).symm i = ⟨skip c i, skip_ne c i⟩ :=
      Subtype.ext (Fin.ext (skip_val c i).symm)
    rw [he, Equiv.trans_apply, ← heq, Equiv.apply_symm_apply]
  let r : Fin D.numCrossings × Bool → Bool := fun y =>
    if h : y.1 ≠ c then
      decide (r' (unskip c y.1 h) = 2) ^^ (y.2 && (E.isPositive (e ⟨y.1, h⟩) ^^ D.isPositive y.1))
    else false
  have hr (i : Fin (D.numCrossings - 1)) : (if r (skip c i, false) then 2 else 0) = r' i := by
    refine Eq.trans ?_ (h2 i)
    simp [r, skip_ne, unskip_skip]
  have hs (d : {d // d ≠ c}) :
      E.isPositive (e d) = (D.isPositive d.1 ^^ (r (d.1, true) ^^ r (d.1, false))) := by
    have hd := d.2
    simp only [r, ne_eq, hd, not_false_eq_true, dif_pos]
    generalize decide (r' _ = 2) = u
    cases u <;> cases E.isPositive (e d) <;> cases D.isPositive d.1 <;> rfl
  obtain ⟨h5, h6⟩ := (tag_movedSlot_iff (k₀ := k₀) hs he' hr).2 h3
  exact ⟨e, r, (edge_movedSlot_iff hD b he' hr).2 h1, h5, hs, h6, h4⟩

/-- **The smoothings of coloured codes agree.** Let `D` and `E` be planar coloured codes. Some
numbering of crossings and some choice of strands run backwards make `E` the code `D` smoothed at
the crossing `c`, in the sense of `Canon.LinkDiagram.IsBypassCode`, exactly if the official code
read from `E` is the official smoothing of the code read from `D`, up to a relabelling that keeps
the colours and the directions of the strands of other colours than `k₀`, and the circles that the
smoothing closes up have the colour `k₀`. -/
theorem exists_isBypassCode_iff {D E : Canon.LinkDiagram} [D.Colouring κ] [E.Colouring κ]
    (hD : D.IsPlanar) (hE : E.IsPlanar) (k₀ : κ) (c : Fin D.numCrossings) (b : Bool) :
    (∃ (e : {d // d ≠ c} ≃ Fin E.numCrossings) (r : Fin D.numCrossings × Bool → Bool),
      IsBypassCode D E k₀ c b e r) ↔
      IsoCarryingTo ((ofUnoriented D.toUnorientedDiagram hD).resolve c b)
        (ofUnoriented E.toUnorientedDiagram hE)
        (fun x => tag D k₀ ((ofUnoriented D.toUnorientedDiagram hD).resolveDart c b x))
        (tag E k₀) ∧
      E.circleColours = D.circleColours + Multiset.replicate
        ((ofUnoriented D.toUnorientedDiagram hD).resolveLoops c b) k₀ := by
  rw [CodeSmoothing.resolveLoops_ofUnoriented]
  have heq (i : Fin (D.numCrossings - 1)) :
      (Canon.skipEquiv c).symm i = ⟨skip c i, skip_ne c i⟩ :=
    Subtype.ext (Fin.ext (skip_val c i).symm)
  constructor
  · rintro ⟨e, r, h⟩
    refine ⟨⟨?_, (Canon.skipEquiv c).symm.trans e, fun i => if r (skip c i, false) then 2 else 0,
      ?_, fun i s => ?_, ?_⟩, h.circles⟩
    · have h1 := congrArg Multiset.card h.circles
      rw [Multiset.card_add, Multiset.card_replicate, card_circleColours, card_circleColours] at h1
      exact (congrArg (D.numFreeCircles + ·) (CodeSmoothing.resolveLoops_ofUnoriented
        D.toUnorientedDiagram hD c b)).trans h1.symm
    · exact (edge_movedSlot_iff (e' := (Canon.skipEquiv c).symm.trans e) hD b
        (fun i => (congrArg e (heq i)).symm) fun _ => rfl).1 h.edge
    · have key : ∀ (u : Bool) (s : ZMod 4), (decide (s + (if u then 2 else 0) = 1 ∨
          s + (if u then 2 else 0) = 3) == true) = (decide (s = 1 ∨ s = 3) == true) := by decide
      exact key _ s
    · exact (tag_movedSlot_iff (e' := (Canon.skipEquiv c).symm.trans e) h.sign
        (fun i => (congrArg e (heq i)).symm) fun _ => rfl).1
        ⟨h.colour, h.reversed⟩
  · rintro ⟨⟨-, e', r', h1, h2, h3⟩, h4⟩
    refine exists_isBypassCode hD e' r' h1 (fun i => ?_) h3 h4
    have key : ∀ a : ZMod 4, (decide (0 + a = 1 ∨ 0 + a = 3) == true) =
        (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == true) →
          (if decide (a = 2) then 2 else 0) = a := by decide
    exact key _ (h2 i 0)

end Published3.Links.BypassCode
