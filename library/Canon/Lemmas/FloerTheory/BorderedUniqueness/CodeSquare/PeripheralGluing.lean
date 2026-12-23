/-
A bordered code glued with the code of the peripheral circle.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Glued
import Canon.Lemmas.BorderedFloer.CurvePairing.Peripheral.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.CircleCode

/-!
# Gluing the peripheral circle

A loop code is closed by the peripheral code: an arc that ends at the extra point continues into
that piece, and if its loop has no crossing it comes back and goes on to the next one.  Each loop
then passes two crossings of the peripheral circle in place of the extra point.

## Main definitions

* `FloerTheory.BorderedUniqueness.CodeSquare.closeEdge`, `closeCirc`, `closeMarked`: the closed code.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.isGluedCode_close`: it is glued from the two.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset HeegaardFloer BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurvePairing

variable {m g : ℕ} (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
  (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4))

/-- The crossings of the closed code. -/
abbrev CloseVertex : Type :=
  {p // p ≠ p₀} ⊕ {q : Fin 5 // q ≠ 0}

/-- The crossing of the peripheral piece on an end at the extra point. -/
def peripheralCrossing (j : ZMod 4) : {q : Fin 5 // q ≠ 0} :=
  ⟨Peripheral.crossing j, (by decide : ∀ j, Peripheral.crossing j ≠ 0) j⟩

/-- Where an arc that arrives at the end `j` of the extra point of the peripheral piece goes. -/
def intoPeripheral (j : ZMod 4) : CloseVertex p₀ × ZMod 4 :=
  (Sum.inr (peripheralCrossing j), 2)

/-- Where an arc goes whose first part ends at `d` in the code. -/
def resume (d : Fin m × ZMod 4) : CloseVertex p₀ × ZMod 4 :=
  if h : d.1 = p₀ then intoPeripheral p₀ (1 - d.2) else (Sum.inl ⟨d.1, h⟩, d.2)

/-- The arcs of the closed code, on its crossings by pieces. -/
def closeArc : CloseVertex p₀ × ZMod 4 → CloseVertex p₀ × ZMod 4
  | (Sum.inl p, k) => resume p₀ (edge (p.1, k))
  | (Sum.inr q, k) =>
    if h : (Peripheral.edge (q.1, k)).1 = 0 then
      resume p₀ (edge (p₀, 1 - (Peripheral.edge (q.1, k)).2))
    else (Sum.inr ⟨_, h⟩, (Peripheral.edge (q.1, k)).2)

/-- The crossings of the closed code, numbered. -/
noncomputable def closeVertex : CloseVertex p₀ ≃ Fin (Fintype.card (CloseVertex p₀)) :=
  Fintype.equivFin _

/-- The lower circles of the closed code, numbered. -/
noncomputable def closeLower : (Fin g ⊕ Fin 0) ⊕ Fin 2 ≃ Fin (g + 2) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The upper circles of the closed code, numbered. -/
noncomputable def closeUpper : Fin (g + 1) ⊕ Fin (0 + 1) ≃ Fin (g + 2) :=
  Fintype.equivFinOfCardEq (by simp)

/-- The arcs of the closed code. -/
noncomputable def closeEdge (d : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4) :
    Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 :=
  Prod.map (closeVertex p₀) id (closeArc p₀ edge ((closeVertex p₀).symm d.1, d.2))

/-- The circles of the closed code. -/
noncomputable def closeCirc (d : Fin (Fintype.card (CloseVertex p₀)) × Bool) : Fin (g + 2) :=
  if d.2 then
    closeUpper (Sum.map (fun p => up p.1) (fun q => Peripheral.up q.1) ((closeVertex p₀).symm d.1))
  else
    match (closeVertex p₀).symm d.1 with
    | Sum.inl p => closeLower (Sum.map Sum.inl id (low p.1))
    | Sum.inr q => closeLower (Sum.map Sum.inr Fin.rev (Peripheral.low q.1))

open scoped Classical in
/-- The marked corners of the closed code. -/
noncomputable def closeMarked : Finset (Fin (Fintype.card (CloseVertex p₀)) × ZMod 4) :=
  univ.filter fun d => match (closeVertex p₀).symm d.1 with
    | Sum.inl p => (p.1, d.2) ∈ P ∨
        ∃ j, (p₀, j) ∈ faceOf edge (p.1, d.2) ∧ ((0 : Fin 5), -j) ∈ Peripheral.marked
    | Sum.inr q => (q.1, d.2) ∈ Peripheral.marked ∨
        ∃ j, ((0 : Fin 5), j) ∈ faceOf Peripheral.edge (q.1, d.2) ∧ (p₀, -j) ∈ P

variable {p₀ edge low up P}

/-- The arcs of the peripheral piece at its extra point. -/
theorem peripheral_edge_zero : ∀ j, Peripheral.edge (0, j) = (Peripheral.crossing j, 2) := by
  decide

/-- An arc into the extra point of the peripheral piece. -/
theorem peripheral_edge_eq_zero : ∀ (q : Fin 5) (k : ZMod 4), q ≠ 0 →
    (Peripheral.edge (q, k)).1 = 0 →
      k = 2 ∧ q = Peripheral.crossing (Peripheral.edge (q, k)).2 := by
  decide +kernel

/-- An arc inside the peripheral piece comes back. -/
theorem peripheral_edge_edge (d : Fin 5 × ZMod 4) : Peripheral.edge (Peripheral.edge d) = d :=
  Peripheral.isLoopCode.edge_edge d

/-- An arc of a loop code through the extra point has no second one there. -/
theorem edge_point (h : IsLoopCode p₀ edge low P) {j k : ZMod 4} (e : edge (p₀, j) = (p₀, k)) :
    k = j + 2 := by
  have hl := h.alphaLabel_edge (p₀, j) (Or.inl rfl)
  rw [e] at hl
  simp only [alphaLabel, if_true, Sum.inr.injEq] at hl
  have hne : k ≠ j := fun q => h.edge_ne (p₀, j) (q ▸ e)
  exact (by decide : ∀ j k : ZMod 4, ((if k = 0 ∨ k = 2 then 0 else 1 : Fin 2) =
    if j = 0 ∨ j = 2 then 0 else 1) → k ≠ j → k = j + 2) j k hl hne

/-- An arc continues from where it resumed. -/
theorem closeArc_resume (c : Fin m × ZMod 4) :
    closeArc p₀ edge (resume p₀ c) = resume p₀ (edge c) := by
  by_cases hc : c.1 = p₀
  · have e : Peripheral.edge ((peripheralCrossing (1 - c.2)).1, 2) = (0, 1 - c.2) := by
      have := peripheral_edge_edge (0, 1 - c.2)
      rwa [peripheral_edge_zero] at this
    have e' : (p₀, 1 - (1 - c.2)) = c := Prod.ext hc.symm (sub_sub_cancel 1 c.2)
    rw [show resume p₀ c = intoPeripheral p₀ (1 - c.2) from dif_pos hc]
    simp only [intoPeripheral, closeArc, e, dite_true, e']
  · rw [show resume p₀ c = (Sum.inl ⟨c.1, hc⟩, c.2) from dif_neg hc]
    rfl

/-- **The closed arcs are an involution without fixed point.** -/
theorem closeArc_spec (h : IsLoopCode p₀ edge low P) (d : CloseVertex p₀ × ZMod 4) :
    closeArc p₀ edge (closeArc p₀ edge d) = d ∧ closeArc p₀ edge d ≠ d := by
  obtain ⟨p | q, k⟩ := d
  · refine ⟨?_, fun e => ?_⟩
    · show closeArc p₀ edge (resume p₀ (edge (p.1, k))) = _
      rw [closeArc_resume, h.edge_edge, resume, dif_neg p.2]
    · have e' : resume p₀ (edge (p.1, k)) = (Sum.inl p, k) := e
      unfold resume at e'
      split_ifs at e' with hc
      · exact Sum.inr_ne_inl (congrArg Prod.fst e')
      · obtain ⟨a, b⟩ := Prod.ext_iff.1 e'
        exact h.edge_ne _ (Prod.ext (congrArg Subtype.val (Sum.inl.inj a)) b)
  by_cases hq : (Peripheral.edge (q.1, k)).1 = 0
  · obtain ⟨rfl, hq'⟩ := peripheral_edge_eq_zero q.1 k q.2 hq
    set i := (Peripheral.edge (q.1, 2)).2
    have hself : resume p₀ (p₀, 1 - i) = (Sum.inr q, 2) := by
      simp only [resume, dite_true, intoPeripheral, sub_sub_cancel]
      rw [show peripheralCrossing i = q from Subtype.ext hq'.symm]
    have e : closeArc p₀ edge (Sum.inr q, 2) = resume p₀ (edge (p₀, 1 - i)) := by
      simp only [closeArc, hq, dite_true]
      rfl
    refine ⟨by rw [e, closeArc_resume, h.edge_edge, hself], fun e' => ?_⟩
    rw [e] at e'
    unfold resume intoPeripheral at e'
    split_ifs at e' with hc
    · have hk := edge_point h (Prod.ext hc rfl : edge (p₀, 1 - i) = (p₀, _))
      have := congrArg (fun w : CloseVertex p₀ × ZMod 4 => w.1) e'
      simp only [Sum.inr.injEq, Subtype.ext_iff, peripheralCrossing, hk] at this
      rw [hq'] at this
      exact (by decide : ∀ i : ZMod 4, Peripheral.crossing (1 - (1 - i + 2)) ≠ Peripheral.crossing i)
        i this
    · exact Sum.inl_ne_inr (congrArg Prod.fst e')
  · have e : closeArc p₀ edge (Sum.inr q, k) =
        (Sum.inr ⟨_, hq⟩, (Peripheral.edge (q.1, k)).2) := by simp [closeArc, hq]
    have back : Peripheral.edge ((Peripheral.edge (q.1, k)).1, (Peripheral.edge (q.1, k)).2) =
        (q.1, k) := peripheral_edge_edge (q.1, k)
    refine ⟨?_, fun e' => ?_⟩
    · rw [e]
      simp only [closeArc, back, q.2, dite_false, Subtype.coe_eta]
    · rw [e] at e'
      obtain ⟨a, b⟩ := Prod.ext_iff.1 e'
      exact Peripheral.isLoopCode.edge_ne (q.1, k)
        (Prod.ext (congrArg Subtype.val (Sum.inr.inj a)) b)

/-- **The closed code is glued from the code and the peripheral code.** -/
theorem isGluedCode_close (h : IsLoopCode p₀ edge low P) :
    IsGluedCode p₀ edge low up P (0 : Fin 5) Peripheral.edge Peripheral.low Peripheral.up
      Peripheral.marked (closeVertex p₀) closeLower closeUpper (closeEdge p₀ edge)
      (closeCirc p₀ low up) (closeMarked p₀ edge P) where
  edge_edge d := by
    simp only [closeEdge, Prod.map_fst, Prod.map_snd, Equiv.symm_apply_apply, id_eq, Prod.mk.eta,
      (closeArc_spec h _).1]
    simp
  edge_left p p' k k' e := by
    simp [closeEdge, closeArc, e, resume, p'.2]
  edge_right q q' k k' e := by
    simp [closeEdge, closeArc, e, q'.2]
  edge_left_right p q k k' j e e' := by
    rw [peripheral_edge_zero, Prod.ext_iff] at e'
    obtain ⟨ha, hb⟩ := e'
    simp only [closeEdge, closeArc, resume, intoPeripheral, Equiv.symm_apply_apply, e, dite_true,
      Prod.map_apply, id_eq]
    rw [show peripheralCrossing (1 - j) = q from Subtype.ext ha, show (2 : ZMod 4) = k' from hb]
  edge_right_left q p k k' j e e' := by
    simp [closeEdge, closeArc, e, e', resume, p.2]
  circ_left p := by simp [closeCirc]
  circ_right q := by simp [closeCirc]
  circ_upper z := by simp [closeCirc]
  mem_left p k := by simp [closeMarked]
  mem_right q k := by simp [closeMarked]

end FloerTheory.BorderedUniqueness.CodeSquare
