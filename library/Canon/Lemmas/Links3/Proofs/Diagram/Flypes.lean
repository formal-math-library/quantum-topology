import Canon.Bridge.Proofs.Diagram.Flype
import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Other.Proofs.Lemmas.Knot.Flyping.CutFlype
import Canon.Other.Proofs.Lemmas.Knot.Flyping.ReducedCode
import Canon.Other.Proofs.Lemmas.Knot.TurnOver

/-!
# Flypes of the two codes of link diagrams

A flype of `Canon.UnorientedDiagram` cuts a code into two tangles and a crossing in a row; the
official flype `Diagram.PD.IsFlype` is given by a closed curve through a crossing and two arcs.  For
connected reduced planar codes the two moves are the same: the closed curve cuts the code into the
two tangles, and the names of the crossings and slots after the two moves correspond.

On codes in several pieces a closed curve through the faces of one piece, as in
`Diagram.PD.IsFlypeVia`, is not enough: a flype by tangles may cut one piece at a crossing and
another one at the two arcs.

## Main results

* `Published3.Links.UnorientedDiagram.isFlype_ofUnoriented_iff`: flypes of connected reduced planar
  codes agree.
* `Published3.Links.UnorientedDiagram.exists_isFlype_and_not_isFlype_ofUnoriented`: a flype of a
  code in two pieces that is not given by a closed curve through the faces of one piece.
-/

namespace Published3.Links.UnorientedDiagram

open Diagram.PD Canon.UnorientedVirtualTangleDiagram

variable {U U' : Canon.UnorientedDiagram}

/-- Darts on one face of the official code are slots on one face of the code. -/
theorem faceAt_eq_of_sameCycle (hp : U.IsPlanar) {a b : (ofUnoriented U hp).Dart}
    (h : ((ofUnoriented U hp).rotPerm * (ofUnoriented U hp).edgePerm).SameCycle a b) :
    U.faceAt a = U.faceAt b := by
  obtain ⟨k, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    exact ih.trans (U.faceAt_turn_edge _).symm

/-- Opposite darts at a crossing of a reduced code do not lie on one face. -/
theorem not_sameCycle_opposite (hp : U.IsPlanar) (hr : U.IsReduced)
    {c : (ofUnoriented U hp).Crossing} {i k : ZMod 4}
    (h : ((ofUnoriented U hp).rotPerm * (ofUnoriented U hp).edgePerm).SameCycle (c, i) (c, k))
    (e : k = i + 2) : False := by
  subst e
  change Fin U.numCrossings at c
  change Fin 4 at i
  have g : U.faceAt (c, i) = U.faceAt (c, i + 2) := faceAt_eq_of_sameCycle hp h
  exact hp.not_faceSetoid_opposite (hr c) i (Quotient.exact g)

/-- `refute_part j f g h` looks in the conjunction `h` for a part that contradicts `f`, which is
about opposite darts at a crossing, or `g`, which says that there are no free circles. -/
local syntax "refute_part " term:max ppSpace term:max ppSpace term:max ppSpace term:max : tactic

local macro_rules
  | `(tactic| refute_part $j $f $g $h) => `(tactic| first
      | exact $f $h (by generalize $j = i; revert i; decide)
      | exact $h $g
      | exact Nat.ne_of_gt $h $g
      | (have h' := ($h).1; refute_part $j $f $g h')
      | (have h' := ($h).2; refute_part $j $f $g h')
      | fail)

/-- The closed curve of an official flype of a connected reduced code runs through the faces of
one piece. -/
theorem exists_isFlypeVia (hc : U.IsConnected) (hr : U.IsReduced) (hp : U.IsPlanar)
    {E : _root_.Diagram.PD} (h : (ofUnoriented U hp).IsFlype E) :
    ∃ (D₁ : _root_.Diagram.PD) (e : (ofUnoriented U hp).Crossing ≃ D₁.Crossing)
      (c : (ofUnoriented U hp).Crossing) (j : ZMod 4) (y₁ y₂ : (ofUnoriented U hp).Dart)
      (S : Finset (ofUnoriented U hp).Crossing),
      (ofUnoriented U hp).IsFlypeVia D₁ e c j y₁ y₂ S ∧ D₁.Iso E := by
  obtain ⟨-, -, D₁, e, c, j, S, hvia, hiso⟩ := h
  have hfree : (ofUnoriented U hp).loops = 0 := Canon.FlypeRow.numFreeCircles_eq_zero hc c
  rcases hvia with ⟨y₁, y₂, h | h⟩ | h
  · exact ⟨D₁, e, c, j, y₁, y₂, S, h, hiso⟩
  · exfalso
    first
      | refute_part j (not_sameCycle_opposite hp hr) hfree h
      | (obtain ⟨_, h⟩ := h; refute_part j (not_sameCycle_opposite hp hr) hfree h)
  · exfalso
    first
      | refute_part j (not_sameCycle_opposite hp hr) hfree h
      | (obtain ⟨_, h⟩ := h; refute_part j (not_sameCycle_opposite hp hr) hfree h)

/-- A flype of a connected reduced planar code is an official flype. -/
theorem isFlype_ofUnoriented (hc : U.IsConnected) (hr : U.IsReduced) (hp : U.IsPlanar)
    (hp' : U'.IsPlanar) (h : U.IsFlype U') :
    (ofUnoriented U hp).IsFlype (ofUnoriented U' hp') := by
  have hc' : U'.IsConnected := (Canon.UnorientedDiagram.IsFlype.isConnected_iff h).1 hc
  obtain ⟨A, C, q, hA, hC, i, i'⟩ := h
  rw [← Canon.FlypeRow.before_eq] at i
  rw [← Canon.FlypeRow.after_eq] at i'
  have hN := i.isPlanar_iff.1 hp
  have hN' := i'.isPlanar_iff.1 hp'
  have hbc := i.isConnected_iff.1 hc
  have hac := i'.isConnected_iff.1 hc'
  obtain ⟨D₁, e, c, j, y₁, y₂, S, hvia, hiso⟩ := exists_isFlypeVia hbc (i.isReduced_iff.1 hr) hN
    (Canon.FlypeRow.isFlype hN hN' hA hC
      (Canon.FlypeRow.rowShape hA hC hbc (i.isReduced_iff.1 hr))
      ((Canon.FlypeRow.numFreeCircles_eq_zero hac (Canon.FlypeRow.mid' A C q)).trans
        (Canon.FlypeRow.numFreeCircles_eq_zero hbc (Canon.FlypeRow.mid A C q)).symm))
  obtain ⟨f, r, hf⟩ := (_root_.Diagram.PD.iso_iff _ _).1 (i.symm.iso_ofUnoriented hN hp)
  obtain ⟨E₁, e', hvia', hiso'⟩ := hvia.of_isIsoVia hf
  exact ⟨(ofUnoriented U hp).planar.out, (ofUnoriented U' hp').planar.out, E₁, e', _, _, _,
    Or.inl ⟨_, _, Or.inl hvia'⟩, hiso'.trans (hiso.trans (i'.symm.iso_ofUnoriented hN' hp'))⟩

section Cut

variable (hp : U.IsPlanar) {c : Fin U.numCrossings} {j : Fin 4}
  {y₁ y₂ : Fin U.numCrossings × Fin 4} {S : Finset (Fin U.numCrossings)}

/-- The slots off the second tangle of an official flype. -/
theorem inSide_eq (hcS : c ∉ S) (z : Fin U.numCrossings × Fin 4) :
    U.inSide c (j + 3) (fun d => !decide (d ∈ S)) z =
      !(ofUnoriented U hp).flypeSide c j S z := by
  obtain ⟨d, s⟩ := z
  have key : ∀ j s : Fin 4, decide (s = j + 3 ∨ s = j + 3 + 1) =
      !(decide (s = j + 1) || decide (s = j + 2)) := by decide
  have hd : ∀ t : Fin 4, decide ((d, s) = (c, t)) = (decide (d = c) && decide (s = t)) := by
    simp
  have h : (ofUnoriented U hp).flypeSide c j S (d, s) =
      (decide (d ∈ S) || (decide (d = c) && decide (s = j + 1)) ||
        (decide (d = c) && decide (s = j + 2))) :=
    congrArg₂ (fun a b => decide (d ∈ S) || a || b) (hd (j + 1)) (hd (j + 2))
  refine Eq.trans ?_ (congrArg (!·) h).symm
  unfold Canon.UnorientedDiagram.inSide
  by_cases h : d = c
  · subst h
    simp [key, hcS]
  · simp [h]

/-- The closed curve of an official flype of a reduced code cuts the code through the crossing and
two edges, with the first tangle on its side. -/
theorem exists_flypeCut (hr : U.IsReduced)
    (h₁ : (ofUnoriented U hp).IsFlypingCircle c j y₁ y₂)
    (h₂ : (ofUnoriented U hp).IsFlypeTangle c j y₁ y₂ S) :
    ∃ C : U.FlypeCut, C.c = c ∧ C.k = j + 3 ∧ (C.side = fun d => !decide (d ∈ S)) ∧
      C.x = U.edge y₂ ∧ C.y = U.edge y₁ ∧ y₂ ≠ U.edge y₁ := by
  obtain ⟨hy, f₁, f₂, f₃⟩ := h₁
  obtain ⟨hcS, hside, hcut⟩ := h₂
  have g₁ : U.faceAt (c, j + 1) = U.faceAt y₁ := faceAt_eq_of_sameCycle hp f₁
  have g₂ : U.faceAt (U.edge y₁) = U.faceAt y₂ := faceAt_eq_of_sameCycle hp f₂
  have g₃ : U.faceAt (U.edge y₂) = U.faceAt (c, j + 3) := faceAt_eq_of_sameCycle hp f₃
  have hne : U.faceAt (c, j + 3) ≠ U.faceAt (c, j + 1) := fun e =>
    hp.not_faceSetoid_opposite (hr c) (j + 1) (Quotient.exact (e.symm.trans (by
      rw [add_assoc]; rfl)))
  have hyy : y₂ ≠ U.edge y₁ := fun e => hne (by rw [← g₃, e, U.edge_edge, g₁])
  obtain ⟨s₁, s₂, s₃, s₄⟩ := (if_neg hyy).mp hcut
  have hin := inSide_eq hp (j := j) hcS
  refine ⟨
    { c := c
      k := j + 3
      side := fun d => !decide (d ∈ S)
      x := U.edge y₂
      y := U.edge y₁
      inSide_x := (hin _).trans (congrArg (!·) s₄)
      inSide_y := (hin _).trans (congrArg (!·) s₃)
      cut_iff := fun z => ?_
      faceAt_x := g₃
      faceAt_turn_x := ?_
      faceAt_turn_y := ?_
      faceAt_ne := ?_ }, rfl, rfl, rfl, rfl, rfl, hyy⟩
  · rw [hin, hin, U.edge_edge, U.edge_edge, ne_eq, Bool.not_inj_iff]
    constructor
    · intro h
      by_contra hz
      push Not at hz
      exact h (hside z hz.2.2.2 hz.2.2.1 hz.2.1 hz.1)
    · rintro (rfl | rfl | rfl | rfl)
      · rw [U.edge_edge]
        exact ne_of_eq_of_ne s₂ (ne_of_ne_of_eq (by decide : true ≠ false) s₄.symm)
      · rw [U.edge_edge]
        exact ne_of_eq_of_ne s₁ (ne_of_ne_of_eq (by decide : true ≠ false) s₃.symm)
      · exact ne_of_eq_of_ne s₄ (ne_of_ne_of_eq (by decide : false ≠ true) s₂.symm)
      · exact ne_of_eq_of_ne s₃ (ne_of_ne_of_eq (by decide : false ≠ true) s₁.symm)
  · rw [← U.faceAt_edge, U.edge_edge, g₂]
  · rw [← U.faceAt_edge, U.edge_edge, ← g₁, add_assoc]
    rfl
  · rw [add_assoc]
    exact hne

end Cut

/-- An official flype of a connected reduced code is a flype. -/
theorem isFlype_of_ofUnoriented (hc : U.IsConnected) (hr : U.IsReduced) (hp : U.IsPlanar)
    (hp' : U'.IsPlanar) (h : (ofUnoriented U hp).IsFlype (ofUnoriented U' hp')) :
    U.IsFlype U' := by
  obtain ⟨D₁, e, c, j, y₁, y₂, S, ⟨h₁, h₂, hover, hedge, hloops⟩, hiso⟩ :=
    exists_isFlypeVia hc hr hp h
  change Fin U.numCrossings ≃ D₁.Crossing at e
  change Fin U.numCrossings at c
  change Fin 4 at j
  change Fin U.numCrossings × Fin 4 at y₁ y₂
  change Finset (Fin U.numCrossings) at S
  obtain ⟨C, hCc, hCk, hCs, hCx, hCy, hyy⟩ := exists_flypeCut hp hr h₁ h₂
  have hcS : c ∉ S := h₂.1
  obtain ⟨i₁, i₂, i₃, i₄, i₅, n₁, n₂, n₃, n₄⟩ := flypeInsert_of_ne (D := ofUnoriented U hp) (j := j)
    (b := (ofUnoriented U hp).flypeSide c j S y₁) h₁.1 hyy
  let F : Fin U.numCrossings × Fin 4 → Fin U.numCrossings × Fin 4 :=
    (ofUnoriented U hp).flypeEdge c j y₁ y₂ ((ofUnoriented U hp).flypeSide c j S y₁)
  let ρ : D₁.Crossing → ZMod 4 := fun x => if e.symm x ∈ S then 3 else 0
  let σ : Fin U.numCrossings × Fin 4 → Fin D₁.numCrossings × Fin 4 :=
    fun z => (e z.1, if z.1 ∈ S then 1 - z.2 else z.2)
  have hσ : ∀ z, D₁.slotAt ρ (σ z) = (e ((ofUnoriented U hp).flypeReflect S z).1,
      ((ofUnoriented U hp).flypeReflect S z).2) := fun z => by
    have hρ : ρ (e z.1) = if z.1 ∈ S then 3 else 0 := by simp only [ρ, Equiv.symm_apply_apply]
    by_cases hz : z.1 ∈ S
    · have hR : (ofUnoriented U hp).flypeReflect S z = (z.1, -(show ZMod 4 from z.2)) := if_pos hz
      have key : ∀ s : ZMod 4, 3 + (ZMod.finEquiv 4) (1 - (show Fin 4 from s)) = -s := by decide
      rw [hR]
      refine Prod.ext rfl ((congrArg₂ (fun a b => a + (ZMod.finEquiv 4) b) (hρ.trans (if_pos hz))
        (if_pos hz)).trans (key z.2))
    · have hR : (ofUnoriented U hp).flypeReflect S z = z := if_neg hz
      rw [hR]
      exact Prod.ext rfl ((congrArg₂ (fun a b => a + (ZMod.finEquiv 4) b) (hρ.trans (if_neg hz))
        (if_neg hz)).trans (zero_add _))
  have hE : ∀ z, (D₁.slotCode ρ).edge (σ z) = σ (F z) := fun z =>
    (D₁.slotAt ρ).injective ((D₁.slotAt_edge ρ _).trans
      ((congrArg D₁.edge (hσ z)).trans ((hedge z).trans (hσ (F z)).symm)))
  have hover' : ∀ x, D₁.isOver (x, 1 + ρ x) = true := fun x => by
    obtain ⟨x, rfl⟩ := e.surjective x
    have key : ∀ b : Bool, (decide ((1 + (if b then 3 else 0) : ZMod 4) = 1 ∨
        (1 + (if b then 3 else 0) : ZMod 4) = 3) == (true != b)) = true := by decide
    have hρ : ρ (e x) = if decide (x ∈ S) then 3 else 0 := by simp [ρ]
    exact (D₁.isOver_eq _ _).trans ((congrArg₂ (fun r b => decide (1 + r = 1 ∨ 1 + r = 3) == b) hρ
      (hover x)).trans (key _))
  have hU' : U'.IsIso (D₁.slotCode ρ) := by
    have h := (ofUnoriented U' hp').isIso_slotCode (ρ := fun _ => 0) fun _ => rfl
    rw [slotCode_zero_ofUnoriented] at h
    exact h.symm.trans (hiso.symm.isIso_toUnoriented.trans (D₁.isIso_slotCode hover'))
  have hfree : U.numFreeCircles = 0 := Canon.FlypeRow.numFreeCircles_eq_zero hc c
  suffices hf : U.IsFlype (D₁.slotCode ρ) by
    obtain ⟨T₁, T₂, p, hT₁, hT₂, i, i'⟩ := hf
    exact ⟨T₁, T₂, p, hT₁, hT₂, i, hU'.trans i'⟩
  subst hCc
  have hside : ∀ d, C.side d = !decide (d ∈ S) := fun d => congrFun hCs d
  have hσ₀ : ∀ z, z.1 ∉ S → σ z = (e z.1, z.2) := fun z hz => Prod.ext rfl (if_neg hz)
  have hσ₁ : ∀ z, z.1 ∈ S → σ z = (e z.1, 1 - z.2) := fun z hz => Prod.ext rfl (if_pos hz)
  have hcut : ∀ z, U.inSide C.c C.k C.side (U.edge z) = U.inSide C.c C.k C.side z →
      (ofUnoriented U hp).flypeInsert j y₁ y₂ ((ofUnoriented U hp).flypeSide C.c j S y₁)
        (.inl z) = .inl (U.edge z) := fun z hz => by
    have hn : ¬ (z = C.x ∨ z = C.y ∨ z = U.edge C.x ∨ z = U.edge C.y) := fun h =>
      (C.cut_iff z).2 h hz
    rw [hCx, hCy, U.edge_edge, U.edge_edge] at hn
    push Not at hn
    exact i₅ z hn.2.2.2 hn.2.1 hn.2.2.1 hn.1
  have hF : ∀ z, z.1 ≠ C.c → (U.edge z).1 ≠ C.c → C.side (U.edge z).1 = C.side z.1 →
      F z = U.edge z := fun z hz hw hs =>
    flypeEdge_eq_of_insert hz (hcut z (by rw [Canon.UnorientedDiagram.inSide,
      Canon.UnorientedDiagram.inSide, if_neg hz, if_neg hw, hs])) (flypeThrough_inl hw)
  have hmem : ∀ z b, z.1 ≠ C.c → U.inSide C.c C.k C.side z = b → decide (z.1 ∈ S) = !b :=
    fun z b hz h => by
      rw [Canon.UnorientedDiagram.inSide, if_neg hz, hside] at h
      rw [← h, Bool.not_not]
  have hat : ∀ (z : Fin U.numCrossings × Fin 4) (a : Fin 4), z.1 ≠ C.c →
      (ofUnoriented U hp).flypeInsert j y₁ y₂ ((ofUnoriented U hp).flypeSide C.c j S y₁)
        (.inl z) = .inr a → (D₁.slotCode ρ).edge (σ z) = (e C.c, a) := fun z a hz h =>
    (hE z).trans ((congrArg σ (flypeEdge_eq_of_insert hz h rfl)).trans (hσ₀ _ hcS))
  have hx₂ : U.edge C.x = y₂ := by rw [hCx, U.edge_edge]
  have hy₁ : U.edge C.y = y₁ := by rw [hCy, U.edge_edge]
  refine C.isFlype (ε := e) hp hfree (hloops.trans hfree) (fun z w hz hz' hw hw' h => ?_)
    (fun z w hz hz' hw hw' h => ?_) (fun hx => ?_) (fun hy => ?_) (fun hx => ?_) (fun hy => ?_)
    fun i hi => ?_
  · subst h
    have h := hE z
    rw [hF z hz hw (hw'.trans hz'.symm), hσ₀ z (by simpa [hside] using hz'),
      hσ₀ _ (by simpa [hside] using hw')] at h
    exact h
  · subst h
    have h := hE z
    rw [hF z hz hw (hw'.trans hz'.symm), hσ₁ z (by simpa [hside] using hz'),
      hσ₁ _ (by simpa [hside] using hw')] at h
    exact h
  · rw [← hσ₀ _ (by simpa using hmem _ _ hx C.inSide_x), hCk, add_assoc]
    exact hat _ _ hx (by rw [hCx]; exact i₄)
  · rw [← hσ₀ _ (by simpa using hmem _ _ hy C.inSide_y), hCk, add_assoc]
    exact hat _ _ hy (by rw [hCy]; exact i₂)
  · rw [← hσ₁ _ (by simpa using hmem _ _ hx C.inSide_edge_x), hCk, add_assoc]
    exact (hat _ _ hx (by rw [hx₂]; exact i₃)).trans (by simp)
  · rw [← hσ₁ _ (by simpa using hmem _ _ hy C.inSide_edge_y), hCk]
    exact hat _ _ hy (by rw [hy₁]; exact i₁)
  · have hi' : i + 2 = C.k + 2 ∨ i + 2 = C.k + 3 := by
      rcases hi with rfl | rfl
      · exact .inl rfl
      · exact .inr (by rw [add_assoc]; rfl)
    obtain ⟨r, hr₁, hr₂, hr₃⟩ : ∃ r, (ofUnoriented U hp).flypeInsert j y₁ y₂
          ((ofUnoriented U hp).flypeSide C.c j S y₁) (.inl (C.c, (i + 2 : Fin 4))) = r ∧
        (ofUnoriented U hp).flypeThrough C.c j y₁ y₂ ((ofUnoriented U hp).flypeSide C.c j S y₁) r =
          r ∧ σ (Sum.elim id (fun a => (C.c, a)) r) = (e (C.reachOut (U.edge (C.c, i + 2))).1,
            (C.reachOut (U.edge (C.c, i + 2))).2) := by
      rcases C.reachOut_edge hp (i + 2) hi' with ⟨hw, hs, h⟩ | ⟨hw, h⟩ | ⟨hw, h⟩ <;> rw [h]
      · have hz : U.inSide C.c C.k C.side (U.edge (C.c, i + 2)) =
            U.inSide C.c C.k C.side (C.c, i + 2) := by
          have key : ∀ k i : Fin 4, i = k + 2 ∨ i = k + 3 → decide (i = k ∨ i = k + 1) = false := by
            decide
          rw [C.inSide_slot, key _ _ hi', Canon.UnorientedDiagram.inSide, if_neg hw, hs]
        exact ⟨_, hcut _ hz, flypeThrough_inl hw,
          hσ₁ (U.edge (C.c, i + 2)) (by simpa [hside] using hs)⟩
      · have hz : ((C.c, i + 2) : Fin U.numCrossings × Fin 4) = y₂ := by
          rw [← hx₂, ← hw, U.edge_edge]
        refine ⟨_, (congrArg _ (congrArg Sum.inl hz)).trans i₃, rfl, (hσ₀ _ hcS).trans ?_⟩
        rw [hCk, add_assoc]
        exact Prod.ext rfl (add_zero j).symm
      · have hz : ((C.c, i + 2) : Fin U.numCrossings × Fin 4) = y₁ := by
          rw [← hy₁, ← hw, U.edge_edge]
        refine ⟨_, (congrArg _ (congrArg Sum.inl hz)).trans i₁, rfl, (hσ₀ _ hcS).trans ?_⟩
        rw [hCk]
        rfl
    rw [← hr₃]
    rcases C.reachIn_edge hp i hi with ⟨hv, hs, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ <;> rw [h]
    · have hz : U.inSide C.c C.k C.side (U.edge (U.edge (C.c, i))) =
          U.inSide C.c C.k C.side (U.edge (C.c, i)) := by
        rw [U.edge_edge, C.inSide_slot, decide_eq_true hi, Canon.UnorientedDiagram.inSide,
          if_neg hv, hs]
      have hi₁ := hcut _ hz
      rw [U.edge_edge] at hi₁
      rw [← hσ₀ _ (by simpa [hside] using hs)]
      exact (hE _).trans (congrArg σ (flypeEdge_eq_of_across hv hi₁ hr₁ hr₂))
    · have hz : U.edge y₂ = (C.c, i) := by rw [← hCx, U.edge.injective hv]
      have hk : C.k + 3 = j + 2 := by rw [hCk, add_assoc]; rfl
      rw [hk, ← hσ₀ (C.c, j + 2) hcS]
      exact (hE _).trans (congrArg σ (flypeEdge_new_eq_of_across
        (n₄.trans (congrArg Sum.inl hz)) hr₁ hr₂))
    · have hz : U.edge y₁ = (C.c, i) := by rw [← hCy, U.edge.injective hv]
      have hk : C.k + 2 = j + 1 := by rw [hCk, add_assoc]; rfl
      rw [hk, ← hσ₀ (C.c, j + 1) hcS]
      exact (hE _).trans (congrArg σ (flypeEdge_new_eq_of_across
        (n₂.trans (congrArg Sum.inl hz)) hr₁ hr₂))

/-- **Flypes agree** on connected reduced planar codes: such a code is carried to another planar
code by a flype exactly when the official code read from it is carried to that of the other by an
official flype. -/
theorem isFlype_ofUnoriented_iff (hc : U.IsConnected) (hr : U.IsReduced) (hp : U.IsPlanar)
    (hp' : U'.IsPlanar) :
    (ofUnoriented U hp).IsFlype (ofUnoriented U' hp') ↔ U.IsFlype U' :=
  ⟨isFlype_of_ofUnoriented hc hr hp hp', isFlype_ofUnoriented hc hr hp hp'⟩

/-- **Flypes differ** on codes in several pieces from those along a closed curve through the faces
of one piece: a flype may move a nugatory crossing from one piece to a free circle, while a flype
along such a curve keeps the number of free circles. -/
theorem exists_isFlype_and_not_isFlype_ofUnoriented :
    ∃ (U U' : Canon.UnorientedDiagram) (hp : U.IsPlanar) (hp' : U'.IsPlanar),
      U.IsFlype U' ∧ ¬ ∃ (D₁ : _root_.Diagram.PD)
        (e : (ofUnoriented U hp).Crossing ≃ D₁.Crossing) (c : (ofUnoriented U hp).Crossing)
        (j : ZMod 4) (y₁ y₂ : (ofUnoriented U hp).Dart)
        (S : Finset (ofUnoriented U hp).Crossing),
        (ofUnoriented U hp).IsFlypeVia D₁ e c j y₁ y₂ S ∧ D₁.Iso (ofUnoriented U' hp') := by
  let X := singleCrossing true
  let A := zeroTangle.renumberEnds (Equiv.addRight 1)
  let C := X.sum A
  have hX : X.IsPlanar := isPlanar_singleCrossing true
  have hA : A.IsPlanar := isPlanar_zeroTangle.renumberEnds_addRight 1
  have hC : C.IsPlanar := hX.sum hA
  have hr := Canon.UnorientedDiagram.isIso_refl
  refine ⟨_, _, ((hA.sum hX).sum hC).numeratorClosure,
    ((hA.sum hC.turnOver).sum hX).numeratorClosure, ⟨A, C, true, hA, hC, hr _, hr _⟩, ?_⟩
  rintro ⟨D₁, e, c, j, y₁, y₂, S, hvia, hiso⟩
  have h : ((A.sum C.turnOver).sum X).numeratorClosure.numFreeCircles =
      ((A.sum X).sum C).numeratorClosure.numFreeCircles := hiso.1.symm.trans hvia.2.2.2.2
  revert h
  decide

end Published3.Links.UnorientedDiagram
