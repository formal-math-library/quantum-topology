import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Lemmas.Diagram.Erase
import Canon.Lemmas.Diagram.MoveComponents

/-!
# Erasing crossings in the two codes of link diagrams

The first and the second Reidemeister move take crossings out of a diagram and let the strands run
straight through the places where they were.  In the official codes `Diagram.PD` the arcs are cut
and joined one crossing after the other; in the codes `Canon.UnorientedDiagram` two ends are joined
when a path through erased crossings alone leads from one to the other.  The two agree, for every
choice of the slot `0` at the crossings.

## Main results

* `Published3.Links.Erasure.isErasure_slotCode`: an official erasure is one of the other codes.
* `Published3.Links.Erasure.erasesVia_of_isErasure`: the converse.
* `Published3.Links.Erasure.erasesVia_ofUnoriented_iff`: the same for planar codes, read as official
  ones.
-/

namespace Published3.Links.Erasure

open Diagram Diagram.PD
open Canon (generatedSetoid)

/-- When a pair of related points is cut out of a pairing of related points, the new pairing joins
related points. -/
theorem rel_detach {α : Type*} [DecidableEq α] (s : Setoid α) {e : α → α} (he : ∀ x, s x (e x))
    {a b : α} (hab : s a b) (x : α) : s x (detach e a b x) := by
  have hswap : ∀ x, s x (Equiv.swap a (e b) x) := fun x => by
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · exact h₁ ▸ s.trans hab (he b)
    · exact h₂ ▸ s.symm (s.trans hab (he b))
    · exact s.refl x
  exact s.trans (hswap x) (s.trans (he _) (hswap _))

variable {P P' : PD} {cs : List P'.Crossing} {f : P.Crossing → P'.Crossing}

/-- Pulling strands straight joins darts between which a path leads through the erased
crossings. -/
theorem rel_straightened (s : Setoid P'.Dart) (he : ∀ d, s d (P'.edge d))
    (ho : ∀ d : P'.Dart, d.1 ∈ cs → s d (P'.opp d)) (d : P'.Dart) :
    s d (P'.straightened cs d) := by
  induction cs generalizing d with
  | nil => exact he d
  | cons c cs ih =>
    have h : ∀ i, s (c, i) (c, i + 2) := fun i => ho (c, i) List.mem_cons_self
    have ih' := ih fun d hd => ho d (List.mem_cons_of_mem _ hd)
    exact rel_detach s (rel_detach s ih' (h 0)) (h 1) d

/-- Away from the erased crossings the strands pulled straight stay away from them. -/
theorem straightened_fst_notMem {d : P'.Dart} (hd : d.1 ∉ cs) : (P'.straightened cs d).1 ∉ cs :=
  fun h => hd <| by
    have h' := P'.straightened_of_mem h (P'.straightened cs d).2
    rw [Prod.mk.eta, P'.straightened_straightened] at h'
    exact h' ▸ h

/-- The paths through the crossings of a list, between darts and between slots. -/
theorem throughSetoid_slotAt (ρ' : P'.Crossing → ZMod 4) (d : P'.Dart) :
    (P'.slotCode ρ').throughSetoid cs.toFinset ((P'.slotAt ρ').symm d)
      ((P'.slotAt ρ').symm (P'.straightened cs d)) := by
  refine rel_straightened (((P'.slotCode ρ').throughSetoid cs.toFinset).comap (P'.slotAt ρ').symm)
    (fun d => .rel _ _ (Or.inl ?_)) (fun d hd => .rel _ _ (Or.inr ?_)) d
  · exact congrArg (fun d => (P'.slotAt ρ').symm (P'.edge d)) ((P'.slotAt ρ').apply_symm_apply d)
  · refine (if_pos (List.mem_toFinset.2 hd)).trans ((P'.slotAt ρ').injective ?_)
    exact (P'.slotAt_opposite ρ' _).trans
      ((congrArg P'.opp ((P'.slotAt ρ').apply_symm_apply d)).trans
        ((P'.slotAt ρ').apply_symm_apply _).symm)

/-- **An official erasure is an erasure of the other codes**: when the crossings of a list are
erased from `P'`, and the slots are counted from corresponding darts, the code of `P` is that of
`P'` with these crossings erased. -/
theorem isErasure_slotCode (hcs : cs.Nodup) {r : P.Crossing → ZMod 4} (h : P'.ErasesVia cs P f r)
    (ρ' : P'.Crossing → ZMod 4) :
    (P'.slotCode ρ').IsErasure cs.toFinset (P.slotCode fun x => ρ' (f x) - r x) f := by
  have hm : ∀ x : Fin P.numCrossings × Fin 4, P'.slotAt ρ' (Prod.map f id x) =
      (f (P.slotAt (fun x => ρ' (f x) - r x) x).1,
        (P.slotAt (fun x => ρ' (f x) - r x) x).2 + r (P.slotAt (fun x => ρ' (f x) - r x) x).1) :=
    fun x => Prod.ext rfl (by simp [slotAt]; ring)
  refine ⟨h.2.1, fun c => ?_, fun x => ?_, ?_⟩
  · rw [List.mem_toFinset, h.2.2.1]
    simp
  · refine (Canon.UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_
    have key := throughSetoid_slotAt (cs := cs) ρ' (P'.slotAt ρ' (Prod.map f id x))
    rw [Equiv.symm_apply_apply] at key
    refine (congrArg _ ?_).mp key
    refine (Equiv.symm_apply_eq _).2 (Eq.trans ?_ (hm _).symm)
    refine (congrArg (P'.straightened cs) (hm x)).trans ((h.2.2.2.1 _ _).trans ?_)
    exact congrArg (fun d : P.Dart => (f d.1, d.2 + r d.1)) 
      (P.slotAt_edge (fun x => ρ' (f x) - r x) x).symm
  · exact (P.numComponents_slotCode _).trans
      ((h.numComponents_eq hcs).trans (P'.numComponents_slotCode _).symm)

/-- The slots counted from a dart of the lower strand lie on the upper strand exactly when they are
odd. -/
theorem isOver_slotAt {ρ : P.Crossing → ZMod 4} (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true)
    (x : Fin P.numCrossings × Fin 4) :
    P.isOver (P.slotAt ρ x) = decide (x.2 = 1 ∨ x.2 = 3) := by
  have key : ∀ (b : Bool) (r : ZMod 4) (s : Fin 4), (decide (1 + r = 1 ∨ 1 + r = 3) == b) = true →
      (decide (r + (ZMod.finEquiv 4) s = 1 ∨ r + (ZMod.finEquiv 4) s = 3) == b) =
        decide (s = 1 ∨ s = 3) := by decide
  exact (P.isOver_eq _ _).trans (key _ _ _ ((P.isOver_eq _ _).symm.trans (hρ x.1)))

/-- **An erasure of the other codes is an official one**, when the slots of both codes are counted
from darts of the lower strands. -/
theorem erasesVia_of_isErasure (hcs : cs.Nodup) {ρ : P.Crossing → ZMod 4}
    {ρ' : P'.Crossing → ZMod 4} (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true)
    (hρ' : ∀ c, P'.isOver (c, 1 + ρ' c) = true)
    (h : (P'.slotCode ρ').IsErasure cs.toFinset (P.slotCode ρ) f) :
    P'.ErasesVia cs P f fun x => ρ' (f x) - ρ x := by
  have hm : ∀ x : Fin P.numCrossings × Fin 4, ((f (P.slotAt ρ x).1,
      (P.slotAt ρ x).2 + (ρ' (f (P.slotAt ρ x).1) - ρ (P.slotAt ρ x).1)) : P'.Dart) =
        P'.slotAt ρ' (Prod.map f id x) :=
    fun x => Prod.ext rfl (by simp [slotAt]; ring)
  have hmem : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b := fun b => by
    have := h.mem_range b
    rw [List.mem_toFinset] at this
    simpa using (not_congr this).symm
  have hedge : ∀ x i, P'.straightened cs (f x, i + (ρ' (f x) - ρ x)) =
      (f (P.edge (x, i)).1,
        (P.edge (x, i)).2 + (ρ' (f (P.edge (x, i)).1) - ρ (P.edge (x, i)).1)) := by
    intro x i
    obtain ⟨z, hz⟩ := (P.slotAt ρ).surjective (x, i)
    have hz' := hm z
    rw [hz] at hz'
    rw [hz', ← hz]
    have hout : (P'.slotAt ρ' (Prod.map f id z)).1 ∉ cs := fun hc =>
      h.apply_not_mem z.1 (List.mem_toFinset.2 hc)
    obtain ⟨y, hy⟩ := (h.mem_range_map ((P'.slotAt ρ').symm
      (P'.straightened cs (P'.slotAt ρ' (Prod.map f id z))))).2 fun hc =>
        straightened_fst_notMem hout (List.mem_toFinset.1 hc)
    have hrel := throughSetoid_slotAt (cs := cs) ρ' (P'.slotAt ρ' (Prod.map f id z))
    rw [Equiv.symm_apply_apply, ← hy] at hrel
    have hyz : y ≠ z := fun hyz => by
      subst hyz
      exact P'.straightened_ne cs _ ((Equiv.eq_symm_apply _).1 hy).symm
    have he := h.edge_eq hyz hrel
    refine ((Equiv.eq_symm_apply _).1 hy).symm.trans ((hm y).symm.trans ?_)
    exact congrArg (fun d : P.Dart => ((f d.1, d.2 + (ρ' (f d.1) - ρ d.1)) : P'.Dart))
      ((congrArg (P.slotAt ρ) he).symm.trans (P.slotAt_edge ρ z))
  have hover : ∀ x i, P'.isOver (f x, i + (ρ' (f x) - ρ x)) = P.isOver (x, i) := by
    intro x i
    obtain ⟨z, hz⟩ := (P.slotAt ρ).surjective (x, i)
    have hz' := hm z
    rw [hz] at hz'
    rw [hz', ← hz, isOver_slotAt hρ, isOver_slotAt hρ']
    rfl
  refine ⟨?_, h.1, hmem, hedge, hover⟩
  have h₁ : ({ P with loops := P'.loops + P'.closedStrands cs } : PD).numComponentsB =
      P'.numComponentsB :=
    ErasesVia.numComponents_eq (D := { P with loops := P'.loops + P'.closedStrands cs }) hcs
      ⟨rfl, h.1, hmem, hedge, hover⟩
  have h₂ : P.numComponentsB = P'.numComponentsB :=
    (P.numComponents_slotCode ρ).symm.trans
      (h.numComponents_eq.trans (P'.numComponents_slotCode ρ'))
  exact (Nat.add_left_cancel (h₁.trans h₂.symm)).symm

/-! ### Planar codes -/

variable {D D' : Canon.UnorientedDiagram} {hD : D.IsPlanar} {hD' : D'.IsPlanar}

/-- The upper strand of a planar code lies on the odd slots. -/
theorem isOver_ofUnoriented (c : Fin D.numCrossings) :
    (ofUnoriented D hD).isOver (c, 1 + 0) = true := rfl

/-- Erasures of planar codes do not change when the codes are read as official ones and back. -/
theorem isErasure_slotCode_zero_iff {S : Finset (Fin D'.numCrossings)}
    {e : Fin D.numCrossings → Fin D'.numCrossings} :
    ((ofUnoriented D' hD').slotCode fun _ => 0).IsErasure S
      ((ofUnoriented D hD).slotCode fun _ => 0) e ↔ D'.IsErasure S D e := by
  have hE : ∀ (E : Canon.UnorientedDiagram) (h : E.IsPlanar),
      ((ofUnoriented E h).slotCode fun _ => 0).edge = E.edge := fun E h => by
    have hm : ∀ x, (ofUnoriented E h).slotAt (fun _ => 0) x = x :=
      fun x => Prod.ext rfl (zero_add _)
    exact Equiv.ext fun x => (Equiv.symm_apply_eq _).2
      ((congrArg E.edge (hm x)).trans (hm (E.edge x)).symm)
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (forall_congr' fun x => ?_) ?_))
  · rw [hE, hE]
    rfl
  · rw [slotCode_zero_ofUnoriented, slotCode_zero_ofUnoriented]

/-- **Erasures of planar codes are official erasures**, when the codes are read as official ones. -/
theorem erasesVia_ofUnoriented_iff {cs : List (Fin D'.numCrossings)} (hcs : cs.Nodup)
    {e : Fin D.numCrossings → Fin D'.numCrossings} :
    (ofUnoriented D' hD').ErasesVia cs (ofUnoriented D hD) e (fun _ => 0) ↔
      D'.IsErasure cs.toFinset D e := by
  rw [← isErasure_slotCode_zero_iff (hD := hD) (hD' := hD')]
  exact ⟨fun h => isErasure_slotCode hcs h fun _ => 0,
    erasesVia_of_isErasure hcs isOver_ofUnoriented isOver_ofUnoriented⟩

end Published3.Links.Erasure
