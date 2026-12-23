import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Links2.Proofs.Diagram.UnorientedCode

/-!
# Erasing crossings of a code

Erasing crossings of a link diagram, the strands running straight through the places where they
were, is described twice. `Canon.UnorientedDiagram.IsErasure` says that two slots of the smaller
code share an edge when a path through erased crossings joins them, and that the number of
components stays; `Diagram.PD.ErasesVia` cuts the erased crossings out of the arcs one after the
other and counts the strands that close up. The two descriptions agree.

## Main results

* `Published2.Links.Diagram.erasesVia_zero_iff`: they agree crossing by crossing and slot by slot.
* `Published2.Links.Diagram.erases_iff`: up to a relabelling of the smaller code.
-/

namespace Published2.Links.Diagram

open _root_.Diagram PD

section Code

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar)

/-- The number of components of an unoriented code is that of the labelled code. -/
theorem numComponentsB_ofUnoriented : (ofUnoriented D h).numComponentsB = D.numComponents := by
  rw [← numComponents_slotCode _ fun _ => 0, slotCode_zero_ofUnoriented]

/-- The over strands lie on the odd slots. -/
theorem isOver_ofUnoriented (d : (ofUnoriented D h).Dart) :
    (ofUnoriented D h).isOver d = decide (d.2 = 1 ∨ d.2 = 3) := by
  simp [ofUnoriented, overOfOdd]

end Code

/-- Pulling strands straight joins two darts only along arcs and across the given crossings. -/
theorem rel_straightened {P : PD} (R : Setoid P.Dart) (he : ∀ d, R d (P.edge d))
    {cs : List P.Crossing} (ho : ∀ d, d.1 ∈ cs → R d (P.opp d)) (d : P.Dart) :
    R d (P.straightened cs d) := by
  have key : ∀ {e : P.Dart → P.Dart}, (∀ x, R x (e x)) → ∀ {a b : P.Dart}, R a b →
      ∀ x, R x (detach e a b x) := by
    intro e hR a b hab x
    have hs : ∀ y, R y (Equiv.swap a (e b) y) := by
      intro y
      have h := R.trans' hab (hR b)
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · exact h1 ▸ h
      · exact h2 ▸ R.symm' h
      · exact R.refl' y
    exact R.trans' (hs x) (R.trans' (hR _) (hs _))
  induction cs generalizing d with
  | nil => exact he d
  | cons c cs ih =>
    refine key (key (fun x => ih (fun d hd => ho d (List.mem_cons_of_mem _ hd)) x)
      (ho (c, 0) List.mem_cons_self)) (ho (c, 1) List.mem_cons_self) d

variable {L K : Canon.UnorientedDiagram} (hL : L.IsPlanar) (hK : K.IsPlanar)
  {cs : List (Fin L.numCrossings)} {f : Fin K.numCrossings → Fin L.numCrossings}

/-- The arcs pulled straight through the erased crossings are the edges of the erased code. -/
theorem straightened_of_isErasure (h : L.IsErasure cs.toFinset K f)
    (x : Fin K.numCrossings × Fin 4) :
    (ofUnoriented L hL).straightened cs (Prod.map f id x) = Prod.map f id (K.edge x) := by
  let P := ofUnoriented L hL
  let y : P.Dart := P.straightened cs (Prod.map f id x)
  have hy : P.straightened cs y = Prod.map f id x := P.straightened_straightened cs _
  have hmem : y.1 ∉ cs.toFinset := fun hc => by
    have h1 : P.straightened cs y = (y.1, y.2 + 2) :=
      P.straightened_of_mem (List.mem_toFinset.1 hc) y.2
    have h2 : y.1 = f x.1 := congrArg Prod.fst (h1.symm.trans hy)
    exact h.apply_not_mem x.1 (h2 ▸ hc)
  obtain ⟨z, hz⟩ := (h.mem_range_map y).2 hmem
  have hrel : L.throughSetoid cs.toFinset (Prod.map f id x) y :=
    rel_straightened (P := P) (L.throughSetoid cs.toFinset) (fun _ => .rel _ _ (Or.inl rfl))
      (fun d hd => .rel _ _ (Or.inr (if_pos (List.mem_toFinset.2 hd)))) _
  have hne : z ≠ x := fun hzx => P.straightened_ne cs y (hy.trans (hzx ▸ hz))
  rw [h.edge_eq hne (hz ▸ hrel)]
  exact hz.symm

/-- **Erasing crossings.** For planar codes the two descriptions of the erasure of a list of
crossings agree, the slots of the remaining crossings being matched without a turn. -/
theorem erasesVia_zero_iff (hcs : cs.Nodup) :
    (ofUnoriented L hL).ErasesVia cs (ofUnoriented K hK) f (fun _ => 0) ↔
      L.IsErasure cs.toFinset K f := by
  have hmem : (∀ b, b ∈ cs ↔ ∀ x, f x ≠ b) ↔ ∀ b, b ∈ Set.range f ↔ b ∉ cs.toFinset :=
    forall_congr' fun b => by rw [List.mem_toFinset, Set.mem_range, ← not_exists]; tauto
  constructor
  · intro h
    have hc := h.numComponents_eq hcs
    obtain ⟨-, hf, hm, hedge, -⟩ := h
    refine ⟨hf, hmem.1 hm, fun x => ?_, ?_⟩
    · refine (Canon.UnorientedDiagram.mem_closureUnder_passThrough_iff _ _).2 ?_
      have h1 := rel_straightened (P := ofUnoriented L hL) (L.throughSetoid cs.toFinset)
        (fun _ => .rel _ _ (Or.inl rfl)) (cs := cs)
        (fun d hd => .rel _ _ (Or.inr (if_pos (List.mem_toFinset.2 hd)))) (Prod.map f id x)
      have h2 : (ofUnoriented L hL).straightened cs (Prod.map f id x) =
          Prod.map f id (K.edge x) :=
        (congrArg (fun i : ZMod 4 => (ofUnoriented L hL).straightened cs (f x.1, i))
          (add_zero (M := ZMod 4) x.2)).symm.trans
            ((hedge x.1 x.2).trans (Prod.ext rfl (add_zero (M := ZMod 4) _)))
      exact (congrArg (L.throughSetoid cs.toFinset (Prod.map f id x)) h2).mp h1
    · rwa [numComponentsB_ofUnoriented, numComponentsB_ofUnoriented] at hc
  · intro h
    have hedge : ∀ (x : (ofUnoriented K hK).Crossing) (i : ZMod 4),
        (ofUnoriented L hL).straightened cs (f x, i + 0) =
          (f ((ofUnoriented K hK).edge (x, i)).1, ((ofUnoriented K hK).edge (x, i)).2 + 0) :=
      fun x i => by
        rw [add_zero, add_zero]
        exact straightened_of_isErasure hL h (x, i)
    have hover : ∀ (x : (ofUnoriented K hK).Crossing) (i : ZMod 4),
        (ofUnoriented L hL).isOver (f x, i + 0) = (ofUnoriented K hK).isOver (x, i) :=
      fun x i => by rw [add_zero, isOver_ofUnoriented, isOver_ofUnoriented]
    refine ⟨?_, h.injective, hmem.2 h.mem_range, hedge, hover⟩
    -- the code with the right number of loops has the same number of components
    let K₁ : PD := { ofUnoriented K hK with
      loops := (ofUnoriented L hL).loops + (ofUnoriented L hL).closedStrands cs }
    have h1 : (ofUnoriented L hL).ErasesVia cs K₁ f fun _ => 0 :=
      ⟨rfl, h.injective, hmem.2 h.mem_range, hedge, hover⟩
    have h2 : K₁.numComponentsB = (ofUnoriented K hK).numComponentsB := by
      rw [h1.numComponents_eq hcs, numComponentsB_ofUnoriented, numComponentsB_ofUnoriented,
        h.numComponents_eq]
    exact (Nat.add_left_cancel h2).symm

/-- A code with crossings erased may be relabelled. -/
theorem ErasesVia.comp_isIsoVia {D' D D₁ : PD} {cs : List D'.Crossing}
    {f : D.Crossing → D'.Crossing} {r : D.Crossing → ZMod 4} (h : D'.ErasesVia cs D f r)
    {e : D.Crossing ≃ D₁.Crossing} {q : D.Crossing → ZMod 4} (he : D.IsIsoVia D₁ e q) :
    D'.ErasesVia cs D₁ (f ∘ e.symm) fun y => r (e.symm y) - q (e.symm y) := by
  obtain ⟨hl, hf, hm, hedge, hover⟩ := h
  obtain ⟨hl', hedge', hover'⟩ := he
  refine ⟨hl'.symm.trans hl, hf.comp e.symm.injective, fun b => (hm b).trans
    ⟨fun hb y => hb _, fun hb x => by simpa using hb (e x)⟩, fun y i => ?_, fun y i => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    have h1 := hedge x (i - q x)
    have h2 := hedge' x (i - q x)
    rw [sub_add_cancel] at h2
    simp only [h2, Function.comp_apply, e.symm_apply_apply]
    rw [show i + (r x - q x) = i - q x + r x by ring, h1]
    exact Prod.ext rfl (by ring)
  · obtain ⟨x, rfl⟩ := e.surjective y
    have h1 := hover x (i - q x)
    have h2 := hover' x (i - q x)
    rw [sub_add_cancel] at h2
    simp only [h2, Function.comp_apply, e.symm_apply_apply]
    rw [show i + (r x - q x) = i - q x + r x by ring, h1]

/-- Turning the slots of some crossings by a half turn gives an isomorphic code. -/
theorem isIso_rotate_of_even (K : Canon.UnorientedDiagram) {k : Fin K.numCrossings → Fin 4}
    (hk : ∀ c, k c = 0 ∨ k c = 2) : K.IsIso (K.rotate k) := by
  refine ⟨rfl, Equiv.refl _, fun c => decide (k c = 2), ?_⟩
  intro φ x
  have hφ : ∀ x, φ x = (K.rotateSlots k).symm x := fun x => by
    refine Prod.ext rfl ?_
    show x.2 + (if decide (k x.1 = 2) = true then 2 else 0) = x.2 - k x.1
    rcases hk x.1 with h | h <;> simp [h]
    generalize x.2 = s
    revert s
    decide
  rw [hφ, hφ]
  show _ = (K.rotateSlots k).symm (K.edge (K.rotateSlots k ((K.rotateSlots k).symm x)))
  rw [Equiv.apply_symm_apply]

/-- **Erasing crossings up to a relabelling.** The labelled code read from `K` arises from that of
`L` by the erasure of a list of crossings exactly when a code isomorphic to `K` arises from `L`. -/
theorem erases_iff (hcs : cs.Nodup) :
    (ofUnoriented L hL).Erases cs (ofUnoriented K hK) ↔
      ∃ (K₁ : Canon.UnorientedDiagram) (f : Fin K₁.numCrossings → Fin L.numCrossings),
        K₁.IsIso K ∧ L.IsErasure cs.toFinset K₁ f := by
  constructor
  · rintro ⟨f, r, h⟩
    have hr : ∀ c, r c = 0 ∨ r c = 2 := fun c => by
      have h1 := h.2.2.2.2 c 1
      rw [isOver_ofUnoriented, isOver_ofUnoriented] at h1
      have key : ∀ s : ZMod 4, decide (1 + s = 1 ∨ 1 + s = 3) =
        decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) → s = 0 ∨ s = 2 := by decide
      exact key _ h1
    let K₁ := K.rotate r
    have hiso : K.IsIso K₁ := isIso_rotate_of_even K hr
    have hK₁ : K₁.IsPlanar := hiso.isPlanar_iff.1 hK
    have hvia : (ofUnoriented K hK).IsIsoVia (ofUnoriented K₁ hK₁) (Equiv.refl _) r := by
      have h2 : ∀ (i : ZMod 4) c, i + r c + r c = i := fun i c => by
        rw [add_assoc]
        rcases hr c with h | h <;> rw [h] <;> exact add_zero i
      refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
      · have h3 : (ofUnoriented K₁ hK₁).edge (c, i + r c) =
            (((ofUnoriented K hK).edge (c, i + r c + r c)).1,
              ((ofUnoriented K hK).edge (c, i + r c + r c)).2 -
                r ((ofUnoriented K hK).edge (c, i + r c + r c)).1) := rfl
        rw [h2] at h3
        exact h3.trans (Prod.ext rfl (sub_eq_iff_eq_add.2 (h2 _ _).symm))
      · rw [isOver_ofUnoriented, isOver_ofUnoriented]
        have key : ∀ i s : ZMod 4, s = 0 ∨ s = 2 →
          decide (i + s = 1 ∨ i + s = 3) = decide (i = 1 ∨ i = 3) := by decide
        exact key i _ (hr c)
    have h3 := ErasesVia.comp_isIsoVia h hvia
    simp only [sub_self] at h3
    exact ⟨K₁, f, hiso.symm, (erasesVia_zero_iff hL hK₁ hcs).1 h3⟩
  · rintro ⟨K₁, f, hiso, h⟩
    have hK₁ : K₁.IsPlanar := hiso.isPlanar_iff.2 hK
    obtain ⟨e, q, he⟩ := (iso_iff _ _).1 (hiso.iso_ofUnoriented hK₁ hK)
    exact ⟨_, _, ErasesVia.comp_isIsoVia ((erasesVia_zero_iff hL hK₁ hcs).2 h) he⟩

end Published2.Links.Diagram
