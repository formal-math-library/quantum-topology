/-
Gates stay when other beta edges are pushed.
-/
import Canon.Bridge.Proofs.Sutured.Nice.LineIso
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Gate

/-!
# Fingers around a gate

A free beta edge off a gate is pushed across an alpha edge in an unmarked face off the gate.  Then
the gate stays as it is.

## Main results

* `FurtherProofs.BorderedSlides.IsGate.poke`: the gate stays.
* `FurtherProofs.BorderedSlides.IsGate.linesPoke`: the map in which it is marked.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push LineMap.poke

variable {L : LineMap} {t s a : L.toMap.Dart}

/-- The ends of an edge are on the same lines. -/
theorem IsFreeLine.alphaEnd_mem {c : Set L.toMap.Dart} (hc : IsFreeLine L c)
    (q : Fin 1 × Bool × Bool) : alphaEnd (fun _ : Fin 1 => a) q ∈ c ↔ a ∈ c := by
  obtain ⟨i, _ | _, _ | _⟩ := q <;> simp [alphaEnd, hc.sA_mem, hc.fA_mem]

/-- Free lines stay free. -/
theorem IsFreeLine.poke {c : Set L.toMap.Dart} (hc : IsFreeLine L c)
    (h : L.toMap.CanPush s fun _ : Fin 1 => a) :
    IsFreeLine (L.poke h) {x | Sum.elim (· ∈ c) (fun _ => a ∈ c) x} where
  sA_mem {x} := by
    rcases x with x | ⟨i, e, f, _ | _⟩
    · by_cases hx : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = x
      · obtain ⟨⟨i, e, f⟩, rfl⟩ := hx
        rw [show (L.poke h).toMap.sA (.inl (alphaEnd (fun _ : Fin 1 => a) (i, e, f))) =
          .inr (i, e, f, false) from push_sA_alphaEnd h i e f]
        exact (hc.alphaEnd_mem _).symm
      · rw [show (L.poke h).toMap.sA (.inl x) = .inl (L.toMap.sA x) from push_sA_inl h hx]
        exact hc.sA_mem
    · exact hc.alphaEnd_mem _
    · exact Iff.rfl
  fA_mem {x} := by
    rcases x with x | x
    exacts [hc.fA_mem, Iff.rfl]
  fB_mem {x} := by
    rcases x with x | x
    exacts [hc.fB_mem, Iff.rfl]
  free {x} hx := by
    rcases x with x | x
    exacts [hc.free hx, id]

/-- An edge off a gate has its ends off it. -/
theorem HasTip.not_betaEnd_of_notMem {M : SquareMap} {t s x : M.Dart} (hg : HasTip M t)
    (h1 : s ∉ gate M t) (h2 : M.fB s ∉ gate M t) (hx : x ∈ gate M t) :
    ¬ ∃ q, betaEnd s q = x := by
  rintro ⟨⟨_ | _, _ | _⟩, rfl⟩
  · exact h1 (hg.sB_mem_gate.1 hx)
  · refine h2 (hg.sB_mem_gate.1 ?_)
    rw [M.sB_fB]
    exact hx
  · exact h1 hx
  · exact h2 hx

namespace IsGate

variable (hg : IsGate L t)
include hg

/-- What can be pushed off the gate can be pushed. -/
theorem canPush (h : hg.lines.toMap.CanPush s fun _ : Fin 1 => a) :
    L.toMap.CanPush s fun _ : Fin 1 => a where
  parity_eq := h.parity_eq
  separated := h.separated
  not_marked := fun hm => h.not_marked (.inl hm)
  not_marked_near i := fun hm => h.not_marked_near i (.inl hm)
  not_marked_far i := i.elim0

variable (h : hg.lines.toMap.CanPush s fun _ : Fin 1 => a) (hs : ¬ hg.lines.fixedB s)

include h in
/-- The edge that is crossed is off the gate. -/
theorem not_alphaEnd {x : L.toMap.Dart} (hx : x ∈ gate L.toMap t) :
    ¬ ∃ q, alphaEnd (fun _ : Fin 1 => a) q = x := by
  have h1 : ¬ (L.toMap.marked a ∨ a ∈ gate L.toMap t) := h.not_marked_near 0
  have h2 : L.toMap.fA a ∉ gate L.toMap t := fun h' => h1 (hg.marked_or_mem h')
  rintro ⟨⟨i, _ | _, _ | _⟩, rfl⟩
  · exact h1 (.inr hx)
  · exact h2 hx
  · exact h1 (.inr (sA_mem_gate.1 hx))
  · refine h2 (sA_mem_gate.1 ?_)
    rw [L.toMap.sA_fA]
    exact hx

include hs in
/-- The edge that is pushed is off the gate. -/
theorem not_betaEnd {x : L.toMap.Dart} (hx : x ∈ gate L.toMap t) :
    ¬ ∃ q, betaEnd s q = x :=
  hg.not_betaEnd_of_notMem (fun h' => hs (.inr (.inl h'))) (fun h' => hs (.inr (.inr h'))) hx

/-- The alpha edges of the gate stay. -/
theorem sA_inl {x : L.toMap.Dart} (hx : x ∈ gate L.toMap t) :
    (L.poke (hg.canPush h)).toMap.sA (.inl x) = .inl (L.toMap.sA x) :=
  push_sA_inl (hg.canPush h) (hg.not_alphaEnd h hx)

include hs in
/-- The beta edges of the gate stay. -/
theorem sB_inl {x : L.toMap.Dart} (hx : x ∈ gate L.toMap t) :
    (L.poke (hg.canPush h)).toMap.sB (.inl x) = .inl (L.toMap.sB x) :=
  push_sB_inl (hg.canPush h) (hg.not_betaEnd hs hx)

include hs in
/-- The darts of the gate stay. -/
theorem gate_poke :
    gate (L.poke (hg.canPush h)).toMap (.inl t) = Sum.inl '' gate L.toMap t := by
  have h1 : (L.poke (hg.canPush h)).toMap.sB (.inl t) = .inl (L.toMap.sB t) :=
    hg.sB_inl h hs (by simp [gate])
  have h2 : (L.poke (hg.canPush h)).toMap.sA (.inl t) = .inl (L.toMap.sA t) :=
    hg.sA_inl h (by simp [gate])
  have h3 : (L.poke (hg.canPush h)).toMap.sA (.inl (L.toMap.sB t)) =
      .inl (L.toMap.sA (L.toMap.sB t)) := hg.sA_inl h (by simp [gate])
  have h4 : (L.poke (hg.canPush h)).toMap.sA (.inl (L.toMap.fA (L.toMap.sB t))) =
      .inl (L.toMap.sA (L.toMap.fA (L.toMap.sB t))) := hg.sA_inl h (by simp [gate])
  have h5 : ∀ x, (L.poke (hg.canPush h)).toMap.fA (.inl x) = .inl (L.toMap.fA x) := fun _ => rfl
  simp only [gate, h1, h2, h3, h4, h5, Set.image_insert_eq, Set.image_singleton]

include hs in
/-- **A gate stays** when a beta edge off it is pushed. -/
theorem poke : IsGate (L.poke (hg.canPush h)) (.inl t) := by
  have h1 : (L.poke (hg.canPush h)).toMap.sB (.inl t) = .inl (L.toMap.sB t) :=
    hg.sB_inl h hs (by simp [gate])
  have h2 : (L.poke (hg.canPush h)).toMap.sA (.inl t) = .inl (L.toMap.sA t) :=
    hg.sA_inl h (by simp [gate])
  have h3 : (L.poke (hg.canPush h)).toMap.sA (.inl (L.toMap.sB t)) =
      .inl (L.toMap.sA (L.toMap.sB t)) := hg.sA_inl h (by simp [gate])
  have h5 : ∀ x, (L.poke (hg.canPush h)).toMap.fA (.inl x) = .inl (L.toMap.fA x) := fun _ => rfl
  have h6 : ∀ x, (L.poke (hg.canPush h)).toMap.fB (.inl x) = .inl (L.toMap.fB x) := fun _ => rfl
  obtain ⟨c, hc, hu, ht⟩ := hg.exists_line
  exact
    { square := by
        rw [h2, h1, h3, hg.sB_inl h hs (by simp [gate]), hg.square]
      tip := by
        rw [h1, h5, hg.sA_inl h (by simp [gate]), hg.sB_inl h hs (by simp [gate]), hg.tip]
      fB_ne := by
        rw [h1, h3, h6]
        exact fun e => hg.fB_ne (Sum.inl_injective e)
      not_marked := hg.not_marked
      not_marked_tip := by
        rw [h1]
        exact hg.not_marked_tip
      marked := hg.marked
      exists_line := ⟨_, hc.poke _, h1 ▸ hu, ht⟩ }

include hs in
/-- The old darts of the gate. -/
theorem inl_mem_gate {x : L.toMap.Dart} :
    .inl x ∈ gate (L.poke (hg.canPush h)).toMap (.inl t) ↔ x ∈ gate L.toMap t := by
  rw [hg.gate_poke h hs]
  exact Sum.inl_injective.mem_set_image

include hs in
/-- No new dart is in the gate. -/
theorem inr_notMem_gate (x : Fin 1 × Bool × Bool × Bool) :
    .inr x ∉ gate (L.poke (hg.canPush h)).toMap (.inl t) := by
  rw [hg.gate_poke h hs]
  rintro ⟨y, -, hy⟩
  exact Sum.inl_ne_inr hy

/-- The map in which the gate is marked after the finger. -/
def linesPoke : (hg.poke h hs).lines.Iso (hg.lines.poke h) where
  toEquiv := Equiv.refl _
  sA := by rintro (x | ⟨i, e, f, _ | _⟩) <;> rfl
  sB := by rintro (x | ⟨i, e, _ | _, k⟩) <;> rfl
  fA := by rintro (x | ⟨i, e, f, k⟩) <;> rfl
  fB := by rintro (x | ⟨i, e, f, k⟩) <;> rfl
  parity := by rintro (x | ⟨i, e, f, k⟩) <;> rfl
  marked := by
    have h1 : L.toMap.fB s ∉ gate L.toMap t := fun h' => hs (.inr (.inr h'))
    have h2 : L.toMap.fA a ∉ gate L.toMap t := fun h' => h.not_marked_near 0 (hg.marked_or_mem h')
    rintro (x | x)
    · exact or_congr_right (hg.inl_mem_gate h hs).symm
    · refine Iff.trans ?_ (or_iff_left (hg.inr_notMem_gate h hs x)).symm
      obtain ⟨i, e, _ | _, _ | _⟩ := x
      exacts [Iff.rfl, and_congr_right fun _ => or_iff_left h1, or_iff_left h2, Iff.rfl]
  fixedA := by rintro (x | ⟨i, e, f, k⟩) <;> exact Iff.rfl
  fixedB := by
    rintro (x | x)
    · exact or_congr_right (or_congr (hg.inl_mem_gate h hs).symm (hg.inl_mem_gate h hs).symm)
    · exact (or_iff_left (not_or.2 ⟨hg.inr_notMem_gate h hs x, hg.inr_notMem_gate h hs _⟩)).symm

end IsGate

end FurtherProofs.BorderedSlides
