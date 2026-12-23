/-
The space of the fixed stable maps with boundary.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedFixed

/-!
# The space of the fixed maps with boundary

A stable map with boundary that the circle fixes varies with its closed part alone.  So these maps
have the topology of the closed fixed maps to which the discs are joined.

## Main definitions

* `GromovWitten.FixedMaps.joinFixedHomeomorph`: the closed fixed maps and those with discs.
-/

open Set Topology

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ} {ε : ℝ}

/-- The fixed maps with boundary have the topology of the closed maps to which the discs are
joined. -/
instance : TopologicalSpace (BorderedMap.fixedLocus P Q ε g n d μ) :=
  ⨆ (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j),
    .coinduced (joinFixed ε hP hQ hPQ hμ) inferInstance

theorem isOpen_borderedFixedLocus_iff (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (hμ : ∀ j, 0 < μ j) {U : Set (BorderedMap.fixedLocus P Q ε g n d μ)} :
    IsOpen U ↔ IsOpen (joinFixed ε hP hQ hPQ hμ ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  exact ⟨fun h => h hP hQ hPQ hμ, fun h _ _ _ _ => h⟩

/-- **The fixed maps with boundary as a space**: the space of the closed fixed maps. -/
def joinFixedHomeomorph (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)
    (hgd : 0 < d ∨ 2 < 2 * g + (h + n)) :
    FixedSpace g h n d ≃ₜ BorderedMap.fixedLocus P Q ε g n d μ :=
  (Equiv.ofBijective _ ⟨joinFixed_injective (hP := hP) (hQ := hQ) (hPQ := hPQ) (hμ := hμ),
    joinFixed_surjective hgd⟩).toHomeomorph fun _ =>
      (isOpen_borderedFixedLocus_iff hP hQ hPQ hμ).symm

@[simp]
theorem joinFixedHomeomorph_apply {hP : 0 < P} {hQ : 0 < Q} {hPQ : P.Coprime Q} {hμ : ∀ j, 0 < μ j}
    {hgd : 0 < d ∨ 2 < 2 * g + (h + n)} (x : FixedSpace g h n d) :
    joinFixedHomeomorph ε hP hQ hPQ hμ hgd x = joinFixed ε hP hQ hPQ hμ x := rfl

end GromovWitten.FixedMaps
