/-
The fixed points of the torus on the Hilbert schemes of the plane and their nested versions.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.StructureSheaf

/-!
# Diagrams and pairs of diagrams as fixed points

## Main definitions

* `Supplements.HilbertKTheory.diagramFlag ν`: the fixed point of the Hilbert scheme for a diagram.
* `Supplements.HilbertKTheory.coverFlag p`: the fixed point of the nested Hilbert scheme for a
  pair of diagrams with one box between them.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open YoungDiagram

variable {d : ℕ}

/-- The fixed points of the Hilbert scheme are the diagrams. -/
def diagramFlag (ν : ofCard d) : FixedFlag {d} :=
  ⟨{ν.1}, by simp, by simp [mem_ofCard.1 ν.2]⟩

theorem bijective_diagramFlag : Function.Bijective (diagramFlag (d := d)) := by
  refine ⟨fun ν μ h => Subtype.ext (Finset.singleton_injective (congrArg Subtype.val h)),
    fun c => ?_⟩
  obtain ⟨ν, hν⟩ := Finset.card_eq_one.1 (c.card_eq.trans (Finset.card_singleton d))
  have h : ν.card = d := by
    have := c.2.2
    rwa [hν, Finset.image_singleton, Finset.singleton_inj] at this
  exact ⟨⟨ν, mem_ofCard.2 h⟩, Subtype.ext hν.symm⟩

open scoped Classical in
/-- The fixed points of the nested Hilbert scheme are the pairs of diagrams with one box between
them. -/
def coverFlag (p : (ν : ofCard d) × ν.1.upperCovers) : FixedFlag {d, d + 1} :=
  ⟨{p.1.1, p.2.1}, by
    rw [Finset.coe_pair]
    exact IsChain.pair (mem_upperCovers.1 p.2.2).1, by
    rw [Finset.image_insert, Finset.image_singleton, (mem_upperCovers.1 p.2.2).2,
      mem_ofCard.1 p.1.2]⟩

theorem mem_coverFlag {p : (ν : ofCard d) × ν.1.upperCovers} {μ : YoungDiagram} :
    μ ∈ (coverFlag p).1 ↔ μ = p.1.1 ∨ μ = p.2.1 := by
  simp [coverFlag]

theorem bijective_coverFlag : Function.Bijective (coverFlag (d := d)) := by
  classical
  constructor
  · rintro ⟨⟨ν, hν⟩, ⟨μ, hμ⟩⟩ ⟨⟨ν', hν'⟩, ⟨μ', hμ'⟩⟩ h
    have h1 : ν ∈ (coverFlag ⟨⟨ν', hν'⟩, ⟨μ', hμ'⟩⟩).1 := h ▸ mem_coverFlag.2 (.inl rfl)
    have h2 : μ ∈ (coverFlag ⟨⟨ν', hν'⟩, ⟨μ', hμ'⟩⟩).1 := h ▸ mem_coverFlag.2 (.inr rfl)
    rw [mem_coverFlag] at h1 h2
    rw [mem_ofCard] at hν hν'
    rw [mem_upperCovers] at hμ hμ'
    obtain rfl : ν = ν' := h1.resolve_right fun h => by subst h; dsimp at *; lia
    obtain rfl : μ = μ' := h2.resolve_left fun h => by subst h; dsimp at *; lia
    rfl
  · intro c
    obtain ⟨ν, hν, hν'⟩ := Finset.mem_image.1 (c.2.2.symm ▸ Finset.mem_insert_self d _)
    obtain ⟨μ, hμ, hμ'⟩ := Finset.mem_image.1
      (c.2.2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (d + 1)))
    have hle : ν ≤ μ := (c.2.1.total hν hμ).resolve_right fun h => by
      have := Finset.card_le_card (cells_subset_iff.2 h)
      change μ.card ≤ ν.card at this
      lia
    refine ⟨⟨⟨ν, mem_ofCard.2 hν'⟩, ⟨μ, mem_upperCovers.2 ⟨hle, by rw [hμ', hν']⟩⟩⟩, Subtype.ext ?_⟩
    exact Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hν (Finset.singleton_subset_iff.2 hμ))
      (c.card_eq.trans (coverFlag _).card_eq.symm).le

theorem frames_diagramFlag (ν : ofCard d) : (diagramFlag ν).frames = {ν.1.cells} := by
  rw [FixedFlag.frames, diagramFlag, Finset.image_singleton]

theorem mem_frames_coverFlag {p : (ν : ofCard d) × ν.1.upperCovers} {B : Finset (ℕ × ℕ)} :
    B ∈ (coverFlag p).frames ↔ B = p.1.1.cells ∨ B = p.2.1.cells := by
  rw [FixedFlag.frames, Finset.mem_image]
  simp only [mem_coverFlag, or_and_right, exists_or, exists_eq_left, eq_comm]

theorem card_cells_upper (p : (ν : ofCard d) × ν.1.upperCovers) : p.2.1.cells.card = d + 1 :=
  (mem_upperCovers.1 p.2.2).2.trans (by rw [mem_ofCard.1 p.1.2])

/-- The larger diagram of a pair. -/
abbrev upperDiagram (p : (ν : ofCard d) × ν.1.upperCovers) : ofCard (d + 1) :=
  ⟨p.2.1, mem_ofCard.2 (card_cells_upper p)⟩

end Supplements.HilbertKTheory

end
