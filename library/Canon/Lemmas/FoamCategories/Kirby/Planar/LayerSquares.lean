/-
Colours at the slots of a layer, and the parity of crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.CircledWords
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.TowerRows

/-!
# Slots of a layer

The colours at the slots of a cabled layer are those of the strands there, and moves of words
change the number of crossings by twos.

## Main results

* `FoamCat.map_slots_base`: the colours at the slots.
* `FoamCat.wordCrossings_mod_two`: the parity of crossings.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {β : Option (Fin r) → ℕ} {l : TangleLayer r} {μ : ℕ → ℕ}

/-- The multiplicities at the slots are those of the strands there. -/
theorem map_slots_base {j : ℕ} {slots : List ℕ} {w : List (TangleStrand r)}
    (h : slots.map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
      w.map fun x => some x.1)
    (hμ : ∀ t σ, (layerSegments l j)[t]? = some σ → μ t = β σ.strand.1) :
    slots.map μ = w.map fun x => β x.1 := by
  have h' := congrArg (List.map fun o : Option (Option (Fin r)) => o.elim 0 β) h
  simp only [List.map_map, Function.comp_def, Option.elim_some] at h'
  rw [← h']
  refine List.map_congr_left fun t ht => ?_
  obtain ⟨σ, hσ⟩ := exists_segment_of_slot h ht
  rw [hσ, hμ t σ hσ]
  rfl

/-- Moves change the crossings by twos. -/
theorem wordCrossings_mod_two {n : ℕ} {w w' : List PlanarPiece} (h : WordMove n w w') :
    wordCrossings w % 2 = wordCrossings w' % 2 := by
  obtain ⟨d, hd, -⟩ := h.exists_isShiftEquiv (k := ℤ)
  omega

end FoamCat

end
