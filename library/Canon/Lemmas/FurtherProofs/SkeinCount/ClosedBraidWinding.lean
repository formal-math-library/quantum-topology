/-
The winding numbers of closed braids.
-/
import Canon.Homfly.AnnulusClosure
import Canon.Lemmas.FurtherProofs.SkeinCount.LoopWinding

/-!
# The winding numbers of closed braids

A closed braid on `n` strands in the thickened annulus winds `n` times around the axis.

## Main result

* `SkeinCount.exists_hasWinding_closureClass`: the closure of a braid.
-/

noncomputable section

namespace SkeinCount

open Homfly Homfly.AnnulusLoop Braid Braid.ClosedBraid

variable {n : ℕ}

/-- The closure of a braid on `n` strands is the class of a link that winds `n` times around the
axis. -/
theorem exists_hasWinding_closureClass (β : BraidGroup n) : ∃ D : ClosedLink Annulus.region,
    HasWinding D n ∧ Annulus.closureClass β = Quot.mk _ D := by
  obtain ⟨w, rfl⟩ := exists_word β
  exact ⟨_, hasWinding_curves (isConfLoop_strandPos w) (existsUnique_sameCycle_cycleMin _)
    (isSurfaceTangle_curves (fun _ h₁ h₂ => Annulus.mem_interior_region.2 ⟨h₁, h₂⟩)
      (isConfLoop_strandPos w) (existsUnique_sameCycle_cycleMin _)), rfl⟩

end SkeinCount
