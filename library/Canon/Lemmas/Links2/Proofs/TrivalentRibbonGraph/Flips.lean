/-
Sequences of flips and the holes across a flip, in the proofs and officially.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips
import Canon.Published2.TrivalentRibbonGraph.Flips

/-!
# Flips of trivalent ribbon graphs

The proofs of the duality conjectures have their own version of a sequence of flips and of the
bijection of the holes across a flip.  Both are equal to the official ones, for all graphs and
edges, loops included.

## Main statements

* `Published2.Links.TrivalentRibbonGraph.flips_eq`
* `Published2.Links.TrivalentRibbonGraph.flipHole_eq`
-/

namespace Published2.Links.TrivalentRibbonGraph

open FockGoncharov ConjectureProofs

variable {E : Type*} [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- **Sequences of flips** of the proofs are the official ones. -/
theorem flips_eq (w : List E) : FGDuality.flips Γ w = Published2.TrivalentRibbonGraph.flips Γ w :=
  rfl

/-- **The holes across a flip** correspond in the same way in the proofs and officially. -/
theorem flipHole_eq (k : E) :
    FGDuality.flipHole Γ k = Published2.TrivalentRibbonGraph.flipHole Γ k := by
  refine Equiv.ext fun P => ?_
  obtain ⟨d, rfl⟩ := FGDuality.hole_surjective Γ P
  change _ = (Γ.flip k).hole (Published2.TrivalentRibbonGraph.skip Γ k d)
  by_cases h : Γ.IsLoop k
  · rw [FGDuality.flipHole_hole_of_isLoop Γ k h, show Γ.flip k = Γ from if_pos h,
      Published2.TrivalentRibbonGraph.hole_skip]
  · by_cases hd : d.1 = k
    · obtain ⟨e, b⟩ := d
      obtain rfl : e = k := hd
      rw [Published2.TrivalentRibbonGraph.skip_self, ← Published2.TrivalentRibbonGraph.hole_left,
        FGDuality.flipHole_hole Γ e _ (Published2.TrivalentRibbonGraph.left_ne_edge Γ h b)]
    · rw [Published2.TrivalentRibbonGraph.skip_of_ne Γ hd, FGDuality.flipHole_hole Γ k d hd]

end Published2.Links.TrivalentRibbonGraph
