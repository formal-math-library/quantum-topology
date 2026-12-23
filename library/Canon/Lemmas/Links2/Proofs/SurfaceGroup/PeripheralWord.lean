/-
The peripheral words of a punctured surface.
-/
import Canon.Lemmas.Links2.Proofs.SurfaceGroup.BoundedRelator
import Canon.Lemmas.Surface.PuncturedBasis.Words
import Canon.Published2.PuncturedSurfaceGroup.Peripheral

/-!
# Peripheral words

The proofs write the loops round the punctures of a surface as words in a free basis of its group.
These are the official words, after the generators are renamed.

## Main results

* `Published2.Links.SurfaceGroup.freeGroupCongr_peripheralWord`
-/

namespace Published2.Links.SurfaceGroup

/-- **The peripheral words agree**, for every genus `g`, every number `m + 1` of punctures and every
puncture `j`. -/
theorem freeGroupCongr_peripheralWord (g m : ℕ) (j : Fin (m + 1)) :
    FreeGroup.freeGroupCongr (generatorEquiv g m) (Surface.peripheralWord g m j) =
      PuncturedSurfaceGroup.peripheral g m j := by
  cases j using Fin.lastCases with
  | last =>
    rw [Surface.peripheralWord_last, map_inv, PuncturedSurfaceGroup.peripheral, Fin.snoc_last]
    exact congrArg _ (freeGroupCongr_boundedRelator g m)
  | cast j =>
    rw [Surface.peripheralWord_castSucc, PuncturedSurfaceGroup.peripheral, Fin.snoc_castSucc]
    rfl

end Published2.Links.SurfaceGroup
