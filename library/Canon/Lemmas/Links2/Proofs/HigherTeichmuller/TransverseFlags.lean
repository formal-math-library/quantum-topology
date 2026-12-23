/-
Transverse flags as flags in opposite position.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology

/-!
# Transverse flags

The proofs on positive representations call two real flags transverse when one invertible matrix
moves them to the standard and the opposite flag.  These are the pairs whose relative position is
the longest permutation.

## Main statements

* `Published2.Links.TransverseFlags.isTransverse_iff_hasRelativePosition`
-/

open scoped MatrixGroups
open Matrix FockGoncharov GarsideBaxter.HigherTeichmuller

namespace Published2.Links.TransverseFlags

variable {m : ℕ}

/-- **Transverse flags are opposite flags**: two flags of `ℝ^m` are transverse in the proofs exactly
when their relative position is the permutation that reverses the order. -/
theorem isTransverse_iff_hasRelativePosition (F G : RealFlag m) :
    IsTransverse F G ↔ HasRelativePosition F G Fin.revPerm := by
  constructor
  · rintro ⟨g, hF, hG⟩
    refine ⟨g⁻¹, g⁻¹ * revFrame, ?_, ?_, mul_coe_revFrame _⟩
    · rw [← inv_smul_smul g F, hF, plusFlag, smul_mk, mul_one]
    · rw [← inv_smul_smul g G, hG, minusFlag_eq, smul_mk]
  · rintro ⟨g, g', rfl, rfl, h⟩
    have hg : g' = g * revFrame := Units.ext (h.trans (mul_coe_revFrame _).symm)
    refine ⟨g⁻¹, ?_, ?_⟩
    · rw [smul_mk, inv_mul_cancel, plusFlag]
    · rw [hg, smul_mk, inv_mul_cancel_left, minusFlag_eq]

end Published2.Links.TransverseFlags
