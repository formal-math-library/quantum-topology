/-
Meromorphic functions on the projective line.
-/
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Infinity
import Canon.FurtherNotions.TopologicalRecursion.GenusZeroCurve

/-!
# Meromorphic functions on the projective line

## Main results

* `FurtherNotions.TopologicalRecursion.isMeromorphic_iff`: a function is meromorphic on the projective
  line when it is so on the plane and at infinity.
-/

namespace FurtherNotions.TopologicalRecursion

/-- A function is meromorphic on the projective line when it is so on the plane and at infinity. -/
theorem isMeromorphic_iff {f : ℂ → ℂ} :
    IsMeromorphic f ↔ Meromorphic f ∧ MeromorphicAt (fun w => f w⁻¹) 0 :=
  ⟨fun h => ⟨fun a => h.1 a trivial, h.2 0 trivial⟩, fun h => meromorphicOn_charts h.1 h.2⟩

end FurtherNotions.TopologicalRecursion
