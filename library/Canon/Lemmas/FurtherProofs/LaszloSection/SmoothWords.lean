/-
Flat bundles over a smooth family of curves are glued by smooth words.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Families
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio

/-!
# Smooth words over a family of curves

## Main results

* `FurtherProofs.LaszloSection.hasSmoothWords`: over a smooth family of curves, the bundles near
  every flat bundle are glued by words with smooth coefficients.
-/

open FlatConnection LaszloRoute QuantumRep.SUn Filter
open scoped ContDiff MatrixGroups

namespace FurtherProofs.LaszloSection

/-- **Flat bundles over a smooth family of curves** are glued by words with smooth coefficients. -/
theorem hasSmoothWords {g N : ℕ} [NeZero N] (hg : 2 ≤ g) {T : Type} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {U : Set T} (hU : IsOpen U)
    (hh : ∀ t ∈ U, IsTeichmullerPoint (h t))
    (hs : ∀ t ∈ U, ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t) :
    HasSmoothWords N h U :=
  fun t ht ρ => exists_smoothWords hg (eventually_of_mem (hU.mem_nhds ht) hh) (hs t ht) ρ

end FurtherProofs.LaszloSection
