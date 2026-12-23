/-
The vacua of the high levels have no common zero.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Ample

/-!
# The vacua of the high levels have no common zero

## Main result

* `LaszloHitchin.exists_forall_apply_ne_zero`
-/

open FlatConnection LaszloRoute QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloHitchin

/-- **The vacua of the high levels have no common zero** among the orbit vectors of the words that
glue flat bundles. -/
theorem exists_forall_apply_ne_zero {g N : ℕ} (hg : 2 ≤ g) (hN : 2 ≤ N)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) : ∃ M : ℕ, ∀ K, M ≤ K →
      ∀ (ρ : Rep g N) (w : List (RootFactor N)), Glues h ρ w →
        ∃ φ ∈ vacuaFibre hN K (mirrorMarking h), φ (loopOrbitVector hN K w) ≠ 0 :=
  (Filter.eventually_atTop.1 (LaszloTheta.eventually_separatesClasses hg hN hh)).imp
    fun _ hM K hK => (hM K hK).exists_ne_zero

end LaszloHitchin
