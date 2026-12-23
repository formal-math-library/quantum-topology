import Canon.Lemmas.Links3.Braid.CabledWord
import Canon.Lemmas.QuantumInvariant.TypeACabling.BundleBraid

/-!
# The crossing of two bundles of strands

`QuantumInvariant.bundleBraid` is the positive crossing of two neighbouring bundles of parallel
strands.  It is the braid of the official cabled word of one generator, whose labels are the numbers
of strands of the bundles.

## Main results

* `Published3.Links.CabledWord.bundleBraid_eq_mk_labelledCableWord`
-/

namespace Published3.Links.CabledWord

open Braid KnotsQuivers QuantumInvariant

/-- **The crossing of two bundles** is the braid of the official cabled word of the generator. -/
theorem bundleBraid_eq_mk_labelledCableWord {L : Type*} (m : L → ℕ) {n : ℕ} (κ : Fin n → L)
    (i : Fin (n - 1)) :
    bundleBraid m κ (∑ a, m (κ a)) i =
      BraidGroup.mk _ (FreeGroup.mk (labelledCableWord (fun a => m (κ a)) [(i, true)])) := by
  refine (cableStep_true m κ rfl (Equiv.refl _) i).symm.trans (Eq.trans ?_
    (cableBraid_eq_mk_labelledCableWord (fun a => m (κ a)) (Equiv.refl _) [(i, true)]))
  exact (mul_one _).symm

end Published3.Links.CabledWord
