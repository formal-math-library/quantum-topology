/-
The Künneth theorem over a principal ideal domain for uncoloured diagrams side by side.
-/
import Canon.Lemmas.KhovanovStudies.KunnethPID.FreeChains
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Homology
import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# The Künneth theorem over a principal ideal domain

The chains at zero are free, so over a principal ideal domain the product of homology classes of
uncoloured diagrams side by side is injective on the tensor product, and it is bijective when the
homology of one of the two diagrams is flat.

## Main results

* `KhovanovStudies.KunnethPID.injective_lift_splitMul`: **it is injective.**
* `KhovanovStudies.KunnethPID.bijective_lift_splitMul_of_flat`: **it is bijective under flatness.**
-/

noncomputable section

namespace KhovanovStudies.KunnethPID

open GlFoam FoamCat FurtherProofs.SplitProduct LasagnaKuenneth
open scoped TensorProduct DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' D'' : DrawnDiagram} (N : ℕ) (k : Type) [CommRing k]

/-- The chains at zero of all homological degrees together are free. -/
theorem free_totalChain (D : DrawnDiagram) : Module.Free k (TotalChain N k D) :=
  have := free_specialChain D N k
  Module.Free.directSum k _

/-- Flat homology is flat as classes of the total chains. -/
theorem flat_classes (D : DrawnDiagram) [Module.Flat k (KhR N k D)] :
    Module.Flat k (classes (totalDifferential N k D)) :=
  Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective (homologyClasses N k D) (bijective_homologyClasses N k D)).symm

variable [IsDomain k] [IsPrincipalIdealRing k] (hs : IsSideBySide D D' D'')
  (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (hD'' : D''.IsUncoloured)

include hD hD' hD''

/-- **The product of uncoloured diagrams side by side is injective over a principal ideal
domain.** -/
theorem injective_lift_splitMul : Function.Injective (TensorProduct.lift (splitMul N k hs)) := by
  have := free_totalChain N k D
  have := free_totalChain N k D'
  obtain ⟨B, e⟩ := exists_splitMul_eq N k hs hD hD' hD''
  rw [e]
  exact (kuenneth_mul N k B).1

/-- **It is bijective when the homology of one of the two diagrams is flat.** -/
theorem bijective_lift_splitMul_of_flat
    (hflat : Module.Flat k (KhR N k D) ∨ Module.Flat k (KhR N k D')) :
    Function.Bijective (TensorProduct.lift (splitMul N k hs)) := by
  have := free_totalChain N k D
  have := free_totalChain N k D'
  obtain ⟨B, e⟩ := exists_splitMul_eq N k hs hD hD' hD''
  rw [e]
  refine (kuenneth_mul N k B).2 (hflat.imp ?_ ?_) <;> intro h <;> exact flat_classes N k _

end KhovanovStudies.KunnethPID
