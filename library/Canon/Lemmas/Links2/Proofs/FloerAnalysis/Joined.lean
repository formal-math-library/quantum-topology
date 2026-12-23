import Canon.Lemmas.FloerAnalysis.ALG.HatTransitivity
import Canon.Lemmas.FloerAnalysis.HS.DiagramAssembly

/-!
# Joined generators of a pointed diagram

The proofs call two generators of a pointed Heegaard diagram joined if some class of Whitney disks
from the one to the other has the same multiplicity at all basepoints. This says that there is a
Whitney disk at all, as the multiplicities of a class can be changed by the components of the
surface without the `α` curves.

## Main results

* `Published2.Links.FloerAnalysis.joined_iff`: joined are the generators with a Whitney disk between
  them.
-/

open HeegaardFloer FloerAnalysis Set

namespace Published2.Links.FloerAnalysis

/-- The generators `x` and `y` of a pointed Heegaard diagram are joined in the sense of
`FloerAnalysis.HS.Joined` exactly when there is an official class of Whitney disks from `x` to
`y`. -/
theorem joined_iff {D : PointedDiagram} {x y : D.Generator} : HS.Joined D x y ↔
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) := by
  refine ⟨fun ⟨φ, _⟩ => ⟨φ⟩, fun ⟨φ⟩ => ?_⟩
  obtain ⟨ψ, f, c, hf, hw⟩ := PointedDiagram.exists_isDomain_apply_w_eq φ
  exact ⟨ψ, c, fun i => (hf _ (D.w_notMem i) _).2 (hw i).symm⟩

end Published2.Links.FloerAnalysis
