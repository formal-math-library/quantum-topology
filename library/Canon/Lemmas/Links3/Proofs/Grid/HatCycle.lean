import Canon.Grid.HatTau
import Canon.Lemmas.Grid.HatTau

/-!
# Cycles of the hat complex in a filtration level

The condition `Grid.Diagram.HasHatCycle` on chains of the grid complex says that the filtration
induced on the homology of `Ĉ(G) = C⁻(G) / U_i C⁻(G)` is not zero at the level `k`.

## Main results

* `Published3.Links.HatCycle.hasHatCycle_iff`
-/

namespace Published3.Links.HatCycle

open Grid Grid.Diagram

/-- **Cycles of the hat complex in a filtration level**: the level `k` has a chain that is a cycle
and not a boundary modulo `U_i` exactly when the filtration induced on the homology of the quotient
complex is not zero at `k`. -/
theorem hasHatCycle_iff {n : ℕ} (G : Diagram n) (i : Fin n) (k : ℤ) :
    G.HasHatCycle i k ↔
      FilteredComplex.inducedFiltration (IsHatTau.differential G i) (IsHatTau.level G i) k ≠ ⊥ :=
  (G.inducedFiltration_mapQ_ne_bot_iff (N := IsHatTau.varMultiples n i) (fun _ => Iff.rfl) _
    k).symm

end Published3.Links.HatCycle
