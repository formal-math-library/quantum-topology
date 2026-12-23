/-
Bundles of spheres and handles over submanifolds of a product with planes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Handle

/-!
# The sets of one step

## Main definitions

* `SymplecticKhovanov.arcPlanes c k p q Γ V`: the bundle of spheres over the arc `Γ` over `V`.
* `SymplecticKhovanov.crossingSet k ε η H V`: the handle over `V` at a symmetric point.
-/

open SeidelSmith

noncomputable section

namespace SymplecticKhovanov

variable {n N : ℕ}

/-- The bundle of spheres over the arc `Γ` over a subset of the product with planes. -/
def arcPlanes (c : Fin (2 * n) → ℂ) (k : Fin (2 * n)) (p q : ℂ) (Γ : Set ℂ)
    (V : Set (PlaneSpace (Slice n) N)) : Set (PlaneSpace (Slice (n + 1)) N) :=
  {w | ∃ z ∈ V, ∃ m ∈ arcMatrices (strandProjection c k z.fst) p q Γ,
    w = planePoint (strandChart c k (z.fst, m)) z.snd}

/-- The handle over a subset of the product with planes, at the symmetric point of index `k`. -/
def crossingSet (k : Fin (2 * n)) (ε : Bool) (η : ℝ) (H : Handle)
    (V : Set (PlaneSpace (Slice n) N)) : Set (PlaneSpace (Slice (n + 1)) (N + 1)) :=
  handleSet ε η H (strandProjection (seenFrom k) k) (strandChart (seenFrom k) k) V

end SymplecticKhovanov
