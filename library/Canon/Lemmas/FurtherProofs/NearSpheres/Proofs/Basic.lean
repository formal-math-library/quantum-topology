/-
Sets near which smooth spheres bound balls.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls

/-!
# Sets near which smooth spheres bound balls

Of a compact set in a smooth 3-manifold it is asked that the smooth spheres near it bound balls in
the manifold, which may leave the neighbourhood.  An arc has the property however wildly it lies,
and so has a cell; this is seen by cutting the set into small pieces, for which it is needed that
loops near the cuts bound singular discs near them.

## Main definitions

* `FurtherProofs.NearSpheres.BallsNear K`: smooth spheres near `K` bound balls.
* `FurtherProofs.NearSpheres.LoopsFill A`: loops near `A` bound singular discs near `A`.
* `FurtherProofs.NearSpheres.lens Q ρ`: the part of `ℂ × ℝ` over `Q` between two graphs.
-/

open Set Metric CassonGordon

namespace FurtherProofs.NearSpheres

/-- The smooth spheres near the set bound balls in the manifold. -/
def BallsNear {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (K : Set N) : Prop :=
  ∃ U, IsOpen U ∧ K ⊆ U ∧ BallsIn U

/-- The loops near the set bound singular discs near it: every neighbourhood of the set has a
smaller one whose loops bound singular discs in the first. -/
def LoopsFill {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∀ V, IsOpen V → A ⊆ V → ∃ V', IsOpen V' ∧ A ⊆ V' ∧ ∀ f : ℂ → X, ContinuousOn f (sphere 0 1) →
    MapsTo f (sphere 0 1) V' → ∃ F, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) V ∧ EqOn F f (sphere 0 1)

/-- The part of `ℂ × ℝ` over `Q` between the graphs of `-ρ` and `ρ`. -/
def lens (Q : Set ℂ) (ρ : ℂ → ℝ) : Set (ℂ × ℝ) := {q | q.1 ∈ Q ∧ |q.2| ≤ ρ q.1}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {K K' : Set N}

/-- A smaller set has the property too. -/
theorem BallsNear.mono (h : BallsNear K') (hK : K ⊆ K') : BallsNear K :=
  h.imp fun _ hU => ⟨hU.1, hK.trans hU.2.1, hU.2.2⟩

end FurtherProofs.NearSpheres
