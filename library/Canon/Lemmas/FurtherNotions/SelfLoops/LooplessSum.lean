/-
The contribution of the trivalent graphs without an edge from a vertex to itself.
-/
import Canon.Gauge.LoopContribution

/-!
# The graphs without an edge from a vertex to itself

For the proofs and tests about the contributions of perturbative Chern–Simons theory: the part of
the contribution of order `l` that belongs to the connected trivalent graphs without an edge from a
vertex to itself.  It does not see the values of the propagator at pairs of equal points.

* `FurtherNotions.SelfLoops.IsLooplessSum`: the sum over these graphs for one kernel.
* `FurtherNotions.SelfLoops.IsLooplessContribution`: the sum for the propagators of a connection.

This file contains auxiliary definitions for lemmas only.
-/

open Gauge
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SelfLoops

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}

/-- The number `r` is the sum `Σ_Γ Z_Γ / |Aut Γ|` for the kernel `L` over the connected trivalent
graphs with `2l` vertices and no edge from a vertex to itself, written as the sum over these graphs
with named vertices and slots divided by the number of namings, where `Z_Γ` is `(-1)^l` times the
graph integral, as in the contribution of all graphs. -/
def IsLooplessSum (o : Manifold.Orientation (𝓡 3) M) (B : LinearMap.BilinForm ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (l : ℕ) (r : ℝ) : Prop :=
  ∃ J : Jacobi.Diagram (Fin (2 * l)) Empty → ℝ,
    (∀ D : Jacobi.Diagram (Fin (2 * l)) Empty, D.Connected → D.HasNoLoop →
      IsGraphIntegral I o D B L (J D)) ∧
    r = (-1) ^ l / Jacobi.Diagram.namingCount l *
      ∑ᶠ D ∈ {D : Jacobi.Diagram (Fin (2 * l)) Empty | D.Connected ∧ D.HasNoLoop}, J D

variable {I} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The number `r` is the part of the contribution of order `l` around the acyclic flat connection
`Θ` for the metric `g` that belongs to the graphs without an edge from a vertex to itself: every
propagator gives this sum. -/
def IsLooplessContribution {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (o : Manifold.Orientation (𝓡 3) M) (B : LinearMap.BilinForm ℝ E) (l : ℕ) (r : ℝ) : Prop :=
  IsAcyclic Θ ∧ (∃ L, IsPropagatorKernel Θ g o B L) ∧
    ∀ L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
        (E →L[ℝ] E →L[ℝ] ℝ),
      IsPropagatorKernel Θ g o B L → IsLooplessSum I o B L l r

end FurtherNotions.SelfLoops

end
