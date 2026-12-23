/-
Holomorphic triangles for a path of almost complex structures.
-/
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyParity
import Canon.Published2.TrianglePath.Moduli

/-!
# The parametrised moduli space of triangles

For a path of families of almost complex structures the proofs take the holomorphic triangles of a
class with any real parameter, `FloerAnalysis.pathModuli`.  The official parametrised moduli space
`Published2.TrianglePath.parametrizedModuli` is the part over the unit interval, and it gives back
the whole set by moving the path.

## Main results

* `Published2.Links.TrianglePath.parametrizedModuli_eq`: the official space in that of the proofs.
* `Published2.Links.TrianglePath.mem_pathModuli_iff`: the one of the proofs from the official one.
-/

open FloerAnalysis Metric Set
open scoped Manifold

namespace Published2.Links.TrianglePath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {Tα Tβ Tγ : Set X} {x y v : X} (H : ℝ → EndomorphismFamily 𝓘(ℝ, E) X)
  (ψ : TriangleClass Tα Tβ Tγ x y v)

/-- The official parametrised moduli space is the part over the unit interval. -/
theorem parametrizedModuli_eq :
    TrianglePath.parametrizedModuli 𝓘(ℝ, E) H ψ = pathModuli H ψ ∩ Icc 0 1 ×ˢ univ := by
  ext p
  simp only [TrianglePath.parametrizedModuli, pathModuli, mem_ofPred_eq, mem_inter_iff, mem_prod,
    mem_univ, and_true]
  exact and_comm

/-- A triangle of the path with any parameter belongs to the official parametrised moduli space of
the path moved by this parameter. -/
theorem mem_pathModuli_iff (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) :
    (τ, u) ∈ pathModuli H ψ ↔
      (0, u) ∈ TrianglePath.parametrizedModuli 𝓘(ℝ, E) (fun s => H (τ + s)) ψ := by
  simp [parametrizedModuli_eq, pathModuli]

end Published2.Links.TrianglePath
