import Canon.Lemmas.Skein.SLnWeb.Evaluation
import Canon.Published.Skein.GraphContraction

/-!
# Contractions of graphs with matrices in two versions

Consider a graph of `n`-valent sources and sinks with an `n × n` matrix on every edge and on every
circle. Its contraction `Published.Skein.graphScalar` reads the matrix of an edge with the row at
the end of the edge and the column at its beginning. The value `Skein.SLnWeb.evalClasses` of a graph
with elements of a group on the edges and circles, at a representation of the group in `SL_n`, reads
the matrices of these elements the other way round. It is therefore the contraction for the
transposed matrices.

## Main results

* `Published.Links.LabelledGraphValue.evalClasses_eq`: the value is a contraction.
* `Published.Links.LabelledGraphValue.graphScalar_eq`: every contraction with matrices of
  determinant one is such a value.
-/

open Matrix Skein

open scoped MatrixGroups

namespace Published.Links.LabelledGraphValue

variable {K : Type*} [CommRing K] {n : ℕ} (D : SikoraGraph)

/-- **Contraction of a graph.** The value `Skein.SLnWeb.evalClasses` of a graph with the elements
`gE e` of a group on the edges and `gL l` on the circles, at a representation `ρ` in `SL_n`, is the
contraction `Published.Skein.graphScalar` of the graph with the transposes of the matrices
`ρ (gE e)` and `ρ (gL l)`. -/
theorem evalClasses_eq {G : Type*} [Group G] (gE : D.E → G) (gL : D.L → G) (ρ : G →* SL(n, K)) :
    SLnWeb.evalClasses D gE gL ρ = Published.Skein.graphScalar D
      (fun e => (ρ (gE e) : Matrix (Fin n) (Fin n) K)ᵀ)
      fun l => (ρ (gL l) : Matrix (Fin n) (Fin n) K)ᵀ := by
  simp only [Published.Skein.graphScalar, trace_transpose]
  rfl

/-- The contraction `Published.Skein.graphScalar` of a graph with matrices of determinant one is the
value `Skein.SLnWeb.evalClasses` of the graph with the transposed matrices as elements of the group
`SL_n`, at the identical representation. -/
theorem graphScalar_eq (A : D.E → SL(n, K)) (B : D.L → SL(n, K)) :
    Published.Skein.graphScalar D (fun e => (A e : Matrix (Fin n) (Fin n) K))
        (fun l => (B l : Matrix (Fin n) (Fin n) K)) =
      SLnWeb.evalClasses D (fun e => (A e).transpose) (fun l => (B l).transpose)
        (MonoidHom.id SL(n, K)) := by
  rw [evalClasses_eq]
  simp

end Published.Links.LabelledGraphValue
