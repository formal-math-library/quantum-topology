import Canon.Other.Proofs.TQFT.FiniteGauge.Prism
import Canon.Published2.Prism.Basic

/-!
# The triangulated prism

The prism between two labelled simplices is cut into simplices in the same way by the proofs and by
the official definition, and the two prism operators on functions of labelled simplices agree.

## Main results

* `Published2.Links.FiniteGauge.prismVertices_eq_vertices`: the vertices of the simplices.
* `Published2.Links.FiniteGauge.prismSum_eq_operator`: the prism operators.
-/

namespace Published2.Links.FiniteGauge

/-- The vertices `a 0, …, a i, b i, …, b n` of the `i`-th simplex of the prism between two labelled
`n`-simplices are the official ones. -/
theorem prismVertices_eq_vertices {V : Type*} {n : ℕ} (a b : Fin (n + 1) → V) (i : Fin (n + 1)) :
    Canon.FiniteGauge.prismVertices a b i = Published2.Prism.vertices a b i := by
  funext j
  unfold Canon.FiniteGauge.prismVertices Published2.Prism.vertices
  split_ifs with h h' h'
  · exact congrArg a (Fin.ext (by rw [Fin.predAbove_of_le_castSucc _ _ h']; rfl))
  · exact absurd (Fin.le_def.2 h) h'
  · exact absurd (Fin.le_def.1 h') h
  · exact congrArg b (Fin.ext (by rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h')]; rfl))

/-- The alternating sum of a function over the simplices of a prism is the official prism
operator. -/
theorem prismSum_eq_operator {V A : Type*} [AddCommGroup A] {n : ℕ} (f : (Fin (n + 2) → V) → A)
    (a b : Fin (n + 1) → V) :
    Canon.FiniteGauge.prismSum f a b = Published2.Prism.operator f a b := by
  simp only [Canon.FiniteGauge.prismSum, Published2.Prism.operator, prismVertices_eq_vertices]

end Published2.Links.FiniteGauge
