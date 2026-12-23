import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KLR.Spanning
import Canon.Lemmas.KTheory.GradedKrullSchmidt

/-!
# The Grothendieck groups of the algebras `R(ν)` of a graph are free

For a graph `G` and a field `k`, the algebra `R(ν)` is graded with finite-dimensional pieces
that vanish in low degrees, so the graded Krull–Schmidt theorem applies: the Grothendieck group
`K₀(R(ν))` of finitely generated graded projective modules is a free module over the Laurent
polynomials `ℤ[T; T⁻¹]`, on the classes of the indecomposable projectives up to shift.

## Main statements

* `KLRAlgebra.K0.free_graph`: `K₀(R(ν))` is free over `ℤ[T; T⁻¹]`.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} (G : SimpleGraph I) (k : Type v) [Field k]

/-- The Grothendieck group `K₀(R(ν))` of the algebra `R(ν)` of a graph is free over the Laurent
polynomials `ℤ[T; T⁻¹]`. -/
theorem K0.free_graph (ν : Multiset I) :
    Module.Free (LaurentPolynomial ℤ)
      (KTheory.GradedK0 (grading (graphForm G) (graphDatum (k := k) G) ν)) := by
  obtain ⟨m, hb, hf⟩ := exists_grading_eq_bot_and_finite (graphDatum (k := k) G) (graphForm G)
    (ν := ν) fun i _ => by rw [(instFactGraphFormDiag G).out i]; exact two_pos
  exact GradedModuleCatB.free_gradedK0 ⟨m, hb⟩ hf

end KLRAlgebra
