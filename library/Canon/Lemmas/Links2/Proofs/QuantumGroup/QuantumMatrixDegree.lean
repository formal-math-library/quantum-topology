import Canon.Lemmas.Links2.Proofs.QuantumGroup.QuantumMatrixAlgebra
import Canon.Lemmas.QuantumMatrix.OqMGrading
import Canon.Published2.QuantumMatrix.Degree

/-!
# The grading of the quantum matrix algebra

The isomorphism of the quantum matrix algebra of the proofs with the official one carries the part
of degree `m`, the `m`-th power of the span of the generators, to the official component of degree
`m`, the span of the products of `m` generators.
-/

universe u

namespace Published2.Links.QuantumMatrixAlgebra

open _root_.QuantumGroup

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The image of a monomial is the product of the generators at the same places. -/
theorem equiv_mono {m : ℕ} (I J : Fin m → Fin n) : equiv R q n (OqM.mono I J) =
    (List.ofFn fun a => FRTBialgebra.gen (glRMatrix q⁻¹ n) (I a) (J a)).prod := by
  rw [OqM.mono, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun a => equiv_x _ _)

/-- **The grading.** An element has degree `m` exactly when its image has degree `m`. -/
theorem mem_degree_iff (m : ℕ) (a : OqM R q n) :
    equiv R q n a ∈ QuantumMatrix.degree R q n m ↔ a ∈ OqM.degree R q n m := by
  have h : (OqM.degree R q n m).map (algEquiv R q n).toLinearMap =
      QuantumMatrix.degree R q n m := by
    rw [OqM.degree_eq_span_mono, Submodule.map_span, ← Set.range_comp, QuantumMatrix.degree,
      ← (Equiv.arrowProdEquivProdArrow _ _ _).surjective.range_comp]
    exact congrArg (fun f => Submodule.span R (Set.range f)) (funext fun p => equiv_mono _ _)
  rw [← h]
  exact (algEquiv R q n).injective.mem_set_image

end Published2.Links.QuantumMatrixAlgebra
