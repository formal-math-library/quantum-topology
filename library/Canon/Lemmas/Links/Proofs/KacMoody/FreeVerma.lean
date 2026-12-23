import Canon.Lemmas.Links.Proofs.KacMoody.SerreQuotient
import Canon.Published.KacMoody.FreeVerma
import Canon.Published.KacMoody.SerreIdeal

/-!
# Operators and the Serre ideal on a free algebra

For a Cartan datum with the matrix `a`, the free associative algebra on the index set carries the
operators of a Verma module and contains the ideal of the Serre elements.  We compare two forms of
the raising operators, of the Cartan operators and of the ideal.

## Main results

* `opE_eq_raisingOperator`: the raising operators are equal.
* `opH_eq_cartanOperator`: the Cartan operators are equal.
* `mem_serreIdeal_iff`: the two ideals have the same elements.
-/

open Canon.SerreAlgebra FreeAlgebra Published.KacMoody

namespace Published.Links.FreeVerma

variable {I : Type*} (D : Canon.CartanDatum I) (k : Type*) [CommRing k]

/-- The basis vector of a word is the product of its letters. -/
theorem basisFreeMonoid_eq (w : FreeMonoid I) :
    basisFreeMonoid k I w = (w.toList.map (ι k)).prod := by
  change equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.of k (FreeMonoid I) w) = _
  simp [equivMonoidAlgebraFreeMonoid, FreeMonoid.lift_apply]

/-- An element of the free algebra lies in `Canon.SerreAlgebra.FreeVerma.serreIdeal` exactly when it
lies in the two-sided ideal `Published.KacMoody.serreIdeal` of the same Cartan matrix. -/
theorem mem_serreIdeal_iff (x : FreeAlgebra k I) :
    x ∈ FreeVerma.serreIdeal D k ↔ x ∈ serreIdeal k (Matrix.of D.a) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, hab, u, v, rfl⟩ := hz
      exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
        (TwoSidedIdeal.subset_span ⟨a, b, hab, rfl⟩))
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy =>
      rw [Algebra.smul_def]
      exact TwoSidedIdeal.mul_mem_left _ _ _ hy
  · induction hx using TwoSidedIdeal.span_induction with
    | mem z hz =>
      obtain ⟨a, b, hab, rfl⟩ := hz
      exact Submodule.subset_span ⟨a, b, hab, 1, 1, by rw [one_mul, mul_one]; rfl⟩
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | neg y _ hy => exact neg_mem hy
    | left_absorb u y _ hy => exact FreeVerma.mul_mem_serreIdeal D k u hy
    | right_absorb v y _ hy => exact SerreQuotient.mul_mem_serreIdeal_right D k hy v

variable [DecidableEq I] (μ : I → k) (c : I)

/-- The value of the Cartan operator on a word. -/
theorem opH_prod (w : List I) :
    FreeVerma.opH D k μ c (w.map (ι k)).prod =
      (μ c - (w.map fun j => (D.a c j : k)).sum) • (w.map (ι k)).prod := by
  induction w with
  | nil => simpa using (FreeVerma.op_one D k μ c).1
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [(FreeVerma.op_ι_mul D k μ c j _).1, ih, mul_smul_comm, ← Int.cast_smul_eq_zsmul k,
      ← sub_smul]
    congr 1
    ring

/-- The Cartan operator `Canon.SerreAlgebra.FreeVerma.opH` is the operator
`Published.KacMoody.cartanOperator` of the same Cartan matrix. -/
theorem opH_eq_cartanOperator :
    FreeVerma.opH D k μ c = cartanOperator (Matrix.of fun i j => (D.a i j : k)) μ c := by
  refine (basisFreeMonoid k I).ext fun w => ?_
  rw [cartanOperator, Module.Basis.constr_basis, basisFreeMonoid_eq]
  exact opH_prod D k μ c w.toList

/-- The value of the raising operator on a word. -/
theorem opE_prod (w : List I) :
    FreeVerma.opE D k μ c (w.map (ι k)).prod =
      raiseWord (Matrix.of fun i j => (D.a i j : k)) μ c w := by
  induction w with
  | nil => simpa [raiseWord] using (FreeVerma.op_one D k μ c).2
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, (FreeVerma.op_ι_mul D k μ c j _).2, ih, raiseWord,
      opH_eq_cartanOperator, add_comm]

/-- The raising operator `Canon.SerreAlgebra.FreeVerma.opE` of a Cartan datum is the operator
`Published.KacMoody.raisingOperator` of its Cartan matrix. -/
theorem opE_eq_raisingOperator :
    FreeVerma.opE D k μ c = raisingOperator (Matrix.of fun i j => (D.a i j : k)) μ c := by
  refine (basisFreeMonoid k I).ext fun w => ?_
  rw [raisingOperator, Module.Basis.constr_basis, basisFreeMonoid_eq]
  exact opE_prod D k μ c w.toList

end Published.Links.FreeVerma
