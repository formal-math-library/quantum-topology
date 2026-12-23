import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Canon.Lemmas.Lie.Sl2Irrep

/-!
# Weight spaces for the Cartan subalgebra of a Lie algebra with Chevalley generators

Let `b` be a `LieAlgebra.Basis` of a Lie algebra `L`: Chevalley generators `h i`, `e i`, `f i`,
with Cartan subalgebra `H` spanned by the `h i`. The elements `b.h' i` of `H` form a basis of
`H`, so a linear form on `H` is given by its values on them, and a vector of an `L`-module lies
in the weight space of a linear form `μ` exactly when each `h i` acts on it by `μ (h i)`.

## Main results

* `LieAlgebra.Basis.cartanBasis`: the basis `h' i` of the Cartan subalgebra.
* `LieAlgebra.Basis.exists_dual`: a linear form on the Cartan subalgebra with given values on
  the `h' i`.
* `LieAlgebra.Basis.mem_lieWeightSpace_iff`: the weight spaces through the Chevalley generators.
* `LieAlgebra.Sl2Chevalley.mem_weightSpace_irrep_iff`: the weight spaces of the module `V(n)` of
  `sl₂`; `LieAlgebra.Sl2Chevalley.irrep_top_mem_weightSpace`: its first basis vector has the
  weight `n`.
-/

namespace LieAlgebra

namespace Basis

variable {ι R L : Type*} [Finite ι] [CommRing R] [LieRing L] [LieAlgebra R L]
  {H : LieSubalgebra R L} (b : LieAlgebra.Basis ι H)

/-- The basis of the Cartan subalgebra formed by the elements `h' i`. -/
noncomputable def cartanBasis : Module.Basis ι R H :=
  (Module.Basis.span b.linInd).map (LinearEquiv.ofEq _ _ b.coe_cartan_eq_span).symm

/-- The `i`-th vector of the basis of the Cartan subalgebra is `h' i`. -/
@[simp]
theorem cartanBasis_apply (i : ι) : b.cartanBasis i = b.h' i := by
  apply Subtype.ext
  rw [cartanBasis, Module.Basis.map_apply]
  show ((Module.Basis.span b.linInd) i : L) = b.h i
  rw [Module.Basis.span_apply]

/-- There is a linear form on the Cartan subalgebra with any given values on the `h' i`. -/
theorem exists_dual (x : ι → R) : ∃ μ : Module.Dual R H, ∀ i, μ (b.h' i) = x i :=
  ⟨b.cartanBasis.constr R x, fun i => by
    rw [← cartanBasis_apply, Module.Basis.constr_basis]⟩

variable {V : Type*} [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- A vector lies in the weight space of a linear form `μ` on the Cartan subalgebra exactly when
every `h i` acts on it as multiplication by `μ (h' i)`. -/
theorem mem_lieWeightSpace_iff (μ : Module.Dual R H) (v : V) :
    v ∈ LieModule.weightSpace V μ ↔ ∀ i, ⁅b.h i, v⁆ = μ (b.h' i) • v := by
  rw [LieModule.mem_weightSpace]
  constructor
  · intro h i
    exact h (b.h' i)
  · intro h x
    cases nonempty_fintype ι
    have hx := b.cartanBasis.sum_repr x
    have h1 : ⁅x, v⁆ = ∑ j, b.cartanBasis.repr x j • ⁅b.h' j, v⁆ := by
      conv_lhs => rw [← hx]
      rw [sum_lie]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_lie, cartanBasis_apply]
    have h2 : μ x = ∑ j, b.cartanBasis.repr x j * μ (b.h' j) := by
      conv_lhs => rw [← hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, cartanBasis_apply]
    rw [h1, h2, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul]
    congr 1
    exact h j

end Basis

namespace Sl2Chevalley

variable (K : Type*) [Field K] [CharZero K] (n : ℕ)

/-- The weight spaces of the module `V(n)` of `sl₂`: a vector lies in the weight space of `μ`
exactly when `μ (h) = n - 2 j` for every index `j` at which its coordinate does not vanish. -/
theorem mem_weightSpace_irrep_iff (μ : Module.Dual K (cartan K)) (v : Irrep K n) :
    v ∈ LieModule.weightSpace (Irrep K n) μ ↔
      ∀ j : Fin (n + 1), v j ≠ 0 → μ ((basis K).h' ()) = (n : K) - 2 * ((j : ℕ) : K) := by
  rw [(basis K).mem_lieWeightSpace_iff]
  constructor
  · intro h j hj
    have h1 := congrFun (h ()) j
    have h2 : (⁅Sl2Chevalley.h K, v⁆ : Irrep K n) j = μ ((basis K).h' ()) * v j := h1
    rw [Irrep.h_lie_apply] at h2
    exact (mul_right_cancel₀ hj h2).symm
  · intro h _
    funext j
    show (⁅Sl2Chevalley.h K, v⁆ : Irrep K n) j = μ ((basis K).h' ()) * v j
    rw [Irrep.h_lie_apply]
    by_cases hj : v j = 0
    · rw [hj, mul_zero, mul_zero]
    · rw [h j hj]

/-- The first basis vector of `V(n)` is not zero. -/
theorem irrep_top_ne_zero : (Irrep.top : Irrep K n) ≠ 0 := by
  intro h0
  have h1 := congrFun h0 0
  rw [Irrep.top_apply, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The first basis vector of `V(n)` lies in the weight space of every linear form with the
value `n` on `h`. -/
theorem irrep_top_mem_weightSpace {μ : Module.Dual K (cartan K)}
    (hμ : μ ((basis K).h' ()) = (n : K)) :
    (Irrep.top : Irrep K n) ∈ LieModule.weightSpace (Irrep K n) μ := by
  rw [mem_weightSpace_irrep_iff]
  intro j hj
  have h0 : j = 0 := by
    by_contra h
    rw [Irrep.top_apply, if_neg h] at hj
    exact hj rfl
  rw [hμ, h0]
  simp

/-- The `j`-th basis vector `e_j` of `V(n)`. -/
def irrepBasisVector (j : Fin (n + 1)) : Irrep K n :=
  (Pi.single j 1 : Fin (n + 1) → K)

omit [CharZero K] in
/-- The coordinates of the basis vector `e_j` of `V(n)`. -/
theorem irrepBasisVector_apply (j l : Fin (n + 1)) :
    irrepBasisVector K n j l = if l = j then 1 else 0 :=
  Pi.single_apply j (1 : K) l

omit [CharZero K] in
/-- The basis vector `e_j` of `V(n)` has the weight `n - 2 j`. -/
theorem h_lie_irrepBasisVector (j : Fin (n + 1)) :
    ⁅Sl2Chevalley.h K, irrepBasisVector K n j⁆ =
      ((((n : ℤ) - 2 * ((j : ℕ) : ℤ) : ℤ) : K)) • irrepBasisVector K n j := by
  funext l
  rw [Irrep.h_lie_apply, Irrep.smul_apply, irrepBasisVector_apply]
  by_cases hl : l = j
  · rw [if_pos hl, hl]
    push_cast
    ring
  · rw [if_neg hl, mul_zero, mul_zero]

omit [CharZero K] in
/-- Every vector of `V(n)` is the combination of the basis vectors `e_j` with its coordinates
as coefficients. -/
theorem irrep_eq_sum (v : Irrep K n) : v = ∑ j : Fin (n + 1), v j • irrepBasisVector K n j := by
  have key : ∀ w : Fin (n + 1) → K,
      w = ∑ j : Fin (n + 1), w j • (Pi.single j 1 : Fin (n + 1) → K) := by
    intro w
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  exact key v

/-- The module `V(n)` of `sl₂` is spanned by its vectors of integral weight. -/
theorem span_weightVectors_irrep :
    Submodule.span K {v : Irrep K n | ∃ x : Unit → ℤ, ∀ i, ⁅(basis K).h i, v⁆ = (x i : K) • v} =
      ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [irrep_eq_sum K n v]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ), fun _ => h_lie_irrepBasisVector K n j⟩

end Sl2Chevalley

end LieAlgebra
