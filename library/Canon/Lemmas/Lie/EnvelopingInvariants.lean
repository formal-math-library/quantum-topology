/-
Invariants of the tensor powers of the enveloping algebra.
-/
import Canon.Lie.EnvelopingTensorPower

/-!
# Invariants of the tensor powers of the enveloping algebra

A Lie algebra `g` acts on `U(g)` by the adjoint action `a ↦ x a - a x`, and on the `n`-th tensor
power by the sum of its actions in the factors.  The invariants of this representation are the
elements which commute with the diagonal copy of `g`.

## Main results

* `UniversalEnvelopingAlgebra.diag_mul_sub_mul_diag`: the commutator with the diagonal image of `x`
  is the action of `x` on the tensor power of the adjoint representation.
* `UniversalEnvelopingAlgebra.mem_invariants_iff_sum_map`: the invariants are those of that
  representation.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The commutator with the diagonal image of `x` is the action of `x` on the tensor power of the
adjoint representation: the sum over the factors of the commutators with `x` in one factor. -/
theorem diag_mul_sub_mul_diag (n : ℕ) (x : g)
    (a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :
    diag k g n x * a - a * diag k g n x =
      ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
        (LieAlgebra.ad k (UniversalEnvelopingAlgebra k g) (ι k x))) a := by
  have key : LinearMap.mulLeft k (diag k g n x) - LinearMap.mulRight k (diag k g n x) =
      ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
        (LieAlgebra.ad k (UniversalEnvelopingAlgebra k g) (ι k x))) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)
    have hl : ∀ (i : Fin n) (y : UniversalEnvelopingAlgebra k g),
        Pi.mulSingle i y * b = Function.update b i (y * b i) := fun i y => by
      ext j
      rcases eq_or_ne j i with rfl | h <;> simp [*]
    have hr : ∀ (i : Fin n) (y : UniversalEnvelopingAlgebra k g),
        b * Pi.mulSingle i y = Function.update b i (b i * y) := fun i y => by
      ext j
      rcases eq_or_ne j i with rfl | h <;> simp [*]
    have hu : ∀ i : Fin n, (fun j => Function.update (fun _ => LinearMap.id) i
        (LieAlgebra.ad k (UniversalEnvelopingAlgebra k g) (ι k x)) j (b j)) =
          Function.update b i (ι k x * b i - b i * ι k x) := fun i => by
      ext j
      rcases eq_or_ne j i with rfl | h <;> simp [*, LieRing.of_associative_ring_bracket]
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.sum_apply, PiTensorProduct.map_tprod, hu]
    rw [diag, legSum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [legι_apply, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.tprod_mul_tprod, MonoidHom.mulSingle_apply, hl, hr,
      MultilinearMap.map_update_sub]
  exact (LinearMap.congr_fun key a).trans (LinearMap.sum_apply _ _ _)

/-- **The invariants of the tensor power of the adjoint representation**: an element lies in
`invariants k g n` exactly when every `x` in `g` kills it, acting by commutators in one factor and
summing over the factors. -/
theorem mem_invariants_iff_sum_map (n : ℕ)
    (a : ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :
    a ∈ invariants k g n ↔ ∀ x : g,
      ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
        (LieAlgebra.ad k (UniversalEnvelopingAlgebra k g) (ι k x))) a = 0 := by
  simp only [← diag_mul_sub_mul_diag, sub_eq_zero]
  exact (Subalgebra.mem_centralizer_iff k).trans Set.forall_mem_range

end UniversalEnvelopingAlgebra
