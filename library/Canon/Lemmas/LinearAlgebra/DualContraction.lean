/-
The contraction of a bilinear form along a basis and its dual family does not depend on the
basis.
-/
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Contraction along a basis and its dual family

Let `p` pair a module `V` with a module `W`, and let `d i : W` be dual to the vectors `c i` of
a basis of `V`: `p (c j) (d i)` is `1` for `j = i` and `0` otherwise.  For a bilinear form `β`
on `V` and `W`, the sum `∑ i, β (c i) (d i)` is the same for all bases and dual families, as
soon as no non-zero vector of `W` pairs to zero with all of `V`.

* `LinearMap.sum_basis_dual_eq`: the statement.
-/

namespace LinearMap

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W]

/-- Let `p` be a pairing of `V` with `W` for which only the zero vector of `W` pairs to zero
with all of `V`, let `c` and `c'` be bases of `V`, and let `d` and `d'` be dual families:
`p (c j) (d i)` and `p (c' j) (d' i)` are `1` for `j = i` and `0` otherwise. Then
`∑ i, β (c i) (d i) = ∑ i, β (c' i) (d' i)` for every bilinear form `β` on `V` and `W`. -/
theorem sum_basis_dual_eq {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (p β : V →ₗ[R] W →ₗ[R] R) (hp : ∀ w, (∀ v, p v w = 0) → w = 0)
    (c : Module.Basis ι R V) (d : ι → W) (hd : ∀ i j, p (c j) (d i) = if j = i then 1 else 0)
    (c' : Module.Basis ι' R V) (d' : ι' → W)
    (hd' : ∀ i j, p (c' j) (d' i) = if j = i then 1 else 0) :
    ∑ i, β (c i) (d i) = ∑ j, β (c' j) (d' j) := by
  -- the dual vector of `c i` in terms of the dual family of `c'`
  have key : ∀ i, d i = ∑ j, c.repr (c' j) i • d' j := fun i => by
    rw [← sub_eq_zero]
    refine hp _ fun v => ?_
    rw [map_sub, sub_eq_zero]
    have hflip : p.flip (d i) = p.flip (∑ j, c.repr (c' j) i • d' j) := by
      refine c'.ext fun m => ?_
      rw [LinearMap.flip_apply, LinearMap.flip_apply, map_sum]
      simp only [map_smul, smul_eq_mul, hd', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      conv_lhs => rw [← c.sum_repr (c' m)]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact congrArg (fun f : V →ₗ[R] R => f v) hflip
  calc ∑ i, β (c i) (d i) = ∑ i, ∑ j, c.repr (c' j) i • β (c i) (d' j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [key i, map_sum]
        simp only [map_smul]
    _ = ∑ j, ∑ i, c.repr (c' j) i • β (c i) (d' j) := Finset.sum_comm
    _ = ∑ j, β (c' j) (d' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_rhs => rw [← c.sum_repr (c' j)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

end LinearMap
