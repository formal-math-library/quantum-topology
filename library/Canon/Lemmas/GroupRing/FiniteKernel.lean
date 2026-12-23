/-
Non-zero-divisors of a group ring under a homomorphism of groups with finite kernel.
-/
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Non-zero-divisors and homomorphisms with finite kernel

Let `f : G → H` be a homomorphism of commutative groups with finite kernel.  Multiplication by
the sum `N` of the elements of the kernel factors through the homomorphism of group rings induced
by `f`, so an element which is killed by it is a zero divisor:
`MonoidAlgebra.mapDomainRingHom_ne_zero_of_mem_nonZeroDivisors`.  For example the non-zero-divisors
of `ℤ[H₁]` stay non-zero in the group ring of `H₁` modulo torsion.
-/

namespace MonoidAlgebra

variable {R : Type*} [CommRing R] [Nontrivial R] {G H : Type*} [CommGroup G] [CommGroup H]

/-- A homomorphism of commutative groups with finite kernel maps the non-zero-divisors of the
group ring to non-zero elements. -/
theorem mapDomainRingHom_ne_zero_of_mem_nonZeroDivisors {f : G →* H} [Finite f.ker]
    {x : MonoidAlgebra R G} (hx : x ∈ nonZeroDivisors (MonoidAlgebra R G)) :
    mapDomainRingHom R f x ≠ 0 := by
  classical
  have := Fintype.ofFinite f.ker
  set N : MonoidAlgebra R G := ∑ k : f.ker, of R G k with hN
  have hfix : ∀ k : f.ker, of R G k * N = N := fun k => by
    rw [hN, Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun l => by
      rw [← map_mul, Equiv.coe_mulLeft, Subgroup.coe_mul]
  have hcongr : ∀ a b, f a = f b → of R G a * N = of R G b * N := fun a b h => by
    conv_lhs => rw [← hfix ⟨a⁻¹ * b, by simp [MonoidHom.mem_ker, h]⟩]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel_left]
  have hfactor : ∀ y : MonoidAlgebra R G, y * N = Finsupp.linearCombination R
      (fun c => of R G (Function.invFun f c) * N) (mapDomainRingHom R f y).coeff := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => rw [add_mul, map_add, coeff_add, map_add, hy, hz]
    | single a r =>
      rw [mapDomainRingHom_apply, mapDomain_single, coeff_single,
        Finsupp.linearCombination_single, ← smul_mul_assoc]
      rw [show single a r = r • of R G a by simp [of_apply], smul_mul_assoc, smul_mul_assoc,
        hcongr _ a (Function.invFun_eq ⟨a, rfl⟩)]
  have hN0 : N ≠ 0 := by
    intro h
    have h1 := congrArg (fun y : MonoidAlgebra R G => y.coeff 1) h
    simp [hN, of_apply, coeff_sum, Finsupp.single_apply] at h1
  intro h0
  refine hN0 ((mem_nonZeroDivisors_iff.1 hx).1 N ?_)
  rw [hfactor, h0, coeff_zero, map_zero]

end MonoidAlgebra
