/-
The Serre relations in a finite-dimensional Lie algebra with Chevalley generators.
-/
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.UniversalEnveloping
import Canon.Lemmas.QuantumGroup.Classical.Basic
import Canon.Lemmas.QuantumGroup.Classical.Braid

/-!
# The Serre relations

In a finite-dimensional Lie algebra over a field of characteristic zero with Chevalley
generators `h i`, `e i`, `f i` of matrix `A`, the Serre relations
`(ad e_i)^(1 - A j i) e_j = 0` and `(ad f_i)^(1 - A j i) f_j = 0` hold for `i ≠ j`: the vector
`f_j` is primitive for the `i`-th `sl₂`-triple, of weight `-A j i`, and the vector
`(ad f_i)^(1 - A j i) f_j` would be primitive of negative weight.  Hence the images of the
generators under a homomorphism of Lie algebras to an associative algebra form a Chevalley
family for the Cartan datum of `A`.

## Main results

* `LieAlgebra.Basis.ad_f_pow_apply_f`, `LieAlgebra.Basis.ad_e_pow_apply_e`: the Serre relations.
* `LieAlgebra.Basis.isChevalleyFamily_comp`: the Chevalley family of a homomorphism to an
  associative algebra.
-/

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra.Basis

open QuantumGroup

variable {ι K L : Type*} [Finite ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H)

/-- **The Serre relations in the `f i`**: `(ad f_i)^(1 - A j i) f_j = 0` for `i ≠ j`. -/
theorem ad_f_pow_apply_f {i j : ι} (hij : i ≠ j) :
    ((LieAlgebra.ad K L (b.f i)) ^ (1 - b.A j i).toNat) (b.f j) = 0 := by
  have P : (b.sl2 i).HasPrimitiveVectorWith (b.f j) ((-b.A j i : ℤ) : K) :=
    { ne_zero := (b.sl2 j).f_ne_zero
      lie_h := by rw [b.lie_h_f j i, Int.cast_smul_eq_zsmul]
      lie_e := b.lie_e_f_ne i j hij }
  obtain ⟨n, hn⟩ := P.exists_nat
  have h1 : -b.A j i = (n : ℤ) := Int.cast_injective (by rw [hn, Int.cast_natCast])
  have h2 : (1 - b.A j i).toNat = n + 1 := by omega
  rw [h2]
  by_contra hne
  have P' : (b.sl2 i).HasPrimitiveVectorWith
      (((LieModule.toEnd K L L (b.f i)) ^ (n + 1)) (b.f j))
      (((-b.A j i : ℤ) : K) - 2 * ((n + 1 : ℕ) : K)) :=
    { ne_zero := hne
      lie_h := P.lie_h_pow_toEnd_f (n + 1)
      lie_e := by rw [P.lie_e_pow_succ_toEnd_f n, hn, sub_self, mul_zero, zero_smul] }
  obtain ⟨m, hm⟩ := P'.exists_nat
  rw [hn] at hm
  have h3 : ((n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) : ℤ) = (m : ℤ) := by
    have : (((n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ) : ℤ) : K) = ((m : ℤ) : K) := by
      push_cast
      push_cast at hm
      exact hm
    exact Int.cast_injective this
  push_cast at h3
  omega

/-- **The Serre relations in the `e i`**: `(ad e_i)^(1 - A j i) e_j = 0` for `i ≠ j`. -/
theorem ad_e_pow_apply_e {i j : ι} (hij : i ≠ j) :
    ((LieAlgebra.ad K L (b.e i)) ^ (1 - b.A j i).toNat) (b.e j) = 0 :=
  b.symm.ad_f_pow_apply_f hij

omit [Finite ι] [CharZero K] [FiniteDimensional K L] in
/-- A homomorphism of Lie algebras to an associative algebra carries iterated brackets to
iterated commutators. -/
theorem map_ad_pow_apply {A : Type*} [Ring A] [Algebra K A] (ρ : L →ₗ⁅K⁆ A) (x y : L) (n : ℕ) :
    ρ (((LieAlgebra.ad K L x) ^ n) y) =
      ((LinearMap.mulLeft K (ρ x) - LinearMap.mulRight K (ρ x)) ^ n) (ρ y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LieAlgebra.ad_apply,
      LieHom.map_lie, ih]
    rfl

/-- **The Chevalley family of a homomorphism.**  A homomorphism of Lie algebras from a
finite-dimensional Lie algebra with Chevalley generators of the matrix of the Cartan datum `C`
to an associative algebra carries the generators to a Chevalley family of `C`. -/
theorem isChevalleyFamily_comp (C : CartanDatum ι) (hb : ∀ i j, b.A i j = C.cartan j i)
    {A : Type*} [Ring A] [Algebra K A] (ρ : L →ₗ⁅K⁆ A) :
    Classical.IsChevalleyFamily K C (fun i => ρ (b.e i)) (fun i => ρ (b.f i))
      (fun i => ρ (b.h i)) where
  h_mul_h i j := by
    have h := congrArg ρ (b.lie_h_h i j)
    rw [LieHom.map_lie, map_zero] at h
    exact sub_eq_zero.mp h
  h_mul_e i j := by
    have h := congrArg ρ (b.lie_h_e j i)
    rw [LieHom.map_lie, map_zsmul, hb] at h
    exact h
  h_mul_f i j := by
    have h := congrArg ρ (b.lie_h_f j i)
    rw [LieHom.map_lie, map_zsmul, hb, neg_smul] at h
    exact h
  e_mul_f i := by
    have h := congrArg ρ (b.sl2 i).lie_e_f
    rw [LieHom.map_lie] at h
    exact h
  e_mul_f_of_ne i j hij := by
    have h := congrArg ρ (b.lie_e_f_ne i j hij)
    rw [LieHom.map_lie, map_zero] at h
    exact sub_eq_zero.mp h
  serre_e i j hij := by
    rw [Classical.qSerre_one_eq_ad_pow, ← map_ad_pow_apply, CartanDatum.serreExp, ← hb,
      b.ad_e_pow_apply_e hij, map_zero]
  serre_f i j hij := by
    rw [Classical.qSerre_one_eq_ad_pow, ← map_ad_pow_apply, CartanDatum.serreExp, ← hb,
      b.ad_f_pow_apply_f hij, map_zero]

end LieAlgebra.Basis
