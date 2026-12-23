/-
The R-matrix of the group of order three is factorizable.
-/
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.Contraction
import Canon.Lemmas.Hopf.Ribbon
import Mathlib.Tactic.Module

/-!
# Factorizability of the R-matrix of the group of order three

Let `ζ` be a root of `X² + X + 1` in `k`, with `3` invertible, and let `g` be an element with
`g³ = 1` of a commutative Hopf algebra. The contraction of the second leg of
`R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` against a linear form `f` is a discrete Fourier transform of the
values `f 1`, `f g`, `f g²` (`Hopf.CyclicThree.contractSnd_rMatrix`). For the generator `g` of
the group algebra of `ℤ/3` this contraction is onto
(`Hopf.CyclicThree.surjective_contractSnd_rMatrix_gen`), so that over a field the R-matrix is
factorizable (`Hopf.CyclicThree.isFactorizable_rMatrix_gen`).

The clasp element `(S ⊗ id)(R₂₁ R)` is `R` itself
(`Hopf.CyclicThree.rTensor_antipode_comm_rMatrix_mul_rMatrix`). The Drinfeld element `u` has
the inverse `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`
(`Hopf.CyclicThree.inverse_drinfeldElement_rMatrix`), and in the group algebra of `ℤ/3` it is
not its own inverse
(`Hopf.CyclicThree.drinfeldElement_rMatrix_gen_ne_inverse`): a linear form `T` contracts the
first leg of `R` to `u` exactly when `T (g^a) = ζ^(-a²)`, and to `u⁻¹` exactly when
`T (g^a) = ζ^(a²)` (`Hopf.CyclicThree.lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff`,
`Hopf.CyclicThree.lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff`).
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace CyclicThree

section Contraction

variable {k : Type*} {A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A] [Invertible (3 : k)]

/-- Contraction of the second leg of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` against a linear form `f`:
the coefficients of `1`, `g`, `g²` are the three Fourier sums of `f 1`, `f g`, `f g²`. -/
theorem contractSnd_rMatrix (ζ : k) (g : A) (f : Module.Dual k A) :
    contractSnd k (rMatrix k ζ g) f =
      (⅟3 : k) • ((f 1 + f g + f (g ^ 2)) • (1 : A) + (f 1 + ζ ^ 2 * f g + ζ * f (g ^ 2)) • g +
        (f 1 + ζ * f g + ζ ^ 2 * f (g ^ 2)) • g ^ 2) := by
  simp only [rMatrix, tensor, poly, map_smul, map_add, LinearMap.smul_apply,
    LinearMap.add_apply, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_pow, one_pow, one_mul, mul_one, contractSnd_tmul]
  module

/-- Contraction of the first leg of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` against a linear form `f`: the
tensor is symmetric, so the coefficients of `1`, `g`, `g²` are the same three Fourier sums. -/
theorem lid_rTensor_rMatrix (ζ : k) (g : A) (f : Module.Dual k A) :
    TensorProduct.lid k A (f.rTensor A (rMatrix k ζ g)) =
      (⅟3 : k) • ((f 1 + f g + f (g ^ 2)) • (1 : A) + (f 1 + ζ ^ 2 * f g + ζ * f (g ^ 2)) • g +
        (f 1 + ζ * f g + ζ ^ 2 * f (g ^ 2)) • g ^ 2) := by
  simp only [rMatrix, tensor, poly, map_smul, map_add, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, one_pow, one_mul,
    mul_one, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  module

/-- `(S ⊗ id)(R₂₁ R) = R` for `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b`: the monodromy is the tensor for
`ζ²`, and the antipode `g ↦ g²` on the first leg turns it back into the tensor for `ζ`. -/
theorem rTensor_antipode_comm_rMatrix_mul_rMatrix {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A}
    (hg : IsGroupLikeElem k g) (hg3 : g ^ 3 = 1) :
    (antipode k).rTensor A (TensorProduct.comm k A A (rMatrix k ζ g) * rMatrix k ζ g) =
      rMatrix k ζ g := by
  have hS := antipode_eq_sq hg hg3
  have hS2 : antipode k (g ^ 2) = g := by
    calc antipode k (g ^ 2) = antipode k (g * g) := by rw [sq]
      _ = g ^ 2 * g ^ 2 := by rw [antipode_mul_antidistrib, hS]
      _ = g ^ 3 * g := by ring
      _ = g := by rw [hg3, one_mul]
  have e : (ζ ^ 2) ^ 2 = ζ := by linear_combination (ζ ^ 2 - ζ) * hζ
  rw [comm_rMatrix_mul_rMatrix hζ hg3]
  simp only [rMatrix, tensor, poly, e, map_smul, map_add, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, one_pow, one_mul,
    mul_one, LinearMap.rTensor_tmul, antipode_one, hS, hS2]
  module

/-- The Drinfeld element `u = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` has
the inverse `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`, the same expression for `ζ²`. -/
theorem inverse_drinfeldElement_rMatrix {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A}
    (hg : IsGroupLikeElem k g) (hg3 : g ^ 3 = 1) :
    Ring.inverse (drinfeldElement k (rMatrix k ζ g)) =
      (⅟3 : k) • ((1 + 2 * ζ) • (1 : A) + (2 + ζ ^ 2) • (g + g ^ 2)) := by
  have hmul : drinfeldElement k (rMatrix k ζ g) *
      ((⅟3 : k) • ((1 + 2 * ζ) • (1 : A) + (2 + ζ ^ 2) • (g + g ^ 2))) = 1 := by
    rw [drinfeldElement_rMatrix ζ hg hg3]
    simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_one, map_ofNat]
    have hz := algebraMap_rel (B := A) hζ
    have h3 : (3 : A) * algebraMap k A (⅟3) = 1 := by
      rw [← map_ofNat (algebraMap k A) 3, ← map_mul, mul_invOf_self, map_one]
    generalize algebraMap k A ζ = z at hz
    generalize algebraMap k A (⅟3) = t at h3
    have hs : (g + g ^ 2) ^ 2 = 2 + (g + g ^ 2) := by linear_combination (2 + g) * hg3
    have haa : (1 + 2 * z ^ 2) * (1 + 2 * z) = 3 := by linear_combination (4 * z - 2) * hz
    have hbb : (2 + z) * (2 + z ^ 2) = 3 := by linear_combination (z + 1) * hz
    have hab : (1 + 2 * z ^ 2) * (2 + z ^ 2) + (1 + 2 * z) * (2 + z) + 3 = 0 := by
      linear_combination (2 * z ^ 2 - 2 * z + 7) * hz
    linear_combination t ^ 2 * haa + t ^ 2 * (g + g ^ 2) * hab + t ^ 2 * (g + g ^ 2) ^ 2 * hbb +
      3 * t ^ 2 * hs + (3 * t + 1) * h3
  have hunit : IsUnit (drinfeldElement k (rMatrix k ζ g)) := IsUnit.of_mul_eq_one _ hmul
  calc Ring.inverse (drinfeldElement k (rMatrix k ζ g))
      = Ring.inverse (drinfeldElement k (rMatrix k ζ g)) * (drinfeldElement k (rMatrix k ζ g) *
          ((⅟3 : k) • ((1 + 2 * ζ) • (1 : A) + (2 + ζ ^ 2) • (g + g ^ 2)))) := by
        rw [hmul, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]

end Contraction

section GroupAlgebra

variable (k : Type*) [CommRing k]

/-- The unit of the group algebra of `ℤ/3` is the basis vector of the unit of the group. -/
theorem basis_one_eq_one :
    MonoidAlgebra.basis (Multiplicative (ZMod 3)) k 1 = 1 := by
  rw [MonoidAlgebra.basis_apply, MonoidAlgebra.one_def]

/-- The generator of the group algebra of `ℤ/3` is a basis vector. -/
theorem basis_ofAdd_one :
    MonoidAlgebra.basis (Multiplicative (ZMod 3)) k (Multiplicative.ofAdd 1) = gen k := by
  rw [MonoidAlgebra.basis_apply, gen, MonoidAlgebra.of_apply]

/-- The square of the generator of the group algebra of `ℤ/3` is a basis vector. -/
theorem basis_ofAdd_two :
    MonoidAlgebra.basis (Multiplicative (ZMod 3)) k (Multiplicative.ofAdd 2) = gen k ^ 2 := by
  rw [MonoidAlgebra.basis_apply, gen, ← map_pow, MonoidAlgebra.of_apply]
  rfl

/-- The square of the generator of the group algebra of `ℤ/3` is not `1`. -/
theorem gen_mul_gen_ne_one [Nontrivial k] : gen k * gen k ≠ 1 := by
  rw [← sq, ← basis_ofAdd_two k, ← basis_one_eq_one k]
  exact fun h => absurd ((MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).injective h)
    (by decide)

/-- In the group algebra of `ℤ/3` the elements `1`, `g`, `g²` are linearly independent: a
combination of them determines its three coefficients. -/
theorem coeff_eq_of_smul_add_eq {a b c a' b' c' : k}
    (h : a • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) + b • gen k + c • gen k ^ 2 =
      a' • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) + b' • gen k + c' • gen k ^ 2) :
    a = a' ∧ b = b' ∧ c = c' := by
  rw [← basis_one_eq_one k, ← basis_ofAdd_two k, ← basis_ofAdd_one k] at h
  have h' := congrArg (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).repr h
  simp only [map_add, map_smul, Module.Basis.repr_self] at h'
  have d1 : (Multiplicative.ofAdd (1 : ZMod 3) = 1) = False := eq_false (by decide)
  have d2 : (Multiplicative.ofAdd (2 : ZMod 3) = 1) = False := eq_false (by decide)
  have d3 : ((1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 1) = False :=
    eq_false (by decide)
  have d4 : ((1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd 2) = False :=
    eq_false (by decide)
  have d5 : (Multiplicative.ofAdd (1 : ZMod 3) = Multiplicative.ofAdd 2) = False :=
    eq_false (by decide)
  have d6 : (Multiplicative.ofAdd (2 : ZMod 3) = Multiplicative.ofAdd 1) = False :=
    eq_false (by decide)
  have h0 := DFunLike.congr_fun h' 1
  have h1 := DFunLike.congr_fun h' (Multiplicative.ofAdd 1)
  have h2 := DFunLike.congr_fun h' (Multiplicative.ofAdd 2)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, d1, d2,
    d3, d4, d5, d6, if_true, if_false, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- A linear form on the group algebra of `ℤ/3` with prescribed values at `1`, `g`, `g²`. -/
theorem exists_linearMap_gen (a b c : k) :
    ∃ T : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k,
      T 1 = a ∧ T (gen k) = b ∧ T (gen k ^ 2) = c := by
  have d1 : (Multiplicative.ofAdd (1 : ZMod 3) = 1) = False := eq_false (by decide)
  have d2 : (Multiplicative.ofAdd (2 : ZMod 3) = 1) = False := eq_false (by decide)
  have d3 : (Multiplicative.ofAdd (2 : ZMod 3) = Multiplicative.ofAdd 1) = False :=
    eq_false (by decide)
  refine ⟨(MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).constr k fun x =>
    if x = 1 then a else if x = Multiplicative.ofAdd 1 then b else c, ?_, ?_, ?_⟩
  · rw [← basis_one_eq_one k, Module.Basis.constr_basis, if_pos rfl]
  · rw [← basis_ofAdd_one k, Module.Basis.constr_basis]
    simp only [d1, if_true, if_false]
  · rw [← basis_ofAdd_two k, Module.Basis.constr_basis]
    simp only [d2, d3, if_false]

variable {k} [Invertible (3 : k)]

/-- Contraction of the first leg of the R-matrix of the group algebra of `ℤ/3` against a linear
form `T` gives `⅓ (a + b (g + g²))` exactly when the three Fourier sums of `T 1`, `T g`,
`T g²` are `a`, `b`, `b`. -/
theorem lid_rTensor_rMatrix_gen_eq_iff (ζ : k)
    (T : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k) (a b : k) :
    TensorProduct.lid k _ (T.rTensor _ (rMatrix k ζ (gen k))) =
        (⅟3 : k) • (a • (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) +
          b • (gen k + gen k ^ 2)) ↔
      T 1 + T (gen k) + T (gen k ^ 2) = a ∧
        T 1 + ζ ^ 2 * T (gen k) + ζ * T (gen k ^ 2) = b ∧
        T 1 + ζ * T (gen k) + ζ ^ 2 * T (gen k ^ 2) = b := by
  rw [lid_rTensor_rMatrix, smul_add b, ← add_assoc]
  constructor
  · intro h
    have h' := congrArg (fun X => (3 : k) • X) h
    simp only [smul_smul, mul_invOf_self, one_smul] at h'
    exact coeff_eq_of_smul_add_eq k h'
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]

/-- In the group algebra of `ℤ/3`, contracting the first leg of the R-matrix against a linear
form `T` gives the Drinfeld element `u` exactly when `T` takes the values `1`, `ζ²`, `ζ²` at
`1`, `g`, `g²`. -/
theorem lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (T : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k) :
    TensorProduct.lid k _ (T.rTensor _ (rMatrix k ζ (gen k))) =
        drinfeldElement k (rMatrix k ζ (gen k)) ↔
      T 1 = 1 ∧ T (gen k) = ζ ^ 2 ∧ T (gen k ^ 2) = ζ ^ 2 := by
  have h3 : (⅟3 : k) * 3 = 1 := invOf_mul_self (3 : k)
  rw [drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k),
    lid_rTensor_rMatrix_gen_eq_iff]
  constructor
  · rintro ⟨p0, p1, p2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (⅟3 : k) * (p0 + p1 + p2 - (T (gen k) + T (gen k ^ 2) - 2) * hζ) -
        (T 1 - 1) * h3
    · linear_combination (⅟3 : k) * (p0 + ζ * p1 + ζ ^ 2 * p2 -
        (T 1 + 2 * (ζ - 1) * T (gen k) + (1 + ζ ^ 2 - ζ) * T (gen k ^ 2) - (ζ + 1)) * hζ) -
        (T (gen k) - ζ ^ 2) * h3
    · linear_combination (⅟3 : k) * (p0 + ζ ^ 2 * p1 + ζ * p2 -
        (T 1 + (1 + ζ ^ 2 - ζ) * T (gen k) + 2 * (ζ - 1) * T (gen k ^ 2) - (ζ + 1)) * hζ) -
        (T (gen k ^ 2) - ζ ^ 2) * h3
  · rintro ⟨p0, p1, p2⟩
    rw [p0, p1, p2]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination (ζ ^ 2 - 1) * hζ
    · linear_combination (ζ ^ 2 - 1) * hζ

/-- In the group algebra of `ℤ/3`, contracting the first leg of the R-matrix against a linear
form `T` gives the inverse `u⁻¹` of the Drinfeld element exactly when `T` takes the values `1`,
`ζ`, `ζ` at `1`, `g`, `g²`. -/
theorem lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (T : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₗ[k] k) :
    TensorProduct.lid k _ (T.rTensor _ (rMatrix k ζ (gen k))) =
        Ring.inverse (drinfeldElement k (rMatrix k ζ (gen k))) ↔
      T 1 = 1 ∧ T (gen k) = ζ ∧ T (gen k ^ 2) = ζ := by
  have h3 : (⅟3 : k) * 3 = 1 := invOf_mul_self (3 : k)
  rw [inverse_drinfeldElement_rMatrix hζ (isGroupLikeElem_gen k) (gen_pow_three k),
    lid_rTensor_rMatrix_gen_eq_iff]
  constructor
  · rintro ⟨m0, m1, m2⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (⅟3 : k) * (m0 + m1 + m2 - (T (gen k) + T (gen k ^ 2) - 2) * hζ) -
        (T 1 - 1) * h3
    · linear_combination (⅟3 : k) * (m0 + ζ * m1 + ζ ^ 2 * m2 -
        (T 1 + 2 * (ζ - 1) * T (gen k) + (1 + ζ ^ 2 - ζ) * T (gen k ^ 2) - (ζ ^ 2 + 1)) * hζ) -
        (T (gen k) - ζ) * h3
    · linear_combination (⅟3 : k) * (m0 + ζ ^ 2 * m1 + ζ * m2 -
        (T 1 + (1 + ζ ^ 2 - ζ) * T (gen k) + 2 * (ζ - 1) * T (gen k ^ 2) - (ζ ^ 2 + 1)) * hζ) -
        (T (gen k ^ 2) - ζ) * h3
  · rintro ⟨m0, m1, m2⟩
    rw [m0, m1, m2]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination (ζ - 1) * hζ
    · linear_combination (ζ - 1) * hζ

/-- The Drinfeld element of the R-matrix of the group algebra of `ℤ/3` is not its own inverse:
`ζ ≠ ζ²`, as `3` is invertible. -/
theorem drinfeldElement_rMatrix_gen_ne_inverse [Nontrivial k] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    drinfeldElement k (rMatrix k ζ (gen k)) ≠
      Ring.inverse (drinfeldElement k (rMatrix k ζ (gen k))) := by
  intro h
  obtain ⟨T, t0, t1, t2⟩ := exists_linearMap_gen k 1 (ζ ^ 2) (ζ ^ 2)
  have h1 := (lid_rTensor_rMatrix_gen_eq_drinfeldElement_iff hζ T).mpr ⟨t0, t1, t2⟩
  rw [h, lid_rTensor_rMatrix_gen_eq_inverse_drinfeldElement_iff hζ] at h1
  have e : ζ ^ 2 = ζ := t1.symm.trans h1.2.1
  have h30 : (3 : k) = 0 := by linear_combination (3 - 2 * ζ) * hζ + (2 * ζ + 1) * e
  exact (Invertible.ne_zero (3 : k)) h30

/-- Contraction of the second leg of the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra
of `ℤ/3` against linear forms is onto the group algebra: the characters `g ↦ ζ^c` are sent to
`1`, `g` and `g²`. -/
theorem surjective_contractSnd_rMatrix_gen {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Surjective (contractSnd k (rMatrix k ζ (gen k))) := by
  have h3 : (⅟3 : k) * 3 = 1 := invOf_mul_self (3 : k)
  have hz3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  let b := MonoidAlgebra.basis (Multiplicative (ZMod 3)) k
  have key : ∀ c : Multiplicative (ZMod 3),
      b c ∈ LinearMap.range (contractSnd k (rMatrix k ζ (gen k))) := by
    intro c
    have hc : c = 1 ∨ c = Multiplicative.ofAdd 1 ∨ c = Multiplicative.ofAdd 2 := by
      revert c; decide
    have d1 : (Multiplicative.ofAdd (1 : ZMod 3) = 1) = False := eq_false (by decide)
    have d2 : (Multiplicative.ofAdd (2 : ZMod 3) = 1) = False := eq_false (by decide)
    have d3 : (Multiplicative.ofAdd (2 : ZMod 3) = Multiplicative.ofAdd 1) = False :=
      eq_false (by decide)
    rcases hc with rfl | rfl | rfl
    · refine ⟨b.constr k fun _ => (1 : k), ?_⟩
      rw [contractSnd_rMatrix, ← basis_ofAdd_two k, ← basis_ofAdd_one k, ← basis_one_eq_one k]
      simp only [b, Module.Basis.constr_basis]
      match_scalars
      · linear_combination h3
      · linear_combination (⅟3 : k) * hζ
      · linear_combination (⅟3 : k) * hζ
    · refine ⟨b.constr k fun a => if a = 1 then (1 : k) else
        if a = Multiplicative.ofAdd 1 then ζ else ζ ^ 2, ?_⟩
      rw [contractSnd_rMatrix, ← basis_ofAdd_two k, ← basis_ofAdd_one k, ← basis_one_eq_one k]
      simp only [b, Module.Basis.constr_basis, d1, d2, d3, if_true, if_false]
      match_scalars
      · linear_combination (⅟3 : k) * hζ
      · linear_combination h3 + (2 * ⅟3 : k) * (hz3)
      · linear_combination (⅟3 : k) * (ζ ^ 2 - ζ + 1) * hζ
    · refine ⟨b.constr k fun a => if a = 1 then (1 : k) else
        if a = Multiplicative.ofAdd 1 then ζ ^ 2 else ζ, ?_⟩
      rw [contractSnd_rMatrix, ← basis_ofAdd_two k, ← basis_ofAdd_one k, ← basis_one_eq_one k]
      simp only [b, Module.Basis.constr_basis, d1, d2, d3, if_true, if_false]
      match_scalars
      · linear_combination (⅟3 : k) * hζ
      · linear_combination (⅟3 : k) * (ζ ^ 2 - ζ + 1) * hζ
      · linear_combination h3 + (2 * ⅟3 : k) * (hz3)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact key c

/-- Over a field, the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of `ℤ/3` is
factorizable: its monodromy is the same tensor for `ζ²`, whose contraction is onto. -/
theorem isFactorizable_rMatrix_gen {K : Type*} [Field K] [Invertible (3 : K)] {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) : IsFactorizable K (rMatrix K ζ (gen K)) := by
  rw [isFactorizable_iff_bijective_contractSnd
    (isUniversalRMatrix_rMatrix hζ (isGroupLikeElem_gen K) (gen_pow_three K)),
    comm_rMatrix_mul_rMatrix hζ (gen_pow_three K)]
  have hs := surjective_contractSnd_rMatrix_gen (sq_rel hζ)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := K) (V := MonoidAlgebra K (Multiplicative (ZMod 3))))).mpr hs,
    hs⟩

end GroupAlgebra

end CyclicThree

end Hopf
