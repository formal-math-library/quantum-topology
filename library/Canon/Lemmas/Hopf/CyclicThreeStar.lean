/-
The group algebra of the group of order three as a Hopf-∗-algebra: its R-matrix is unitary and
its Drinfeld element is a unitary ribbon element that is not self-adjoint.
-/
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.Ribbon
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic

/-!
# The involution of the group algebra of the group of order three

Let `k` be a commutative ring with an involution, in which `3` is invertible, and let `ζ` be a
root of `X² + X + 1` with `ζ* = ζ²`; over the complex numbers with the complex conjugation
`ζ = -½ + (√3/2) i` is one (`Hopf.CyclicThree.exists_complex_root`).  The group algebra of
`ℤ/3` is a Hopf-∗-algebra for `(∑ c_a g^a)* = ∑ c_a* g^(-a)`
(`Hopf.CyclicThree.starRing`).  Its R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is unitary: for
`(ξ ⊗ η)* = η* ⊗ ξ*` the tensor `R*` is the inverse of `R`
(`Hopf.CyclicThree.comm_star_rMatrix_mul_rMatrix`).  The Drinfeld element `u` of `R` is a ribbon
element with `u* u = 1` (`Hopf.CyclicThree.star_drinfeldElement_mul_drinfeldElement`), and it is
not self-adjoint (`Hopf.CyclicThree.star_drinfeldElement_ne`).
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace CyclicThree

section Polynomial

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]

/-- The product of `(1 + 2 ζ) + (2 + ζ²) (g + g²)` and `(1 + 2 ζ²) + (2 + ζ) (g + g²)` is `9`,
for a root `ζ` of `X² + X + 1` and a `g` with `g³ = 1`. -/
theorem smul_add_smul_mul_smul_add_smul {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : B}
    (hg : g ^ 3 = 1) :
    ((1 + 2 * ζ) • (1 : B) + (2 + ζ ^ 2) • (g + g ^ 2)) *
      ((1 + 2 * ζ ^ 2) • (1 : B) + (2 + ζ) • (g + g ^ 2)) = 9 := by
  have hz := algebraMap_rel (B := B) hζ
  simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_one, map_ofNat]
  generalize algebraMap k B ζ = z at hz
  linear_combination ((2 + z ^ 2) * (2 + z)) * (2 + g) * hg +
    (6 * z + (2 * z ^ 2 - z + 8) * (g + g ^ 2)) * hz

end Polynomial

section Star

open MonoidAlgebra

variable (k : Type*) [CommRing k] [StarRing k]

/-- The involution of the group algebra of `ℤ/3` as a homomorphism of rings: it applies the
involution of `k` to the coefficients and inverts the elements of the group. -/
noncomputable def starRingHom :
    MonoidAlgebra k (Multiplicative (ZMod 3)) →+* MonoidAlgebra k (Multiplicative (ZMod 3)) :=
  (mapDomainRingHom k
    (invMonoidHom : Multiplicative (ZMod 3) →* Multiplicative (ZMod 3))).comp
      (mapRingHom (Multiplicative (ZMod 3)) (starRingEnd k))

variable {k}

/-- The involution of the group algebra of `ℤ/3` on a multiple of an element of the group. -/
theorem starRingHom_single (a : Multiplicative (ZMod 3)) (c : k) :
    starRingHom k (single a c) = single a⁻¹ (star c) := by
  simp [starRingHom, mapDomain_single, starRingEnd_apply]

/-- The involution of the group algebra of `ℤ/3` is an involution. -/
theorem starRingHom_starRingHom (x : MonoidAlgebra k (Multiplicative (ZMod 3))) :
    starRingHom k (starRingHom k x) = x := by
  have h : (starRingHom k).comp (starRingHom k) = RingHom.id _ :=
    ringHom_ext (fun r => by simp [starRingHom_single])
      (fun m => by simp [starRingHom_single])
  exact RingHom.congr_fun h x

variable (k)

/-- The group algebra of `ℤ/3` over a commutative ring with an involution is a ∗-ring for
`(∑ c_a g^a)* = ∑ c_a* g^(-a)`. -/
@[reducible] noncomputable def starRing : StarRing (MonoidAlgebra k (Multiplicative (ZMod 3))) where
  star := starRingHom k
  star_involutive := starRingHom_starRingHom
  star_mul x y := by
    change starRingHom k (x * y) = starRingHom k y * starRingHom k x
    rw [map_mul, mul_comm]
  star_add := map_add _

attribute [local instance] starRing

variable {k}

/-- The involution on a multiple of an element of the group. -/
theorem star_single (a : Multiplicative (ZMod 3)) (c : k) :
    star (single a c) = single a⁻¹ (star c) :=
  starRingHom_single a c

variable (k)

/-- The involution of the group algebra of `ℤ/3` is semilinear for the involution of `k`. -/
theorem starModule : StarModule k (MonoidAlgebra k (Multiplicative (ZMod 3))) where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, star_add, hx, hy, star_add, smul_add]
    | single a c =>
      rw [smul_single', star_single, star_single, smul_single', star_mul']

attribute [local instance] starModule

omit [StarRing k] in
/-- The coproduct of a multiple of an element `a` of the group is `a ⊗ c a`. -/
theorem comul_single_eq (a : Multiplicative (ZMod 3)) (c : k) :
    Coalgebra.comul (R := k) (single a c) = single a 1 ⊗ₜ[k] single a c := by
  rw [comul_single, CommSemiring.comul_apply]
  rfl

/-- The group algebra of `ℤ/3` is a Hopf-∗-algebra: the coproduct of the adjoint is the adjoint
of the coproduct for the involution `(ξ ⊗ η)* = η* ⊗ ξ*` of the tensor square. -/
theorem comul_star (x : MonoidAlgebra k (Multiplicative (ZMod 3))) :
    Coalgebra.comul (R := k) (star x) =
      TensorProduct.comm k _ _ (star (Coalgebra.comul (R := k) x)) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add, map_add]
  | single a c =>
    rw [star_single, comul_single_eq, comul_single_eq, TensorProduct.star_tmul, star_single,
      star_single, TensorProduct.comm_tmul, star_one, ← mul_one (star c), ← smul_single',
      TensorProduct.smul_tmul]

/-- The counit of the adjoint is the adjoint of the counit. -/
theorem counit_star (x : MonoidAlgebra k (Multiplicative (ZMod 3))) :
    Coalgebra.counit (R := k) (star x) = star (Coalgebra.counit (R := k) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
  | single a c => simp [star_single]

/-- The adjoint of the generator is its inverse, the square of the generator. -/
theorem star_gen : star (gen k) = gen k ^ 2 := by
  rw [gen, ← map_pow, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, star_single, star_one]
  rfl

variable {k}

omit [StarRing k] in
/-- The fourth power of the generator is the generator. -/
theorem gen_sq_sq : (gen k ^ 2) ^ 2 = gen k := by
  rw [← pow_mul, pow_succ (gen k) 3, gen_pow_three, one_mul]

variable [Invertible (3 : k)]

/-- The inverse of `3` is self-adjoint. -/
theorem star_invOf_three : star (⅟3 : k) = ⅟3 := by
  calc star (⅟3 : k) = star (⅟3 : k) * (3 * ⅟3) := by rw [mul_invOf_self, mul_one]
    _ = star (⅟3 * 3 : k) * ⅟3 := by rw [star_mul', star_ofNat, mul_assoc]
    _ = ⅟3 := by rw [invOf_mul_self, star_one, one_mul]

/-- The adjoint of the Drinfeld element of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is the Drinfeld element for
`ζ²`, when `ζ* = ζ²`. -/
theorem star_drinfeldElement_rMatrix {ζ : k} (hs : star ζ = ζ ^ 2) :
    star (drinfeldElement k (rMatrix k ζ (gen k))) =
      drinfeldElement k (rMatrix k (ζ ^ 2) (gen k)) := by
  rw [drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k),
    drinfeldElement_rMatrix (ζ ^ 2) (isGroupLikeElem_gen k) (gen_pow_three k)]
  simp only [star_smul, star_add, star_mul', star_pow, star_one, star_ofNat, star_gen,
    star_invOf_three, hs]
  rw [gen_sq_sq, add_comm (gen k ^ 2) (gen k)]

/-- The Drinfeld element `u` of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is unitary, `u* u = 1`, when
`ζ* = ζ²`. -/
theorem star_drinfeldElement_mul_drinfeldElement {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hs : star ζ = ζ ^ 2) :
    star (drinfeldElement k (rMatrix k ζ (gen k))) * drinfeldElement k (rMatrix k ζ (gen k)) =
      1 := by
  have h9 : (9 : MonoidAlgebra k (Multiplicative (ZMod 3))) = (3 : k) • ((3 : k) • 1) := by
    rw [smul_smul, Algebra.smul_def, mul_one, map_mul, map_ofNat]
    norm_num
  have hk : (⅟3 * ⅟3 * 3 * 3 : k) = 1 := by
    rw [mul_assoc, mul_mul_mul_comm, invOf_mul_self, one_mul]
  rw [star_drinfeldElement_rMatrix hs,
    drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k),
    drinfeldElement_rMatrix (ζ ^ 2) (isGroupLikeElem_gen k) (gen_pow_three k), sq_sq hζ,
    smul_mul_smul_comm, smul_add_smul_mul_smul_add_smul hζ (gen_pow_three k), h9, smul_smul,
    smul_smul, hk, one_smul]

/-- The Drinfeld element of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is not self-adjoint: the coefficients of
the generator in it and in its adjoint are `⅓ (2 + ζ)` and `⅓ (2 + ζ²)`. -/
theorem star_drinfeldElement_ne [Nontrivial k] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hs : star ζ = ζ ^ 2) :
    star (drinfeldElement k (rMatrix k ζ (gen k))) ≠ drinfeldElement k (rMatrix k ζ (gen k)) := by
  intro h
  rw [star_drinfeldElement_rMatrix hs,
    drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k),
    drinfeldElement_rMatrix (ζ ^ 2) (isGroupLikeElem_gen k) (gen_pow_three k)] at h
  have h' := congrArg
    ((MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord (Multiplicative.ofAdd 1)) h
  have e0 : (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord (Multiplicative.ofAdd 1)
      (1 : MonoidAlgebra k (Multiplicative (ZMod 3))) = 0 := by
    rw [← map_one (MonoidAlgebra.of k (Multiplicative (ZMod 3))), MonoidAlgebra.of_apply,
      ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by decide)]
  have e1 : (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord (Multiplicative.ofAdd 1)
      (gen k) = 1 := by
    rw [gen, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  have e2 : (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord (Multiplicative.ofAdd 1)
      (gen k ^ 2) = 0 := by
    rw [gen, ← map_pow, MonoidAlgebra.of_apply, ← MonoidAlgebra.basis_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  simp only [map_add, map_smul, e0, e1, e2, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
    at h'
  have hz : ζ ^ 2 = ζ := by
    calc ζ ^ 2 = 3 * (⅟3 * (2 + ζ ^ 2)) - 2 := by
          rw [← mul_assoc, mul_invOf_self, one_mul]; ring
      _ = 3 * (⅟3 * (2 + ζ)) - 2 := by rw [h']
      _ = ζ := by rw [← mul_assoc, mul_invOf_self, one_mul]; ring
  have h3 : (3 : k) = 0 := by linear_combination (3 - 2 * ζ) * hζ + (2 * ζ + 1) * hz
  have h1 : (1 : k) = 0 := by
    have h4 := congrArg (· * (⅟3 : k)) h3
    simp at h4
  exact one_ne_zero h1

/-- The adjoint of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` for the involution `(ξ ⊗ η)* = ξ* ⊗ η*` of the
tensor square is the same tensor for `ζ²`, when `ζ* = ζ²`. -/
theorem star_rMatrix {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : star ζ = ζ ^ 2) :
    star (rMatrix k ζ (gen k)) = rMatrix k (ζ ^ 2) (gen k) := by
  simp only [rMatrix, tensor, poly, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, one_pow, mul_one,
    one_mul, star_smul, star_add, TensorProduct.star_tmul, star_pow, star_one, star_gen,
    star_invOf_three, hs, gen_sq_sq, sq_sq hζ]
  congr 1
  abel

/-- The R-matrix `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of `ℤ/3` is unitary when
`ζ* = ζ²`: for the involution `(ξ ⊗ η)* = η* ⊗ ξ*` of the tensor square, `R* R = 1`. -/
theorem comm_star_rMatrix_mul_rMatrix {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (hs : star ζ = ζ ^ 2) :
    TensorProduct.comm k _ _ (star (rMatrix k ζ (gen k))) * rMatrix k ζ (gen k) = 1 := by
  rw [star_rMatrix hζ hs, comm_rMatrix, mul_comm, rMatrix_mul_rMatrix_sq hζ (gen_pow_three k)]

end Star

section Complex

/-- The complex number `-½ + (√3/2) i` is a root of `X² + X + 1` whose complex conjugate is its
square. -/
theorem exists_complex_root : ∃ ζ : ℂ, ζ ^ 2 + ζ + 1 = 0 ∧ star ζ = ζ ^ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨-1 / 2, Real.sqrt 3 / 2⟩, ?_, ?_⟩
  · apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      linear_combination (-1 / 4 : ℝ) * h3
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  · apply Complex.ext
    · simp only [sq, Complex.star_def, Complex.conj_re, Complex.mul_re]
      linear_combination (1 / 4 : ℝ) * h3
    · simp only [sq, Complex.star_def, Complex.conj_im, Complex.mul_im]
      ring

end Complex

end CyclicThree

end Hopf
