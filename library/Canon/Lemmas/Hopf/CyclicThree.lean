/-
The R-matrix of the group of order three: a universal R-matrix whose monodromy is not an
involution.
-/
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.TensorForm
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The R-matrix of the group of order three

Let `A` be a commutative and cocommutative Hopf algebra over `k`, let `g` be a group-like
element of `A` with `g³ = 1`, let `ζ` be a root of `X² + X + 1` in `k` (a primitive cube root
of unity when `k` is a field of characteristic not three) and let `3` be invertible in `k`.
Then `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, the sum over `a`, `b` in `{0, 1, 2}`, is a universal
R-matrix (`Hopf.CyclicThree.isUniversalRMatrix_rMatrix`). It is symmetric, its monodromy
`R₂₁ R = R²` is the same tensor for `ζ²`, and `(R₂₁ R)² = R`. For the generator `g` of the
group algebra of `ℤ/3` this is the R-matrix of the non-degenerate bicharacter
`(a, b) ↦ ζ^(a b)`; there `R ≠ 1`, so that the monodromy is not an involution
(`Hopf.CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one`), unlike for the R-matrices built
from group-like involutions. Its Drinfeld element is `⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`
(`Hopf.CyclicThree.drinfeldElement_rMatrix`).

The identities are checked on the polynomial `Hopf.CyclicThree.poly`, in any commutative
algebra, by explicit linear combinations of the relations.
-/

open TensorProduct HopfAlgebra

namespace Hopf

namespace CyclicThree

section Polynomial

variable (k : Type*) [CommRing k] {B : Type*} [CommRing B] [Algebra k B]

/-- The polynomial `∑ ζ^(-a b) p^a q^b`, the sum over `a`, `b` in `{0, 1, 2}`, written out for a
`ζ` with `ζ³ = 1`. -/
def poly (ζ : k) (p q : B) : B :=
  1 + q + q ^ 2 + p + ζ ^ 2 • (p * q) + ζ • (p * q ^ 2) + p ^ 2 + ζ • (p ^ 2 * q) +
    ζ ^ 2 • (p ^ 2 * q ^ 2)

variable {k}

/-- Algebra maps commute with the polynomial. -/
theorem map_poly {C : Type*} [CommRing C] [Algebra k C] (φ : B →ₐ[k] C) (ζ : k) (p q : B) :
    φ (poly k ζ p q) = poly k ζ (φ p) (φ q) := by
  simp only [poly, map_add, map_mul, map_pow, map_smul, map_one]

/-- The polynomial is symmetric in its two arguments. -/
theorem poly_comm (ζ : k) (p q : B) : poly k ζ p q = poly k ζ q p := by
  simp only [poly, Algebra.smul_def]
  ring

/-- The relation `ζ² + ζ + 1 = 0`, read in an algebra. -/
theorem algebraMap_rel {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    algebraMap k B ζ ^ 2 + algebraMap k B ζ + 1 = 0 := by
  rw [← map_pow, ← map_add, ← map_one (algebraMap k B), ← map_add, hζ, map_zero]

/-- Multiplicativity in the first argument, up to the scalar `3`. -/
theorem poly_mul_poly {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) (p₁ p₂ : B) {q : B} (hq : q ^ 3 = 1) :
    poly k ζ p₁ q * poly k ζ p₂ q = 3 * poly k ζ (p₁ * p₂) q := by
  have hz := algebraMap_rel (B := B) hζ
  simp only [poly, Algebra.smul_def, map_pow]
  generalize algebraMap k B ζ = z at hz
  linear_combination (2 + q + p₂ * z + p₂ * z ^ 2 + p₂ * q * z + p₂ ^ 2 * z + p₂ ^ 2 * z ^ 2 + p₂
    ^ 2 * q * z ^ 2 + p₁ * z + p₁ * z ^ 2 + p₁ * q * z + 2 * p₁ * p₂ * z ^ 3 + p₁ * p₂ * q * z ^
    2 + p₁ * p₂ ^ 2 * z ^ 2 + p₁ * p₂ ^ 2 * z ^ 4 + p₁ * p₂ ^ 2 * q * z ^ 3 + p₁ ^ 2 * z + p₁ ^ 2
    * z ^ 2 + p₁ ^ 2 * q * z ^ 2 + p₁ ^ 2 * p₂ * z ^ 2 + p₁ ^ 2 * p₂ * z ^ 4 + p₁ ^ 2 * p₂ * q *
    z ^ 3 + 2 * p₁ ^ 2 * p₂ ^ 2 * z ^ 3 + p₁ ^ 2 * p₂ ^ 2 * q * z ^ 4) * hq + (p₂ + p₂ * q + p₂ *
    q ^ 2 + p₂ ^ 2 + p₂ ^ 2 * q + p₂ ^ 2 * q ^ 2 + p₁ + p₁ * q + p₁ * q ^ 2 - 2 * p₁ * p₂ + 2 *
    p₁ * p₂ * z - p₁ * p₂ * q ^ 2 * z + p₁ * p₂ * q ^ 2 * z ^ 2 + p₁ * p₂ ^ 2 - p₁ * p₂ ^ 2 * z +
    p₁ * p₂ ^ 2 * z ^ 2 + p₁ * p₂ ^ 2 * q * z + p₁ * p₂ ^ 2 * q ^ 2 * z + p₁ ^ 2 + p₁ ^ 2 * q +
    p₁ ^ 2 * q ^ 2 + p₁ ^ 2 * p₂ - p₁ ^ 2 * p₂ * z + p₁ ^ 2 * p₂ * z ^ 2 + p₁ ^ 2 * p₂ * q * z +
    p₁ ^ 2 * p₂ * q ^ 2 * z - 2 * p₁ ^ 2 * p₂ ^ 2 + 2 * p₁ ^ 2 * p₂ ^ 2 * z - p₁ ^ 2 * p₂ ^ 2 * q
    * z + p₁ ^ 2 * p₂ ^ 2 * q * z ^ 2) * hz

/-- The square of the polynomial is `3` times the polynomial for `ζ²`. -/
theorem poly_mul_self {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {p q : B} (hp : p ^ 3 = 1)
    (hq : q ^ 3 = 1) : poly k ζ p q * poly k ζ p q = 3 * poly k (ζ ^ 2) p q := by
  have hz := algebraMap_rel (B := B) hζ
  simp only [poly, Algebra.smul_def, map_pow]
  generalize algebraMap k B ζ = z at hz
  linear_combination (2 + 2 * q * z + 2 * q * z ^ 2 + 2 * q ^ 2 * z + 2 * q ^ 2 * z ^ 2 + 2 * q ^
    2 * z ^ 3 + 2 * q ^ 3 * z ^ 2 + 2 * q ^ 3 * z ^ 4 + 2 * q ^ 4 * z ^ 3 + p + 2 * p * q * z + 3
    * p * q ^ 2 * z ^ 2 + 2 * p * q ^ 3 * z ^ 3 + p * q ^ 4 * z ^ 4) * hp + (2 + 2 * z ^ 2 + 2 *
    z ^ 4 + q + 2 * q * z ^ 3 + 2 * p * z + 2 * p * z ^ 2 + 2 * p * z ^ 3 + 2 * p * q * z + p * q
    * z ^ 4 + 2 * p ^ 2 * z + 2 * p ^ 2 * z ^ 2 + 2 * p ^ 2 * z ^ 3 + 3 * p ^ 2 * q * z ^ 2) * hq
    + (2 - 2 * z + 2 * z ^ 2 + 2 * q * z + 2 * q ^ 2 * z + 2 * p * z + 2 * p * q + 2 * p * q * z
    - 2 * p * q * z ^ 2 + 2 * p * q ^ 2 + 2 * p ^ 2 * z + 2 * p ^ 2 * q + 2 * p ^ 2 * q ^ 2 + 2 *
    p ^ 2 * q ^ 2 * z - 2 * p ^ 2 * q ^ 2 * z ^ 2) * hz

/-- The product of the polynomials for `ζ` and `ζ²` is `9`. -/
theorem poly_mul_poly_sq {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {p q : B} (hp : p ^ 3 = 1)
    (hq : q ^ 3 = 1) : poly k ζ p q * poly k (ζ ^ 2) p q = 9 := by
  have hz := algebraMap_rel (B := B) hζ
  simp only [poly, Algebra.smul_def, map_pow]
  generalize algebraMap k B ζ = z at hz
  linear_combination (2 + q * z + 2 * q * z ^ 2 + q * z ^ 4 + q ^ 2 * z + 2 * q ^ 2 * z ^ 2 + 2 *
    q ^ 2 * z ^ 4 + q ^ 2 * z ^ 5 + 2 * q ^ 3 * z ^ 3 + 2 * q ^ 3 * z ^ 6 + q ^ 4 * z ^ 4 + q ^ 4
    * z ^ 5 + p + p * q * z + p * q * z ^ 2 + p * q ^ 2 * z ^ 2 + p * q ^ 2 * z ^ 3 + p * q ^ 2 *
    z ^ 4 + p * q ^ 3 * z ^ 4 + p * q ^ 3 * z ^ 5 + p * q ^ 4 * z ^ 6) * hp + (2 + 2 * z ^ 3 + 2
    * z ^ 6 + q + q * z ^ 4 + q * z ^ 5 + p * z + 2 * p * z ^ 2 + 2 * p * z ^ 4 + p * z ^ 5 + p *
    q * z + p * q * z ^ 2 + p * q * z ^ 6 + p ^ 2 * z + 2 * p ^ 2 * z ^ 2 + 2 * p ^ 2 * z ^ 4 + p
    ^ 2 * z ^ 5 + p ^ 2 * q * z ^ 2 + p ^ 2 * q * z ^ 3 + p ^ 2 * q * z ^ 4) * hq + (-4 + 4 * z -
    2 * z ^ 3 + 2 * z ^ 4 + 3 * q - 2 * q * z + q * z ^ 2 + q * z ^ 3 + 3 * q ^ 2 - 2 * q ^ 2 * z
    + q ^ 2 * z ^ 2 + q ^ 2 * z ^ 3 + 3 * p - 2 * p * z + p * z ^ 2 + p * z ^ 3 + 2 * p * q + p *
    q * z ^ 2 - p * q * z ^ 3 + p * q * z ^ 4 + 2 * p * q ^ 2 - p * q ^ 2 * z + 2 * p * q ^ 2 * z
    ^ 2 + 3 * p ^ 2 - 2 * p ^ 2 * z + p ^ 2 * z ^ 2 + p ^ 2 * z ^ 3 + 2 * p ^ 2 * q - p ^ 2 * q *
    z + 2 * p ^ 2 * q * z ^ 2 + 2 * p ^ 2 * q ^ 2 + p ^ 2 * q ^ 2 * z ^ 2 - p ^ 2 * q ^ 2 * z ^ 3
    + p ^ 2 * q ^ 2 * z ^ 4) * hz

/-- The value of the polynomial at `(g, g²)` for a `g` with `g³ = 1`. -/
theorem poly_self_sq (ζ : k) {g : B} (hg : g ^ 3 = 1) :
    poly k ζ g (g ^ 2) = (1 + 2 * ζ ^ 2) • (1 : B) + (2 + ζ) • (g + g ^ 2) := by
  simp only [poly, Algebra.smul_def, map_pow, map_add, map_mul, map_one, map_ofNat]
  generalize algebraMap k B ζ = z
  linear_combination (2 * z ^ 2 + g + g * z + g ^ 2 * z + g ^ 3 * z ^ 2) * hg

end Polynomial

section Tensor

variable (k : Type*) {A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- The two-tensor `∑ ζ^(-a b) g^a ⊗ g^b`, the sum over `a`, `b` in `{0, 1, 2}`. -/
def tensor (ζ : k) (g : A) : A ⊗[k] A :=
  poly k ζ (g ⊗ₜ[k] (1 : A)) ((1 : A) ⊗ₜ[k] g)

/-- The normalised two-tensor `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, when `3` is invertible. -/
def rMatrix [Invertible (3 : k)] (ζ : k) (g : A) : A ⊗[k] A :=
  (⅟3 : k) • tensor k ζ g

variable {k}

/-- The cube of `g ⊗ 1` is `1` when `g³ = 1`. -/
theorem tmul_one_pow_three {g : A} (hg : g ^ 3 = 1) : (g ⊗ₜ[k] (1 : A)) ^ 3 = 1 := by
  rw [Algebra.TensorProduct.tmul_pow, hg, one_pow, Algebra.TensorProduct.one_def]

/-- The cube of `1 ⊗ g` is `1` when `g³ = 1`. -/
theorem one_tmul_pow_three {g : A} (hg : g ^ 3 = 1) : ((1 : A) ⊗ₜ[k] g) ^ 3 = 1 := by
  rw [Algebra.TensorProduct.tmul_pow, hg, one_pow, Algebra.TensorProduct.one_def]

/-- The tensor is symmetric. -/
theorem comm_tensor (ζ : k) (g : A) : TensorProduct.comm k A A (tensor k ζ g) = tensor k ζ g := by
  have h := poly_comm ζ ((1 : A) ⊗ₜ[k] g) (g ⊗ₜ[k] (1 : A))
  have e : ∀ X : A ⊗[k] A, TensorProduct.comm k A A X = Algebra.TensorProduct.comm k A A X :=
    fun X => rfl
  rw [e]
  simp only [tensor, poly, map_add, map_mul, map_pow, map_smul, map_one,
    Algebra.TensorProduct.comm_tmul] at h ⊢
  exact h

/-- First hexagon identity up to the scalar `3`: `3 (Δ ⊗ id) T = T₁₃ T₂₃`. -/
theorem comulFst_tensor {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A} (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) :
    3 * comulFst k A (tensor k ζ g) = leg13 k (tensor k ζ g) * leg23 k (tensor k ζ g) := by
  have hq : (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] g) ^ 3 = 1 := by
    rw [Algebra.TensorProduct.tmul_pow, hg3, ← Algebra.TensorProduct.one_def, one_pow,
      ← Algebra.TensorProduct.one_def]
  have key := poly_mul_poly (k := k) hζ ((g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A))
    (((1 : A) ⊗ₜ[k] g) ⊗ₜ[k] (1 : A)) hq
  have e1 : comulFst k A (g ⊗ₜ[k] (1 : A)) =
      ((g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) * (((1 : A) ⊗ₜ[k] g) ⊗ₜ[k] (1 : A)) := by
    rw [comulFst, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      hg.comul_eq_tmul_self, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]
  have e2 : comulFst k A ((1 : A) ⊗ₜ[k] g) = ((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] g := by
    rw [comulFst, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      Algebra.TensorProduct.one_def]
  simp only [tensor, poly, map_add, map_mul, map_pow, map_smul, map_one, leg13_tmul,
    leg23_tmul, e1, e2] at key ⊢
  exact key.symm

/-- Second hexagon identity up to the scalar `3`: `3 (id ⊗ Δ) T = T₁₃ T₁₂`. -/
theorem comulSnd_tensor {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A} (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) :
    3 * comulSnd k A (tensor k ζ g) = leg13 k (tensor k ζ g) * leg12 k (tensor k ζ g) := by
  have hp : ((g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)) ^ 3 = 1 := by
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, hg3, one_pow,
      ← Algebra.TensorProduct.one_def, ← Algebra.TensorProduct.one_def]
  have key := poly_mul_poly (k := k) hζ (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] g)
    (((1 : A) ⊗ₜ[k] g) ⊗ₜ[k] (1 : A)) hp
  rw [poly_comm ζ _ ((g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)),
    poly_comm ζ _ ((g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A)),
    poly_comm ζ _ ((g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A))] at key
  have e1 : comulSnd k A (g ⊗ₜ[k] (1 : A)) = (g ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A) := by
    rw [comulSnd_apply, LinearMap.lTensor_tmul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def, TensorProduct.assoc_symm_tmul]
  have e2 : comulSnd k A ((1 : A) ⊗ₜ[k] g) =
      (((1 : A) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] g) * (((1 : A) ⊗ₜ[k] g) ⊗ₜ[k] (1 : A)) := by
    rw [comulSnd_apply, LinearMap.lTensor_tmul, hg.comul_eq_tmul_self,
      TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one]
  simp only [tensor, poly, map_add, map_mul, map_pow, map_smul, map_one, leg13_tmul,
    leg12_tmul, e1, e2] at key ⊢
  exact key.symm

end Tensor

section Normalised

variable {k : Type*} {A : Type*} [CommRing k] [CommRing A] [HopfAlgebra k A]

/-- The antipode of a group-like element of order three is its square. -/
theorem antipode_eq_sq {g : A} (hg : IsGroupLikeElem k g) (hg3 : g ^ 3 = 1) :
    antipode k g = g ^ 2 := by
  calc antipode k g = g ^ 3 * antipode k g := by rw [hg3, one_mul]
    _ = g ^ 2 * (g * antipode k g) := by ring
    _ = g ^ 2 := by rw [hg.mul_antipode_cancel, mul_one]

/-- The map `α ⊗ β ↦ S(β) α` sends the tensor to the value of the polynomial at `(g, g²)`. -/
theorem mul'_comm_lTensor_antipode_tensor (ζ : k) {g : A} (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) :
    LinearMap.mul' k A (TensorProduct.comm k A A ((antipode k).lTensor A (tensor k ζ g))) =
      poly k ζ g (g ^ 2) := by
  have hS := antipode_eq_sq hg hg3
  have hS2 : antipode k (g ^ 2) = (g ^ 2) ^ 2 := by
    calc antipode k (g ^ 2) = antipode k (g * g) := by rw [sq]
      _ = (g ^ 2) ^ 2 := by rw [antipode_mul_antidistrib, hS, ← sq]
  simp only [tensor, poly, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_pow, one_pow, mul_one, one_mul, map_add, map_smul,
    LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.mul'_apply, hS, hS2,
    antipode_one]
  simp only [Algebra.smul_def]
  ring

/-- The square of a root of `X² + X + 1` is again a root. -/
theorem sq_rel {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by
  linear_combination (ζ ^ 2 - ζ + 1) * hζ

/-- The fourth power of a root of `X² + X + 1` is the root itself. -/
theorem sq_sq {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) : (ζ ^ 2) ^ 2 = ζ := by
  linear_combination (ζ ^ 2 - ζ) * hζ

variable [Invertible (3 : k)]

/-- In a `k`-algebra, an identity `3 L = P Q` gives `⅓ L = (⅓ P) (⅓ Q)`. -/
theorem invOf_three_smul_eq_mul {B : Type*} [Ring B] [Algebra k B] {L P Q : B}
    (h : 3 * L = P * Q) : (⅟3 : k) • L = ((⅟3 : k) • P) * ((⅟3 : k) • Q) := by
  have h3 : (3 : B) * L = (3 : k) • L := by rw [Algebra.smul_def, map_ofNat]
  rw [smul_mul_smul_comm, ← h, h3, smul_smul, mul_assoc, invOf_mul_self, mul_one]

/-- The normalised tensor is symmetric. -/
theorem comm_rMatrix (ζ : k) (g : A) :
    TensorProduct.comm k A A (rMatrix k ζ g) = rMatrix k ζ g := by
  rw [rMatrix, map_smul, comm_tensor]

/-- The square of the normalised tensor for `ζ` is the normalised tensor for `ζ²`. -/
theorem rMatrix_mul_self {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A} (hg3 : g ^ 3 = 1) :
    rMatrix k ζ g * rMatrix k ζ g = rMatrix k (ζ ^ 2) g :=
  (invOf_three_smul_eq_mul
    (poly_mul_self hζ (tmul_one_pow_three hg3) (one_tmul_pow_three hg3)).symm).symm

/-- The normalised tensors for `ζ` and `ζ²` are inverse to each other. -/
theorem rMatrix_mul_rMatrix_sq {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A} (hg3 : g ^ 3 = 1) :
    rMatrix k ζ g * rMatrix k (ζ ^ 2) g = 1 := by
  have h := poly_mul_poly_sq hζ (tmul_one_pow_three (k := k) hg3) (one_tmul_pow_three hg3)
  have h9 : (9 : A ⊗[k] A) = (3 : k) • ((3 : k) • (1 : A ⊗[k] A)) := by
    rw [smul_smul, Algebra.smul_def, mul_one, map_mul, map_ofNat]
    norm_num
  have hk : (⅟3 * ⅟3 * 3 * 3 : k) = 1 := by
    rw [mul_assoc, mul_mul_mul_comm, invOf_mul_self, one_mul]
  rw [rMatrix, rMatrix, smul_mul_smul_comm, tensor, tensor, h, h9, smul_smul, smul_smul, hk,
    one_smul]

/-- For a group-like element `g` of order three in a commutative and cocommutative Hopf
algebra in which `3` is invertible, and a root `ζ` of `X² + X + 1`, the tensor
`⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrix [Coalgebra.IsCocomm k A] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)
    {g : A} (hg : IsGroupLikeElem k g) (hg3 : g ^ 3 = 1) :
    IsUniversalRMatrix k (rMatrix k ζ g) where
  isUnit := IsUnit.of_mul_eq_one _ (rMatrix_mul_rMatrix_sq hζ hg3)
  mul_comul x := by rw [Coalgebra.comm_comul, mul_comm]
  comul_fst := by
    rw [← comulFst_apply]
    simp only [rMatrix, map_smul]
    exact invOf_three_smul_eq_mul (comulFst_tensor hζ hg hg3)
  comul_snd := by
    rw [← comulSnd_apply]
    simp only [rMatrix, map_smul]
    exact invOf_three_smul_eq_mul (comulSnd_tensor hζ hg hg3)

/-- The Drinfeld element of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is `⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`. -/
theorem drinfeldElement_rMatrix (ζ : k) {g : A} (hg : IsGroupLikeElem k g) (hg3 : g ^ 3 = 1) :
    drinfeldElement k (rMatrix k ζ g) =
      (⅟3 : k) • ((1 + 2 * ζ ^ 2) • (1 : A) + (2 + ζ) • (g + g ^ 2)) := by
  rw [drinfeldElement, rMatrix, map_smul, map_smul, map_smul,
    mul'_comm_lTensor_antipode_tensor ζ hg hg3, poly_self_sq ζ hg3]

/-- The Drinfeld element of `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is fixed by the antipode. -/
theorem antipode_drinfeldElement_rMatrix (ζ : k) {g : A} (hg : IsGroupLikeElem k g)
    (hg3 : g ^ 3 = 1) :
    antipode k (drinfeldElement k (rMatrix k ζ g)) = drinfeldElement k (rMatrix k ζ g) := by
  have hS := antipode_eq_sq hg hg3
  have hS2 : antipode k (g ^ 2) = g := by
    calc antipode k (g ^ 2) = antipode k (g * g) := by rw [sq]
      _ = g ^ 2 * g ^ 2 := by rw [antipode_mul_antidistrib, hS]
      _ = g ^ 3 * g := by ring
      _ = g := by rw [hg3, one_mul]
  rw [drinfeldElement_rMatrix ζ hg hg3, map_smul, map_add, map_smul, map_smul, map_add,
    antipode_one, hS, hS2, add_comm (g ^ 2) g]

/-- The monodromy `R₂₁ R` of `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is the same tensor for `ζ²`. -/
theorem comm_rMatrix_mul_rMatrix {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A} (hg3 : g ^ 3 = 1) :
    TensorProduct.comm k A A (rMatrix k ζ g) * rMatrix k ζ g = rMatrix k (ζ ^ 2) g := by
  rw [comm_rMatrix, rMatrix_mul_self hζ hg3]

/-- The square of the monodromy `R₂₁ R` of `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` is `R` itself. -/
theorem comm_rMatrix_mul_rMatrix_mul_self {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) {g : A}
    (hg3 : g ^ 3 = 1) :
    (TensorProduct.comm k A A (rMatrix k ζ g) * rMatrix k ζ g) *
      (TensorProduct.comm k A A (rMatrix k ζ g) * rMatrix k ζ g) = rMatrix k ζ g := by
  rw [comm_rMatrix_mul_rMatrix hζ hg3, rMatrix_mul_self (sq_rel hζ) hg3, sq_sq hζ]

end Normalised

section GroupAlgebra

variable (k : Type*) [CommRing k]

/-- The generator of the group algebra of the group `ℤ/3`. -/
noncomputable def gen : MonoidAlgebra k (Multiplicative (ZMod 3)) :=
  MonoidAlgebra.of k (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)

/-- The generator has order three. -/
theorem gen_pow_three : gen k ^ 3 = 1 := by
  rw [gen, ← map_pow, show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 from by decide, map_one]

/-- The generator is group-like. -/
theorem isGroupLikeElem_gen : IsGroupLikeElem k (gen k) :=
  MonoidAlgebra.isGroupLikeElem_of _

/-- The R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of `ℤ/3` is not `1 ⊗ 1`. -/
theorem rMatrix_gen_ne_one [Nontrivial k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) : rMatrix k ζ (gen k) ≠ 1 := by
  intro h
  have h' := congrArg (tensorForm
    ((MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord (Multiplicative.ofAdd 1))
    ((MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord (Multiplicative.ofAdd 1))) h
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
  simp only [rMatrix, tensor, poly, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_pow, one_pow, mul_one,
    one_mul, map_add, map_smul, tensorForm_tmul, e0, e1, e2, smul_eq_mul, mul_zero, add_zero,
    zero_add] at h'
  have hz : ζ ^ 2 = 0 := by
    calc ζ ^ 2 = 3 * (⅟3 * ζ ^ 2) := by rw [← mul_assoc, mul_invOf_self, one_mul]
      _ = 0 := by rw [h', mul_zero]
  have h1 : (1 : k) = 0 := by linear_combination ζ * hz - (ζ - 1) * hζ
  exact one_ne_zero h1

/-- The monodromy `Q = R₂₁ R` of the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` of the group algebra of
`ℤ/3` is not an involution: `Q² ≠ 1`. -/
theorem comm_rMatrix_mul_rMatrix_mul_self_ne_one [Nontrivial k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (TensorProduct.comm k _ _ (rMatrix k ζ (gen k)) * rMatrix k ζ (gen k)) *
      (TensorProduct.comm k _ _ (rMatrix k ζ (gen k)) * rMatrix k ζ (gen k)) ≠ 1 := by
  rw [comm_rMatrix_mul_rMatrix_mul_self hζ (gen_pow_three k)]
  exact rMatrix_gen_ne_one k hζ

end GroupAlgebra

end CyclicThree

end Hopf
