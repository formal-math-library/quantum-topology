/-
The group algebra of the group of order three as a ribbon Hopf algebra with integral, and the
framed unknot.
-/
import Canon.Lemmas.Hopf.CyclicThree
import Canon.Lemmas.Hopf.GroupSum
import Canon.Lemmas.Hopf.UniversalInvariant
import Canon.Lemmas.Inertia.Basic

/-!
# The ribbon element of the group algebra of `ℤ/3` and the framed unknot

The group algebra of `ℤ/3` with generator `g` and the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b`, for a
root `ζ` of `X² + X + 1`, has the ribbon element `v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))`, and the
form `λ` that reads the coefficient of the unit is an integral.  This file collects what the
Hennings invariant of a framed unknot needs from this algebra, and the two ingredients of that
invariant which do not depend on the algebra.

## Main results

* `Hopf.CyclicThree.ribbon_mul`: `v` and `w = ⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))` are inverse to
  each other and each is the square of the other.
* `Hopf.CyclicThree.inverse_ribbon_gen`: in the group algebra `v⁻¹ = w` and `v³ = w³ = 1`.
* `Hopf.CyclicThree.coeffOne_gen`: the values of `λ` on `1`, `g` and `g²`.
* `Hopf.CyclicThree.coeffOne_ribbon_gen`: `λ(v) = ⅓ (1 + 2 ζ²)` and `λ(v⁻¹) = ⅓ (1 + 2 ζ)` are
  invertible, with inverses `-(1 + 2 ζ²)` and `-(1 + 2 ζ)`.
* `Diagram.Sliced.posInertia_trivial_one`, `Diagram.Sliced.negInertia_trivial_one`: the linking
  matrix of the unknot with framing `m` has one positive eigenvalue when `m > 0` and one negative
  eigenvalue when `m < 0`.
* `Hopf.piTensorForm_tprod_mul_universalInvariant_trivial_one`: on the trivial one-component
  bottom tangle a form `λ` takes the value `λ(a)` on `a` times the universal invariant.
-/

open TensorProduct

namespace Diagram.Sliced

open BottomWord

/-- The linking matrix of the trivial arc with added framing `m`, over the reals, is the
`1 × 1` matrix `m`. -/
theorem map_bottomLinkingMatrix_trivial_one (m : ℤ) :
    (bottomLinkingMatrix (trivial 1) 1 + Matrix.diagonal fun _ : Fin 1 => m).map
      (Int.cast : ℤ → ℝ) = Matrix.diagonal fun _ => (m : ℝ) := by
  have hw : bottomLinkingMatrix (trivial 1) 1 = 0 := by decide
  rw [hw, zero_add, Matrix.diagonal_map (by simp)]

/-- The linking matrix of the unknot with framing `m`, presented by the trivial arc, has one
positive eigenvalue when `m > 0` and none otherwise. -/
theorem posInertia_trivial_one (m : ℤ) :
    ((bottomLinkingMatrix (trivial 1) 1 + Matrix.diagonal fun _ : Fin 1 => m).map
      (Int.cast : ℤ → ℝ)).posInertia = if 0 < m then 1 else 0 := by
  rw [map_bottomLinkingMatrix_trivial_one, Matrix.posInertia_diagonal, Fintype.card_subtype]
  by_cases h : 0 < m
  · rw [if_pos h, Finset.filter_true_of_mem fun _ _ => Int.cast_pos.mpr h]
    rfl
  · rw [if_neg h, Finset.filter_false_of_mem fun _ _ h2 => h (Int.cast_pos.mp h2)]
    rfl

/-- The linking matrix of the unknot with framing `m`, presented by the trivial arc, has one
negative eigenvalue when `m < 0` and none otherwise. -/
theorem negInertia_trivial_one (m : ℤ) :
    ((bottomLinkingMatrix (trivial 1) 1 + Matrix.diagonal fun _ : Fin 1 => m).map
      (Int.cast : ℤ → ℝ)).negInertia = if m < 0 then 1 else 0 := by
  rw [map_bottomLinkingMatrix_trivial_one, Matrix.negInertia_diagonal, Fintype.card_subtype]
  by_cases h : m < 0
  · rw [if_pos h, Finset.filter_true_of_mem fun _ _ => Int.cast_lt_zero.mpr h]
    rfl
  · rw [if_neg h, Finset.filter_false_of_mem fun _ _ h2 => h (Int.cast_lt_zero.mp h2)]
    rfl

end Diagram.Sliced

namespace Hopf

open Diagram.Sliced BottomWord

section Unknot

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- On the trivial one-component bottom tangle, whose universal invariant is `1`, a form `λ`
takes the value `λ(a)` on `a` times the universal invariant. -/
theorem piTensorForm_tprod_mul_universalInvariant_trivial_one (R : A ⊗[k] A) (v : A)
    (lam : A →ₗ[k] k) (x : Fin 1 → A) :
    piTensorForm k (fun _ : Fin 1 => lam)
        (PiTensorProduct.tprod k x * universalInvariant k R v (trivial 1) 1) = lam (x 0) := by
  rw [universalInvariant_trivial_one, mul_one, piTensorForm_tprod]
  simp

end Unknot

namespace CyclicThree

variable {𝕜 : Type*} [CommRing 𝕜] [Invertible (3 : 𝕜)]

/-- In a commutative algebra, for `g` with `g³ = 1` and a root `ζ` of `X² + X + 1`, the
elements `⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` and `⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))` are
inverse to each other and each is the square of the other. -/
theorem ribbon_mul {C : Type*} [CommRing C] [Algebra 𝕜 C] {ζ : 𝕜}
    (hζ : ζ ^ 2 + ζ + 1 = 0) {g : C} (hg : g ^ 3 = 1) :
    ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : C) + (2 + ζ) • (g + g ^ 2))) *
        ((⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : C) + (2 + ζ ^ 2) • (g + g ^ 2))) = 1 ∧
      ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : C) + (2 + ζ) • (g + g ^ 2))) *
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : C) + (2 + ζ) • (g + g ^ 2))) =
        (⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : C) + (2 + ζ ^ 2) • (g + g ^ 2)) ∧
      ((⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : C) + (2 + ζ ^ 2) • (g + g ^ 2))) *
        ((⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : C) + (2 + ζ ^ 2) • (g + g ^ 2))) =
        (⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : C) + (2 + ζ) • (g + g ^ 2)) := by
  have hc : 3 * algebraMap 𝕜 C (⅟3) = 1 := by
    rw [← map_ofNat (algebraMap 𝕜 C) 3, ← map_mul, mul_invOf_self, map_one]
  have hz : algebraMap 𝕜 C ζ ^ 2 + algebraMap 𝕜 C ζ + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one (algebraMap 𝕜 C), ← map_add, hζ, map_zero]
  simp only [Algebra.smul_def, map_add, map_mul, map_pow, map_one, map_ofNat, mul_one]
  generalize algebraMap 𝕜 C (⅟3) = c at hc
  generalize algebraMap 𝕜 C ζ = z at hz
  have hs : (g + g ^ 2) * (g + g ^ 2) = (g + g ^ 2) + 2 := by linear_combination (2 + g) * hg
  generalize g + g ^ 2 = s at hs ⊢
  refine ⟨?_, ?_, ?_⟩
  · linear_combination c ^ 2 * (6 * z + (2 * z ^ 2 - z + 8) * s) * hz +
      c ^ 2 * (2 + z) * (2 + z ^ 2) * hs + (3 * c + 1) * hc
  · linear_combination c ^ 2 * ((4 * z ^ 2 - 4 * z + 6) + (4 * z + 2) * s) * hz +
      c ^ 2 * (2 + z) ^ 2 * hs + c * (1 + 2 * z + (2 + z ^ 2) * s) * hc
  · linear_combination c ^ 2 * ((2 * z ^ 2 - 2 * z + 6) + (z ^ 2 + 3 * z + 2) * s) * hz +
      c ^ 2 * (2 + z ^ 2) ^ 2 * hs + c * (1 + 2 * z ^ 2 + (2 + z) * s) * hc

/-- If `x y = 1` and `x² = y` then `x³ = 1`. -/
theorem pow_three_eq_one {M : Type*} [CommMonoid M] {x y : M} (hxy : x * y = 1)
    (hxx : x * x = y) : x ^ 3 = 1 := by
  rw [pow_succ, pow_two, hxx, mul_comm, hxy]

omit [Invertible (3 : 𝕜)] in
variable (𝕜) in
/-- The coefficients of the unit in `1`, `g` and `g²`. -/
theorem coeffOne_gen :
    coeffOne 𝕜 (Multiplicative (ZMod 3)) 1 = 1 ∧
      coeffOne 𝕜 (Multiplicative (ZMod 3)) (gen 𝕜) = 0 ∧
      coeffOne 𝕜 (Multiplicative (ZMod 3)) (gen 𝕜 ^ 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [MonoidAlgebra.one_def, coeffOne_single, if_pos rfl]
  · rw [gen, MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]
  · rw [gen, ← map_pow, MonoidAlgebra.of_apply, coeffOne_single, if_neg (by decide)]

/-- In the group algebra of `ℤ/3` the inverse of `v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` is
`w = ⅓ ((1 + 2 ζ) + (2 + ζ²) (g + g²))`, and `v³ = w³ = 1`. -/
theorem inverse_ribbon_gen {ζ : 𝕜} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Ring.inverse ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
        (2 + ζ) • (gen 𝕜 + gen 𝕜 ^ 2))) =
        (⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ ^ 2) • (gen 𝕜 + gen 𝕜 ^ 2)) ∧
      ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
        (2 + ζ) • (gen 𝕜 + gen 𝕜 ^ 2))) ^ 3 = 1 ∧
      ((⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
        (2 + ζ ^ 2) • (gen 𝕜 + gen 𝕜 ^ 2))) ^ 3 = 1 := by
  obtain ⟨hvw, hvv, hww⟩ := ribbon_mul (C := MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) hζ
    (gen_pow_three 𝕜)
  exact ⟨ringInverse_eq_of_mul_eq_one hvw ((mul_comm _ _).trans hvw),
    pow_three_eq_one hvw hvv, pow_three_eq_one ((mul_comm _ _).trans hvw) hww⟩

/-- The integral `λ` that reads the coefficient of the unit takes the values
`λ(v) = ⅓ (1 + 2 ζ²)` and `λ(w) = ⅓ (1 + 2 ζ)` on the ribbon element `v` and its inverse `w`;
their inverses are `-(1 + 2 ζ²)` and `-(1 + 2 ζ)`. -/
theorem coeffOne_ribbon_gen {ζ : 𝕜} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    coeffOne 𝕜 (Multiplicative (ZMod 3))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ ^ 2) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ) • (gen 𝕜 + gen 𝕜 ^ 2))) * -(1 + 2 * ζ ^ 2) = 1 ∧
      coeffOne 𝕜 (Multiplicative (ZMod 3))
        ((⅟3 : 𝕜) • ((1 + 2 * ζ) • (1 : MonoidAlgebra 𝕜 (Multiplicative (ZMod 3))) +
          (2 + ζ ^ 2) • (gen 𝕜 + gen 𝕜 ^ 2))) * -(1 + 2 * ζ) = 1 := by
  obtain ⟨h1, hg, hg2⟩ := coeffOne_gen 𝕜
  have h3 : (⅟3 : 𝕜) * 3 = 1 := invOf_mul_self 3
  constructor
  · simp only [map_smul, map_add, h1, hg, hg2, smul_eq_mul]
    linear_combination (-⅟3 * (4 + 4 * ζ ^ 2 - 4 * ζ)) * hζ + h3
  · simp only [map_smul, map_add, h1, hg, hg2, smul_eq_mul]
    linear_combination (-4 * ⅟3) * hζ + h3

end CyclicThree

end Hopf
