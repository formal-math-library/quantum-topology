/-
Values of the Duflo function and of the Duflo–Kirillov map of a Lie superalgebra.
-/
import Canon.LieSuper.Duflo
import Canon.Lemmas.LieSuper.SymmetricAlgebra
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# Lemmas on the Duflo–Kirillov map

Values in low degrees of the differential operator of a functional, of the square root of the
Duflo function and of the Duflo–Kirillov map.

* `diffOp_one`, `diffOp_ι`, `diffOp_ι_mul_ι`, `diffOp_ι_pow`: the operator `∂_F`.
* `diffOp_ι_mul_of_even`: `∂_F (y u) = ∂_{F (y ·)} u + y ∂_F u` for an even `y ∈ g`.
* `diffOp_linearForm_mul_of_even`, `diffOp_comp_of_even`: for a purely even `g` the operator of
  a linear form is a derivation, and `∂_F ∘ ∂_G = ∂_{G * F}`.
* `adPow_two_ι_mul_ι`, `adPow_ι_pow`: the polynomial map `x ↦ (ad x)ⁿ`.
* `dufloSqrt_one`, `dufloSqrt_ι`, `dufloSqrt_ι_mul_ι`: the series `j^(1/2)` is
  `1 + (1/48) (str (ad x ad y) + (-1)^(|x| |y|) str (ad y ad x)) + ⋯`.
* `dufloSqrt_ι_pow_three`, `dufloSqrt_ι_pow_four_eq`: at an even `x` the series `j^(1/2)` has no
  cubic term and its quartic term pairs with `x⁴` to
  `-(1/240) str ((ad x)⁴) + (1/192) (str ((ad x)²))²`.
* `dufloKirillov_one`, `dufloKirillov_ι`, `dufloKirillov_ι_mul_ι`, `dufloKirillov_ι_pow_four`:
  the Duflo–Kirillov map.
* `dufloSqrt_of_bracket_eq_zero`, `dufloKirillov_of_bracket_eq_zero`: when the bracket is zero
  `j^(1/2) = 1` and the Duflo–Kirillov map is the symmetrization map.
-/

namespace LieSuper

open UniversalEnveloping SuperSymmetricAlgebra

section DiffOp

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  {g : LieSuperalgebraB R L} (F : SuperSymmetricAlgebra g →ₗ[R] R)

/-- The differential operator of a functional `F` sends the unit to `F 1`. -/
theorem diffOp_one : diffOp g F 1 = F 1 • (1 : SuperSymmetricAlgebra g) := by
  rw [diffOp, convolve_one]
  simp [Algebra.smul_def]

/-- The differential operator of a functional `F` on `x ∈ g`: `∂_F x = F x + F 1 x`. -/
theorem diffOp_ι (x : L) :
    diffOp g F (SuperSymmetricAlgebra.ι g x) =
      F (SuperSymmetricAlgebra.ι g x) • (1 : SuperSymmetricAlgebra g) +
        F 1 • SuperSymmetricAlgebra.ι g x := by
  rw [diffOp, convolve_ι]
  simp [Algebra.smul_def]

/-- The differential operator of a functional `F` on a product of two homogeneous elements of
`g`: `∂_F (x y) = F (x y) + F x y + (-1)^(|x| |y|) F y x + F 1 x y`. -/
theorem diffOp_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    diffOp g F (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      F (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) •
          (1 : SuperSymmetricAlgebra g) +
        F (SuperSymmetricAlgebra.ι g x) • SuperSymmetricAlgebra.ι g y +
        (-1 : R) ^ (i.val * j.val) •
          (F (SuperSymmetricAlgebra.ι g y) • SuperSymmetricAlgebra.ι g x) +
        F 1 • (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part i := hx
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  rw [diffOp, convolve_ι_mul_ι _ _ hx' hy']
  simp [Algebra.smul_def]

/-- The differential operator of a functional `F` on a power of an even element `x` of `g`:
`∂_F (xⁿ) = ∑ (n choose m) F (xᵐ) xⁿ⁻ᵐ`. -/
theorem diffOp_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    diffOp g F (SuperSymmetricAlgebra.ι g x ^ n) =
      ∑ m ∈ Finset.range (n + 1), n.choose m •
        (F (SuperSymmetricAlgebra.ι g x ^ m) • SuperSymmetricAlgebra.ι g x ^ (n - m)) := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hx
  rw [diffOp, convolve_ι_pow _ _ hx']
  simp [Algebra.smul_def]

/-- The differential operator is additive in the functional. -/
theorem diffOp_add (F G : SuperSymmetricAlgebra g →ₗ[R] R) :
    diffOp g (F + G) = diffOp g F + diffOp g G := by
  ext u
  rw [diffOp, diffOp, diffOp, LinearMap.add_apply, convolve_apply, convolve_apply, convolve_apply,
    LinearMap.comp_add, TensorProduct.map_add_left, LinearMap.add_apply, map_add]

/-- The differential operator is homogeneous in the functional. -/
theorem diffOp_smul (c : R) (F : SuperSymmetricAlgebra g →ₗ[R] R) :
    diffOp g (c • F) = c • diffOp g F := by
  ext u
  rw [diffOp, diffOp, LinearMap.smul_apply, convolve_apply, convolve_apply,
    LinearMap.comp_smul, TensorProduct.map_smul_left, LinearMap.smul_apply, map_smul]

/-- The commutator of a differential operator with the multiplication by an even element `y` of
`g` is the differential operator of the derivative `v ↦ F (y v)` of the functional:
`∂_F (y u) = ∂_{F (y ·)} u + y ∂_F u`. -/
theorem diffOp_ι_mul_of_even (F : SuperSymmetricAlgebra g →ₗ[R] R) {y : L} (hy : y ∈ g.part 0)
    (u : SuperSymmetricAlgebra g) :
    diffOp g F (SuperSymmetricAlgebra.ι g y * u) =
      diffOp g (F ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) u +
        SuperSymmetricAlgebra.ι g y * diffOp g F u := by
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hy
  have e2 : convolve (LieSuperalgebraB.abelian g.part g.isCompl)
      (Algebra.linearMap R (SuperSymmetricAlgebra g) ∘ₗ F)
      (LinearMap.id ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) u =
      SuperSymmetricAlgebra.ι g y * diffOp g F u := by
    rw [LinearMap.id_comp, ← LinearMap.comp_id (LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)),
      convolve_comp_mulLeft_of_commute]
    · rfl
    · intro v
      exact (Algebra.commutes (F v) (SuperSymmetricAlgebra.ι g y)).symm
  rw [diffOp, convolve_ι_mul_of_even _ _ hy', e2]
  rfl

/-- For a linear form `ξ` on `g` and an even `y ∈ g`, the derivative of the functional of `ξ` in
the direction `y` is the constant `ξ y`. -/
theorem linearForm_comp_mulLeft (ξ : L →ₗ[R] R) (y : L) :
    (ξ ∘ₗ linearPart g) ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y) =
      ξ y • (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap := by
  ext v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    linearPart_ι_mul_eq_counit_smul, map_smul, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

/-- The differential operator of the counit is the identity. -/
theorem diffOp_counit :
    diffOp g (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap = LinearMap.id :=
  LinearMap.ext fun u => counit_convolve_id u

/-- The Leibniz rule for the differential operator of a linear form `ξ` on `g` and a product with
an even element `y` of `g` on the left: `∂_ξ (y u) = ξ(y) u + y ∂_ξ u`. -/
theorem diffOp_linearForm_ι_mul_of_even (ξ : L →ₗ[R] R) {y : L} (hy : y ∈ g.part 0)
    (u : SuperSymmetricAlgebra g) :
    diffOp g (ξ ∘ₗ linearPart g) (SuperSymmetricAlgebra.ι g y * u) =
      ξ y • u + SuperSymmetricAlgebra.ι g y * diffOp g (ξ ∘ₗ linearPart g) u := by
  rw [diffOp_ι_mul_of_even _ hy, linearForm_comp_mulLeft, diffOp_smul, diffOp_counit,
    LinearMap.smul_apply, LinearMap.id_apply]

/-- For a purely even `g`, that is, for a Lie algebra, the differential operator of a linear form
`ξ` on `g` is a derivation of the symmetric algebra: `∂_ξ (a b) = ∂_ξ a b + a ∂_ξ b`. -/
theorem diffOp_linearForm_mul_of_even (h : ∀ y : L, y ∈ g.part 0) (ξ : L →ₗ[R] R)
    (a b : SuperSymmetricAlgebra g) :
    diffOp g (ξ ∘ₗ linearPart g) (a * b) =
      diffOp g (ξ ∘ₗ linearPart g) a * b + a * diffOp g (ξ ∘ₗ linearPart g) b := by
  induction a using UniversalEnveloping.induction_left with
  | one =>
    rw [one_mul, one_mul, diffOp_one, LinearMap.comp_apply, linearPart_one, map_zero, zero_smul,
      zero_mul, zero_add]
  | add u v hu hv => rw [add_mul, map_add, hu, hv, map_add, add_mul, add_mul]; abel
  | smul r u hu => rw [smul_mul_assoc, map_smul, hu, map_smul, smul_add, smul_mul_assoc,
      smul_mul_assoc]
  | ι_mul y u hu =>
    rw [mul_assoc, diffOp_linearForm_ι_mul_of_even ξ (h y), hu,
      diffOp_linearForm_ι_mul_of_even ξ (h y), add_mul, mul_add, mul_assoc, mul_assoc,
      smul_mul_assoc, add_assoc]

/-- For a purely even `g`, that is, for a Lie algebra, the composite of two differential
operators is the differential operator of the convolution of the two functionals, the product of
the two power series: `∂_F ∘ ∂_G = ∂_{G * F}`. -/
theorem diffOp_comp_of_even (h : ∀ y : L, y ∈ g.part 0)
    (F G : SuperSymmetricAlgebra g →ₗ[R] R) :
    diffOp g F ∘ₗ diffOp g G =
      diffOp g (convolve (LieSuperalgebraB.abelian g.part g.isCompl) G F) := by
  ext u
  rw [LinearMap.comp_apply]
  induction u using UniversalEnveloping.induction_left generalizing F G with
  | one =>
    rw [diffOp_one, map_smul, diffOp_one, diffOp_one, convolve_one, smul_smul]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add]
  | smul r u hu => rw [map_smul, map_smul, hu, map_smul]
  | ι_mul y u hu =>
    have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := h y
    have hconv : convolve (LieSuperalgebraB.abelian g.part g.isCompl) G F ∘ₗ
        LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y) =
        convolve (LieSuperalgebraB.abelian g.part g.isCompl)
            (G ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) F +
          convolve (LieSuperalgebraB.abelian g.part g.isCompl) G
            (F ∘ₗ LinearMap.mulLeft R (SuperSymmetricAlgebra.ι g y)) := by
      ext v
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, convolve_ι_mul_of_even _ _ hy',
        LinearMap.add_apply]
    rw [diffOp_ι_mul_of_even G (h y), map_add, hu, diffOp_ι_mul_of_even F (h y), hu, hu,
      diffOp_ι_mul_of_even _ (h y), hconv, diffOp_add, LinearMap.add_apply, add_assoc]

end DiffOp

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  {g : LieSuperalgebraB k L}

/-- The map `S(g) → g → End g` vanishes at the unit. -/
theorem bracket_linearPart_one : (g.bracket ∘ₗ linearPart g) 1 = 0 := by
  rw [LinearMap.comp_apply, linearPart_one, map_zero]

/-- The map `S(g) → g → End g` sends `x ∈ g` to `ad x`. -/
theorem bracket_linearPart_ι (x : L) :
    (g.bracket ∘ₗ linearPart g) (SuperSymmetricAlgebra.ι g x) = g.bracket x := by
  rw [LinearMap.comp_apply, linearPart_ι]

/-- The polarization of `x ↦ (ad x)²` at two homogeneous elements:
`ad x ad y + (-1)^(|x| |y|) ad y ad x`. -/
theorem adPow_two_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    adPow g 2 (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x) := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part i := hx
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  rw [adPow, convPow_two_ι_mul_ι bracket_linearPart_one hx' hy', bracket_linearPart_ι,
    bracket_linearPart_ι]

/-- On the `n`-th power of an even element `x`, the map `x ↦ (ad x)ⁿ` is `n! (ad x)ⁿ`. -/
theorem adPow_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    adPow g n (SuperSymmetricAlgebra.ι g x ^ n) = n.factorial • g.bracket x ^ n := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hx
  have h := convPow_ι_pow_self (g := LieSuperalgebraB.abelian g.part g.isCompl)
    (f := g.bracket ∘ₗ linearPart g) bracket_linearPart_one hx'
    (fun m => by rw [LinearMap.comp_apply, linearPart_ι_pow, map_zero]) n
  rwa [bracket_linearPart_ι] at h

variable (g) in
/-- The logarithm of `j^(1/2)` has no constant term. -/
theorem dufloLog_one : dufloLog g 1 = 0 := by
  rw [dufloLog, byDegree_one, LinearMap.smul_apply, modifiedBernoulli_zero, Rat.cast_zero,
    zero_smul]

/-- The logarithm of `j^(1/2)` has no linear term. -/
theorem dufloLog_ι (x : L) : dufloLog g (SuperSymmetricAlgebra.ι g x) = 0 := by
  rw [dufloLog, byDegree_ι, LinearMap.smul_apply, modifiedBernoulli_one, Rat.cast_zero,
    zero_smul]

/-- The quadratic term of the logarithm of `j^(1/2)`, polarized at two homogeneous elements:
`(1/48) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`. -/
theorem dufloLog_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    dufloLog g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (1 / 48 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x)) := by
  rw [dufloLog, byDegree_ι_mul_ι, LinearMap.smul_apply, LinearMap.comp_apply,
    adPow_two_ι_mul_ι hx hy, modifiedBernoulli_two, smul_eq_mul]
  norm_num

/-- The logarithm of `j^(1/2)` at the `n`-th power of an even element `x`:
`n! bₙ str ((ad x)ⁿ)`. -/
theorem dufloLog_ι_pow {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    dufloLog g (SuperSymmetricAlgebra.ι g x ^ n) =
      (modifiedBernoulli n : k) * (n.factorial * g.supertrace (g.bracket x ^ n)) := by
  rw [dufloLog, byDegree_ι_pow, LinearMap.smul_apply, LinearMap.comp_apply, adPow_ι_pow hx,
    map_nsmul, smul_eq_mul, nsmul_eq_mul]

section Sqrt

variable [FiniteDimensional k L]

variable (g) in
/-- The square root of the Duflo function has constant term one. -/
theorem dufloSqrt_one : dufloSqrt g 1 = 1 := by
  rw [dufloSqrt, byDegree_one, ← Nat.range_succ_eq_Iic, Finset.sum_range_one,
    LinearMap.smul_apply, convPow_zero_one]
  simp

/-- The square root of the Duflo function has no linear term. -/
theorem dufloSqrt_ι (x : L) : dufloSqrt g (SuperSymmetricAlgebra.ι g x) = 0 := by
  rw [dufloSqrt, byDegree_ι, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ,
    Finset.sum_range_one, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, convPow_zero_ι,
    convPow_one_ι (dufloLog_one g), dufloLog_ι, smul_zero, smul_zero, add_zero]

/-- The quadratic term of the square root of the Duflo function, polarized at two homogeneous
elements: `(1/48) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`. -/
theorem dufloSqrt_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (1 / 48 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x)) := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part i := hx
  have hy' : y ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part j := hy
  rw [dufloSqrt, byDegree_ι_mul_ι, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [convPow_zero_ι_mul, convPow_one_ι_mul_ι (dufloLog_one g) hx' hy',
    convPow_two_ι_mul_ι (dufloLog_one g) hx' hy', dufloLog_ι, dufloLog_ι,
    dufloLog_ι_mul_ι hx hy]
  simp

/-- The square root of the Duflo function at the `n`-th power of an element `x` of `g`: the sum
of the terms `F ^ m / m!`, `m ≤ n`, of the exponential series of its logarithm `F`. -/
theorem dufloSqrt_ι_pow (x : L) (n : ℕ) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ n) =
      ∑ m ∈ Finset.Iic n, (m.factorial : k)⁻¹ *
        convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) m
          (SuperSymmetricAlgebra.ι g x ^ n) := by
  rw [dufloSqrt, byDegree_ι_pow, LinearMap.sum_apply]
  rfl

/-- The quadratic term of the square root of the Duflo function at an even element `x`:
`(1/24) str ((ad x)²)`. -/
theorem dufloSqrt_ι_pow_two {x : L} (hx : x ∈ g.part 0) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 2) =
      (1 / 24 : k) * g.supertrace (g.bracket x ^ 2) := by
  rw [pow_two, dufloSqrt_ι_mul_ι hx hx, ZMod.val_zero, zero_mul, pow_zero, one_smul, map_add,
    ← pow_two]
  ring

/-- The square root of the Duflo function has no cubic term at an even element. -/
theorem dufloSqrt_ι_pow_three {x : L} (hx : x ∈ g.part 0) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 3) = 0 := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hx
  have h0 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 0
      (SuperSymmetricAlgebra.ι g x ^ 3) = 0 := convPow_zero_ι_pow _ x 2
  have h1 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 1
      (SuperSymmetricAlgebra.ι g x ^ 3) = 0 := by
    have h := convPow_one_ι_pow (f := dufloLog g) hx' 3
    have h' : dufloLog g (SuperSymmetricAlgebra.ι g x ^ 3) = 0 := by
      rw [dufloLog_ι_pow hx, modifiedBernoulli_of_odd (by decide), Rat.cast_zero, zero_mul]
    exact h.trans h'
  have h2 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 2
      (SuperSymmetricAlgebra.ι g x ^ 3) = 0 :=
    convPow_ι_pow_of_lt (dufloLog_one g) hx' (dufloLog_ι x) (by norm_num)
  have h3 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 3
      (SuperSymmetricAlgebra.ι g x ^ 3) = 0 :=
    convPow_ι_pow_of_lt (dufloLog_one g) hx' (dufloLog_ι x) (by norm_num)
  rw [dufloSqrt_ι_pow, ← Nat.range_succ_eq_Iic]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, mul_zero, add_zero]

/-- The quartic term of the square root of the Duflo function at an even element `x`:
`j^(1/2)` pairs with `x⁴` to `F (x⁴) + 3 F (x²)²` for its logarithm `F`. -/
theorem dufloSqrt_ι_pow_four {x : L} (hx : x ∈ g.part 0) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 4) =
      dufloLog g (SuperSymmetricAlgebra.ι g x ^ 4) +
        3 * dufloLog g (SuperSymmetricAlgebra.ι g x ^ 2) ^ 2 := by
  have hx' : x ∈ (LieSuperalgebraB.abelian g.part g.isCompl).part 0 := hx
  have h0 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 0
      (SuperSymmetricAlgebra.ι g x ^ 4) = 0 := convPow_zero_ι_pow _ x 3
  have h1 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 1
      (SuperSymmetricAlgebra.ι g x ^ 4) = dufloLog g (SuperSymmetricAlgebra.ι g x ^ 4) :=
    convPow_one_ι_pow hx' 4
  have h3 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 3
      (SuperSymmetricAlgebra.ι g x ^ 4) = 0 :=
    convPow_ι_pow_of_lt (dufloLog_one g) hx' (dufloLog_ι x) (by norm_num)
  have h4 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 4
      (SuperSymmetricAlgebra.ι g x ^ 4) = 0 :=
    convPow_ι_pow_of_lt (dufloLog_one g) hx' (dufloLog_ι x) (by norm_num)
  have h2 : convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) 2
      (SuperSymmetricAlgebra.ι g x ^ 4) =
        6 * dufloLog g (SuperSymmetricAlgebra.ι g x ^ 2) ^ 2 := by
    have e1 : dufloLog g (1 : UniversalEnveloping (LieSuperalgebraB.abelian g.part g.isCompl)) =
        0 := dufloLog_one g
    have eι : dufloLog g (UniversalEnveloping.ι (LieSuperalgebraB.abelian g.part g.isCompl) x) =
        0 := dufloLog_ι x
    rw [convPow_two_ι_pow hx']
    norm_num [Finset.sum_range_succ, Nat.choose, e1, eι]
    ring
  rw [dufloSqrt_ι_pow, ← Nat.range_succ_eq_Iic]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4]
  norm_num [Nat.factorial]
  ring

/-- The quartic term of the square root of the Duflo function at an even element `x`, in terms
of the supertraces of the powers of `ad x`:
`4! (-(1/5760) str ((ad x)⁴) + (1/2) ((1/48) str ((ad x)²))²)`. -/
theorem dufloSqrt_ι_pow_four_eq {x : L} (hx : x ∈ g.part 0) :
    dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 4) =
      -(1 / 240 : k) * g.supertrace (g.bracket x ^ 4) +
        (1 / 192 : k) * g.supertrace (g.bracket x ^ 2) ^ 2 := by
  rw [dufloSqrt_ι_pow_four hx, dufloLog_ι_pow hx, dufloLog_ι_pow hx, modifiedBernoulli_four,
    modifiedBernoulli_two]
  norm_num [Nat.factorial]
  ring

variable (g) in
/-- The Duflo–Kirillov map sends the unit to the unit. -/
theorem dufloKirillov_one : dufloKirillov g 1 = 1 := by
  rw [dufloKirillov, LinearMap.comp_apply, diffOp_one, dufloSqrt_one, one_smul,
    symmetrization_one]

/-- The Duflo–Kirillov map is the canonical map on `g`. -/
theorem dufloKirillov_ι (x : L) :
    dufloKirillov g (SuperSymmetricAlgebra.ι g x) = UniversalEnveloping.ι g x := by
  rw [dufloKirillov, LinearMap.comp_apply, diffOp_ι, dufloSqrt_one, dufloSqrt_ι, zero_smul,
    zero_add, one_smul, symmetrization_ι]

/-- The Duflo–Kirillov map on a product of two homogeneous elements of `g`: the symmetrized
product plus the constant `(1/48) str (ad x ad y + (-1)^(|x| |y|) ad y ad x)`. -/
theorem dufloKirillov_ι_mul_ι {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    dufloKirillov g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (2 : k)⁻¹ • (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y +
        (-1 : k) ^ (i.val * j.val) • (UniversalEnveloping.ι g y * UniversalEnveloping.ι g x)) +
      ((1 / 48 : k) * g.supertrace
        (g.bracket x * g.bracket y + (-1 : k) ^ (i.val * j.val) • (g.bracket y * g.bracket x))) •
          (1 : UniversalEnveloping g) := by
  rw [dufloKirillov, LinearMap.comp_apply, diffOp_ι_mul_ι _ hx hy, dufloSqrt_one, dufloSqrt_ι,
    dufloSqrt_ι, dufloSqrt_ι_mul_ι hx hy]
  simp only [zero_smul, smul_zero, add_zero, one_smul, map_add, map_smul,
    symmetrization_one, symmetrization_ι_mul_ι hx hy]
  rw [add_comm]

/-- The Duflo–Kirillov map on the fourth power of an even element `x`:
`x⁴ + 6 j₂ x² + j₄`, where `j₂` and `j₄` are the pairings of `j^(1/2)` with `x²` and `x⁴`. -/
theorem dufloKirillov_ι_pow_four {x : L} (hx : x ∈ g.part 0) :
    dufloKirillov g (SuperSymmetricAlgebra.ι g x ^ 4) =
      UniversalEnveloping.ι g x ^ 4 +
        (6 * dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 2)) • UniversalEnveloping.ι g x ^ 2 +
        dufloSqrt g (SuperSymmetricAlgebra.ι g x ^ 4) • (1 : UniversalEnveloping g) := by
  have e1 : dufloSqrt g (1 : SuperSymmetricAlgebra g) = 1 := dufloSqrt_one g
  have c0 : Nat.choose 4 0 = 1 := rfl
  have c2 : Nat.choose 4 2 = 6 := rfl
  have c4 : Nat.choose 4 4 = 1 := rfl
  rw [dufloKirillov, LinearMap.comp_apply, diffOp_ι_pow _ hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    map_add, map_nsmul, map_smul]
  rw [e1, dufloSqrt_ι, dufloSqrt_ι_pow_three hx]
  simp only [Nat.sub_zero, Nat.sub_self, pow_zero, zero_smul, smul_zero, add_zero, one_smul,
    symmetrization_ι_pow hx, symmetrization_one]
  rw [c0, c2, c4, one_smul, one_smul, ← Nat.cast_smul_eq_nsmul k 6, smul_smul]
  norm_num

end Sqrt

section ZeroBracket

/-- When the bracket of `g` is zero, the positive powers `x ↦ (ad x)ⁿ` vanish. -/
theorem adPow_succ_of_bracket_eq_zero (hg : g.bracket = 0) (n : ℕ) : adPow g (n + 1) = 0 := by
  rw [adPow, hg, LinearMap.zero_comp, convPow_zero_map_succ]

/-- When the bracket of `g` is zero, the logarithm of the square root of the Duflo function is
zero. -/
theorem dufloLog_of_bracket_eq_zero (hg : g.bracket = 0) : dufloLog g = 0 := by
  have h : (fun n : ℕ => (modifiedBernoulli n : k) • (g.supertrace ∘ₗ adPow g n)) =
      fun _ => (0 : SuperSymmetricAlgebra g →ₗ[k] k) := by
    funext n
    rcases n with _ | n
    · rw [modifiedBernoulli_zero, Rat.cast_zero, zero_smul]
    · rw [adPow_succ_of_bracket_eq_zero hg, LinearMap.comp_zero, smul_zero]
  rw [dufloLog, h]
  exact byDegree_const _ 0

variable [FiniteDimensional k L]

/-- When the logarithm of the square root of the Duflo function is zero, the square root is the
constant power series one: the counit of `S(g)`. -/
theorem dufloSqrt_of_dufloLog_eq_zero (h : dufloLog g = 0) :
    dufloSqrt g = (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap := by
  have e : (fun n : ℕ => ∑ m ∈ Finset.Iic n, (m.factorial : k)⁻¹ •
      convPow (LieSuperalgebraB.abelian g.part g.isCompl) (dufloLog g) m) =
      fun _ => (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap := by
    funext n
    rw [Finset.sum_eq_single 0]
    · rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
      ext u
      rw [convPow_zero_apply, AlgHom.toLinearMap_apply]
      rfl
    · intro m _ hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      rw [h, convPow_zero_map_succ, smul_zero]
    · intro h0
      exact absurd (Finset.mem_Iic.2 (Nat.zero_le n)) h0
  rw [dufloSqrt, e]
  exact byDegree_const _ _

/-- When the bracket of `g` is zero, the square root of the Duflo function is the constant power
series one: the counit of `S(g)`. -/
theorem dufloSqrt_of_bracket_eq_zero (hg : g.bracket = 0) :
    dufloSqrt g = (counit (LieSuperalgebraB.abelian g.part g.isCompl)).toLinearMap :=
  dufloSqrt_of_dufloLog_eq_zero (dufloLog_of_bracket_eq_zero hg)

/-- When the bracket of `g` is zero, the Duflo–Kirillov map is the symmetrization map. -/
theorem dufloKirillov_of_bracket_eq_zero (hg : g.bracket = 0) :
    dufloKirillov g = symmetrization g := by
  rw [dufloKirillov, dufloSqrt_of_bracket_eq_zero hg, diffOp_counit, LinearMap.comp_id]

end ZeroBracket

end LieSuper
