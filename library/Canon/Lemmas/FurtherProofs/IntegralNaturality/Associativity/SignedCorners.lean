/-
Signed associativity with cycles in two corners.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Corners

/-!
# Signed associativity with cycles in two corners

Coefficients of triangles that are associative up to signs and the coefficients `H` of rectangles
are evaluated on homogeneous cycles of two of the three pairs.  The product with a cycle from the
left is read with the sign of the degree of the cycle times that of the generator, so that it
commutes with the differentials.  Then the three equations are homotopies up to one sign each
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 8.16, with signs).

## Main definitions

* `FurtherProofs.IntegralNaturality.twisted`: coefficients with the sign of a degree.

## Main results

* `FurtherProofs.IntegralNaturality.convolve_corners_signed`,
  `FurtherProofs.IntegralNaturality.convolve_outer_corners_signed`,
  `FurtherProofs.IntegralNaturality.convolve_first_corners_signed`: the equations.
-/

open FloerAnalysis FloerTheory.TriangleEdges
open FloerAnalysis.FlavourLevels (convolve IsSummable)
open FurtherTheory.FloerNaturality.Associativity

noncomputable section

namespace FurtherProofs.IntegralNaturality

variable {R : Type*} [CommRing R] {A B C P Q V : Type*}

/-- Powers of minus one multiply with exponents modulo two. -/
theorem neg_one_pow_mul_pow (x y : ZMod 2) :
    (-1 : R) ^ x.val * (-1) ^ y.val = (-1) ^ (x + y).val := by
  rw [← pow_add, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two]

/-- Convolutions with a multiple on the left. -/
theorem convolve_const_mul_left [Finite P] (r : R) (f : A → P → ℤ → R) (g : P → V → ℤ → R) (x : A)
    (v : V) (n : ℤ) : convolve (fun x p n => r * f x p n) g x v n = r * convolve f g x v n := by
  have := Fintype.ofFinite P
  simp only [convolve, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_assoc]

/-- Convolutions with a multiple on the right. -/
theorem convolve_const_mul_right [Finite P] (r : R) (f : A → P → ℤ → R) (g : P → V → ℤ → R) (x : A)
    (v : V) (n : ℤ) : convolve f (fun p v n => r * g p v n) x v n = r * convolve f g x v n := by
  have := Fintype.ofFinite P
  simp only [convolve, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_left_comm]

/-- The coefficients `c` with the sign of the degree `p` times that of the source. -/
def twisted (p : ZMod 2) (deg : B → ZMod 2) (c : B → V → ℤ → R) (y : B) (v : V) (n : ℤ) : R :=
  (-1) ^ (p * deg y).val * c y v n

/-- A sign on the left of a convolution. -/
theorem convolve_twisted_left [Finite P] (p : ZMod 2) (deg : B → ZMod 2) (c : B → P → ℤ → R)
    (g : P → V → ℤ → R) : convolve (twisted p deg c) g = twisted p deg (convolve c g) :=
  funext₃ fun y v n => by
    have := Fintype.ofFinite P
    simp only [convolve, twisted, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_assoc]

/-- A sign on the right of a convolution with coefficients that change the degree by `q`. -/
theorem convolve_twisted_right [Finite P] (p q : ZMod 2) {deg : B → ZMod 2} {deg' : P → ZMod 2}
    {b : B → P → ℤ → R} (hb : ∀ y y' n, b y y' n ≠ 0 → deg' y' = deg y + q) (c : P → V → ℤ → R)
    (y : B) (v : V) (n : ℤ) : convolve b (twisted p deg' c) y v n =
      (-1) ^ (p * q).val * twisted p deg (convolve b c) y v n := by
  have := Fintype.ofFinite P
  simp only [convolve, twisted, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : b y y' k = 0
  · simp [h]
  · rw [hb y y' k h, mul_add, add_comm, ← neg_one_pow_mul_pow]
    ring

variable {c₁ : A → B → P → ℤ → R} {c₂ : P → C → V → ℤ → R} {c₃ : B → C → Q → ℤ → R}
  {c₄ : A → Q → V → ℤ → R} {H : A → B → C → V → ℤ → R} {dA : A → A → ℤ → R} {dB : B → B → ℤ → R}
  {dC : C → C → ℤ → R} {dV : V → V → ℤ → R} {κ κ' μ : R}
  [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q] [Finite V]
  (h₁ : ∀ x y p n, n < 0 → c₁ x y p n = 0) (h₂ : ∀ p z v n, n < 0 → c₂ p z v n = 0)
  (h₃ : ∀ y z q n, n < 0 → c₃ y z q n = 0) (h₄ : ∀ x q v n, n < 0 → c₄ x q v n = 0)
  (hH : ∀ x y z v n, n < 0 → H x y z v n = 0) (hA : ∀ x x' n, n < 0 → dA x x' n = 0)
  (hB : ∀ y y' n, n < 0 → dB y y' n = 0) (hC : ∀ z z' n, n < 0 → dC z z' n = 0)
  (hV : ∀ v v' n, n < 0 → dV v v' n = 0)
include h₁ h₂ h₃ h₄ hH hA hB hC hV

/-- **Signed associativity with cycles in the last two corners.** -/
theorem convolve_corners_signed (θ₁ : B × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (θ₂ : C × ↥(Set.Iic (0 : ℤ)) →₀ R) (hs : IsSummable (cornerSum c₃ θ₂) (Set.Iic 0))
    (hθ₁ : ∀ y' (l : ℤ), l ≤ 0 → θ₁.sum (fun y r => r * dB y.1 y' ((y.2 : ℤ) - l)) = 0)
    (hθ₂ : ∀ z' (l : ℤ), l ≤ 0 → θ₂.sum (fun z r => r * dC z.1 z' ((z.2 : ℤ) - l)) = 0)
    {x : A} {v : V} (hassoc : ∀ y ∈ θ₁.support, ∀ z ∈ θ₂.support, ∀ n,
      convolve (fun x p => c₁ x y.1 p) (fun p v => c₂ p z.1 v) x v n +
        μ * convolve (fun y q => c₃ y z.1 q) (fun q v => c₄ x q v) y.1 v n +
        convolve dA (fun x' v => H x' y.1 z.1 v) x v n +
        κ * convolve dB (fun y' v => H x y' z.1 v) y.1 v n +
        κ' * convolve dC (fun z' v => H x y.1 z' v) z.1 v n +
        convolve (fun x v' => H x y.1 z.1 v') dV x v n = 0) (n : ℤ) :
    convolve (cornerSum c₁ θ₁) (cornerSum c₂ θ₂) x v n +
      μ * cornerSum c₄ (levelMap (cornerSum c₃ θ₂) (Set.Iic 0) θ₁) x v n +
      convolve dA (cornersSum θ₁ θ₂ H) x v n + convolve (cornersSum θ₁ θ₂ H) dV x v n = 0 := by
  have key := convolve_corners_assoc (c₄ := fun x q v n => μ * c₄ x q v n)
    (dB := fun y y' n => κ * dB y y' n) (dC := fun z z' n => κ' * dC z z' n) θ₁ θ₂ h₁ h₂ h₃
    (fun x q v n hn => by rw [h₄ x q v n hn, mul_zero]) hH hA
    (fun y y' n hn => by rw [hB y y' n hn, mul_zero])
    (fun z z' n hn => by rw [hC z z' n hn, mul_zero]) hV hs
    (fun y' l hl => by
      simp only [mul_left_comm _ κ]
      rw [← Finsupp.mul_sum, hθ₁ y' l hl, mul_zero])
    (fun z' l hl => by
      simp only [mul_left_comm _ κ']
      rw [← Finsupp.mul_sum, hθ₂ z' l hl, mul_zero])
    (x := x) (v := v) (fun y hy z hz n => by
      rw [convolve_const_mul_right, convolve_const_mul_left, convolve_const_mul_left]
      exact hassoc y hy z hz n) n
  rw [← key]
  congr 3
  simp only [cornerSum, Finsupp.sum, Finset.mul_sum, mul_left_comm _ μ]

/-- **Signed associativity with cycles in the first and in the last corner.** -/
theorem convolve_outer_corners_signed (θ : A × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (θ₂ : C × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (hθ : ∀ x' (l : ℤ), l ≤ 0 → θ.sum (fun x r => r * dA x.1 x' ((x.2 : ℤ) - l)) = 0)
    (hθ₂ : ∀ z' (l : ℤ), l ≤ 0 → θ₂.sum (fun z r => r * dC z.1 z' ((z.2 : ℤ) - l)) = 0)
    {y : B} {v : V} (hassoc : ∀ x ∈ θ.support, ∀ z ∈ θ₂.support, ∀ n,
      convolve (fun x p => c₁ x y p) (fun p v => c₂ p z.1 v) x.1 v n +
        μ * convolve (fun y q => c₃ y z.1 q) (fun q v => c₄ x.1 q v) y v n +
        convolve dA (fun x' v => H x' y z.1 v) x.1 v n +
        κ * convolve dB (fun y' v => H x.1 y' z.1 v) y v n +
        κ' * convolve dC (fun z' v => H x.1 y z' v) z.1 v n +
        convolve (fun x v' => H x y z.1 v') dV x.1 v n = 0) (n : ℤ) :
    convolve (cornerSum (fun y x p => c₁ x y p) θ) (cornerSum c₂ θ₂) y v n +
      μ * convolve (cornerSum c₃ θ₂) (cornerSum (fun q x v => c₄ x q v) θ) y v n +
      κ * convolve dB (cornersSum θ θ₂ fun y x z v => H x y z v) y v n +
      convolve (cornersSum θ θ₂ fun y x z v => H x y z v) dV y v n = 0 := by
  have key := convolve_outer_corners_assoc (c₃ := fun y z q n => μ * c₃ y z q n)
    (dB := fun y y' n => κ * dB y y' n) (dC := fun z z' n => κ' * dC z z' n) θ₂ θ h₁ h₂
    (fun y z q n hn => by rw [h₃ y z q n hn, mul_zero]) h₄ hH hA
    (fun y y' n hn => by rw [hB y y' n hn, mul_zero])
    (fun z z' n hn => by rw [hC z z' n hn, mul_zero]) hV hθ
    (fun z' l hl => by
      simp only [mul_left_comm _ κ']
      rw [← Finsupp.mul_sum, hθ₂ z' l hl, mul_zero])
    (y := y) (v := v) (fun x hx z hz n => by
      rw [convolve_const_mul_left, convolve_const_mul_left, convolve_const_mul_left]
      exact hassoc x hx z hz n) n
  rw [convolve_const_mul_left] at key
  rw [← key, ← convolve_const_mul_left]
  congr 4
  funext y q n
  simp only [cornerSum, Finsupp.sum, Finset.mul_sum, mul_left_comm _ μ]

/-- **Signed associativity with cycles in the first two corners.** -/
theorem convolve_first_corners_signed (θ : A × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (θ₁ : B × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (hs : IsSummable (cornerSum (fun y x p => c₁ x y p) θ) (Set.Iic 0))
    (hθ : ∀ x' (l : ℤ), l ≤ 0 → θ.sum (fun x r => r * dA x.1 x' ((x.2 : ℤ) - l)) = 0)
    (hθ₁ : ∀ y' (l : ℤ), l ≤ 0 → θ₁.sum (fun y r => r * dB y.1 y' ((y.2 : ℤ) - l)) = 0)
    {z : C} {v : V} (hassoc : ∀ x ∈ θ.support, ∀ y ∈ θ₁.support, ∀ n,
      convolve (fun x p => c₁ x y.1 p) (fun p v => c₂ p z v) x.1 v n +
        μ * convolve (fun y q => c₃ y z q) (fun q v => c₄ x.1 q v) y.1 v n +
        convolve dA (fun x' v => H x' y.1 z v) x.1 v n +
        κ * convolve dB (fun y' v => H x.1 y' z v) y.1 v n +
        κ' * convolve dC (fun z' v => H x.1 y.1 z' v) z v n +
        convolve (fun x v' => H x y.1 z v') dV x.1 v n = 0) (n : ℤ) :
    μ * convolve (cornerSum (fun z y q => c₃ y z q) θ₁) (cornerSum (fun q x v => c₄ x q v) θ) z v
        n + cornerSum (fun z p v => c₂ p z v)
        (levelMap (cornerSum (fun y x p => c₁ x y p) θ) (Set.Iic 0) θ₁) z v n +
      κ' * convolve dC (cornersSum θ₁ θ fun z y x v => H x y z v) z v n +
      convolve (cornersSum θ₁ θ fun z y x v => H x y z v) dV z v n = 0 := by
  have key := convolve_first_corners_assoc (c₃ := fun y z q n => μ * c₃ y z q n)
    (dB := fun y y' n => κ * dB y y' n) (dC := fun z z' n => κ' * dC z z' n) θ₁ θ h₁ h₂
    (fun y z q n hn => by rw [h₃ y z q n hn, mul_zero]) h₄ hH hA
    (fun y y' n hn => by rw [hB y y' n hn, mul_zero])
    (fun z z' n hn => by rw [hC z z' n hn, mul_zero]) hV hs hθ
    (fun y' l hl => by
      simp only [mul_left_comm _ κ]
      rw [← Finsupp.mul_sum, hθ₁ y' l hl, mul_zero])
    (z := z) (v := v) (fun x hx y hy n => by
      rw [convolve_const_mul_left, convolve_const_mul_left, convolve_const_mul_left]
      exact hassoc x hx y hy n) n
  rw [convolve_const_mul_left] at key
  rw [← key, ← convolve_const_mul_left]
  congr 4
  funext y q n
  simp only [cornerSum, Finsupp.sum, Finset.mul_sum, mul_left_comm _ μ]

/-- **A cycle of degree `p` in the first corner and one in the last**: the products commute up to a
sign. -/
theorem convolve_outer_twisted {p q : ZMod 2} {degB : B → ZMod 2} {degQ : Q → ZMod 2}
    (θ : A × ↥(Set.Iic (0 : ℤ)) →₀ R) (θ₂ : C × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (hθ : ∀ x' (l : ℤ), l ≤ 0 → θ.sum (fun x r => r * dA x.1 x' ((x.2 : ℤ) - l)) = 0)
    (hθ₂ : ∀ z' (l : ℤ), l ≤ 0 → θ₂.sum (fun z r => r * dC z.1 z' ((z.2 : ℤ) - l)) = 0)
    (hdB : ∀ y y' n, dB y y' n ≠ 0 → degB y' = degB y + 1)
    (hdeg : ∀ y, ∀ z ∈ θ₂.support, ∀ w n, c₃ y z.1 w n ≠ 0 → degQ w = degB y + q)
    {y : B} {v : V} (hassoc : ∀ x ∈ θ.support, ∀ z ∈ θ₂.support, ∀ n,
      convolve (fun x p => c₁ x y p) (fun p v => c₂ p z.1 v) x.1 v n +
        μ * convolve (fun y q => c₃ y z.1 q) (fun q v => c₄ x.1 q v) y v n +
        convolve dA (fun x' v => H x' y z.1 v) x.1 v n +
        (-1) ^ p.val * convolve dB (fun y' v => H x.1 y' z.1 v) y v n +
        κ' * convolve dC (fun z' v => H x.1 y z' v) z.1 v n +
        convolve (fun x v' => H x y z.1 v') dV x.1 v n = 0) (n : ℤ) :
    convolve (twisted p degB (cornerSum (fun y x p => c₁ x y p) θ)) (cornerSum c₂ θ₂) y v n +
      (-1) ^ (p * q).val * μ * convolve (cornerSum c₃ θ₂)
        (twisted p degQ (cornerSum (fun q x v => c₄ x q v) θ)) y v n +
      convolve dB (twisted p degB (cornersSum θ θ₂ fun y x z v => H x y z v)) y v n +
      convolve (twisted p degB (cornersSum θ θ₂ fun y x z v => H x y z v)) dV y v n = 0 := by
  have key := convolve_outer_corners_signed h₁ h₂ h₃ h₄ hH hA hB hC hV θ θ₂ hθ hθ₂ hassoc n
  have hdeg' : ∀ y w n, cornerSum c₃ θ₂ y w n ≠ 0 → degQ w = degB y + q := fun y w n hn => by
    obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact hdeg y z hz w _ (right_ne_zero_of_mul hne)
  rw [convolve_twisted_left, convolve_twisted_left, convolve_twisted_right p q hdeg',
    convolve_twisted_right p 1 hdB, mul_one]
  simp only [twisted]
  have e : (-1 : R) ^ (p * q).val * (-1) ^ (p * q).val = 1 := by
    rw [neg_one_pow_mul_pow, CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero]
  linear_combination (-1 : R) ^ (p * degB y).val * key + (-1) ^ (p * degB y).val * μ *
    convolve (cornerSum c₃ θ₂) (cornerSum (fun q x v => c₄ x q v) θ) y v n * e

/-- **Cycles of degrees `p` and `q` in the first two corners**: two products from the left are the
product with the product of the cycles, up to a sign. -/
theorem convolve_first_twisted {p q e : ZMod 2} {degC : C → ZMod 2} {degQ : Q → ZMod 2}
    (θ : A × ↥(Set.Iic (0 : ℤ)) →₀ R) (θ₁ : B × ↥(Set.Iic (0 : ℤ)) →₀ R)
    (hs : IsSummable (cornerSum (fun y x p => c₁ x y p) θ) (Set.Iic 0))
    (hθ : ∀ x' (l : ℤ), l ≤ 0 → θ.sum (fun x r => r * dA x.1 x' ((x.2 : ℤ) - l)) = 0)
    (hθ₁ : ∀ y' (l : ℤ), l ≤ 0 → θ₁.sum (fun y r => r * dB y.1 y' ((y.2 : ℤ) - l)) = 0)
    (hdC : ∀ z z' n, dC z z' n ≠ 0 → degC z' = degC z + 1)
    (hdeg : ∀ y ∈ θ₁.support, ∀ z w n, c₃ y.1 z w n ≠ 0 → degQ w = degC z + (q + e))
    {z : C} {v : V} (hassoc : ∀ x ∈ θ.support, ∀ y ∈ θ₁.support, ∀ n,
      convolve (fun x p => c₁ x y.1 p) (fun p v => c₂ p z v) x.1 v n +
        (-1) ^ (e * degC z).val * μ *
          convolve (fun y q => c₃ y z q) (fun q v => c₄ x.1 q v) y.1 v n +
        convolve dA (fun x' v => H x' y.1 z v) x.1 v n +
        κ * convolve dB (fun y' v => H x.1 y' z v) y.1 v n +
        (-1) ^ (p + q + e).val * convolve dC (fun z' v => H x.1 y.1 z' v) z v n +
        convolve (fun x v' => H x y.1 z v') dV x.1 v n = 0) (n : ℤ) :
    (-1) ^ (p * (q + e)).val * μ * convolve
        (twisted q degC (cornerSum (fun z y q => c₃ y z q) θ₁))
        (twisted p degQ (cornerSum (fun q x v => c₄ x q v) θ)) z v n +
      twisted (p + q + e) degC (cornerSum (fun z p v => c₂ p z v)
        (levelMap (cornerSum (fun y x p => c₁ x y p) θ) (Set.Iic 0) θ₁)) z v n +
      convolve dC (twisted (p + q + e) degC (cornersSum θ₁ θ fun z y x v => H x y z v)) z v n +
      convolve (twisted (p + q + e) degC (cornersSum θ₁ θ fun z y x v => H x y z v)) dV z v n =
      0 := by
  have key := convolve_first_corners_signed h₁ h₂ h₃ h₄ hH hA hB hC hV θ θ₁ hs hθ hθ₁ hassoc n
  have hdeg' : ∀ z w n, cornerSum (fun z y q => c₃ y z q) θ₁ z w n ≠ 0 →
      degQ w = degC z + (q + e) := fun z w n hn => by
    obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact hdeg y hy z w _ (right_ne_zero_of_mul hne)
  rw [convolve_twisted_left, convolve_twisted_left, convolve_twisted_right (p + q + e) 1 hdC,
    mul_one]
  simp only [twisted]
  rw [convolve_twisted_right p (q + e) hdeg']
  simp only [twisted]
  have e₁ : (-1 : R) ^ (p * (q + e)).val * (-1) ^ (p * (q + e)).val = 1 := by
    rw [neg_one_pow_mul_pow, CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero]
  have e₂ : (-1 : R) ^ (q * degC z).val * (-1) ^ (p * degC z).val =
      (-1) ^ ((p + q + e) * degC z).val * (-1) ^ (e * degC z).val := by
    rw [neg_one_pow_mul_pow, neg_one_pow_mul_pow]
    congr 2
    linear_combination -(e * degC z) * CharTwo.two_eq_zero (R := ZMod 2)
  set X := convolve (cornerSum (fun z y q => c₃ y z q) θ₁) (cornerSum (fun q x v => c₄ x q v) θ) z v
    n
  linear_combination (-1 : R) ^ ((p + q + e) * degC z).val * key + μ * X * e₂ +
    μ * X * (-1) ^ (q * degC z).val * (-1) ^ (p * degC z).val * e₁

end FurtherProofs.IntegralNaturality
