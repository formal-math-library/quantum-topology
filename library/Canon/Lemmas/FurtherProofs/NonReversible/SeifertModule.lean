/-
A Seifert matrix whose module is not isomorphic to its conjugate.
-/
import Canon.RingTheory.ModuleOrder
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# A module that is not isomorphic to its conjugate

Let `V` be the matrix with rows `5, 2` and `1, 9`, and let the module `M` over `ℤ[T;T⁻¹]` be
presented by `T V - Vᵀ`.  Then `M` has no additive automorphism that turns the action of `T` into
that of `T⁻¹`.  In terms of the generators `u`, `v` of `M`, which are independent over the
integers, `43 ^ k • m` is an integer combination of `u` and `v` for every `m` in `M` and some `k`.
So such an automorphism, multiplied by a power of `43`, is an integer matrix, whose determinant
is, up to sign, a power of `43`.  The relations of `M` make it a value of the quadratic form
`7x² - 5xy + 7y²`.  This form does not represent a power of `43`: its class in the class group of
the discriminant `-171`, which is cyclic of order four, is not the principal one.

## Main results

* `FurtherProofs.NonReversible.ne_pow_fortyThree`: the form takes no value `43 ^ m`.
* `FurtherProofs.NonReversible.false_of_semilinear`: the module has no such automorphism.
-/

open LaurentPolynomial

namespace FurtherProofs.NonReversible

/-- The quadratic form `7x² - 5xy + 7y²` does not take the value `43 ^ m` at integers. -/
theorem ne_pow_fortyThree (m : ℕ) : ∀ x y : ℤ, 7 * x ^ 2 - 5 * x * y + 7 * y ^ 2 ≠ 43 ^ m := by
  induction m with
  | zero =>
    intro x y h
    rw [pow_zero] at h
    have h1 : (14 * x - 5 * y) ^ 2 + 171 * y ^ 2 = 28 := by linear_combination 28 * h
    rcases eq_or_ne y 0 with rfl | hy
    · have h2 : (7 : ℤ) ∣ 1 := ⟨x ^ 2, by linear_combination -h⟩
      omega
    · have h2 : 0 < y ^ 2 := by positivity
      nlinarith [sq_nonneg (14 * x - 5 * y)]
  | succ m ih =>
    intro x y h
    rw [pow_succ] at h
    -- modulo `43` the form is a multiple of the product of two linear forms
    rcases (Int.prime_iff_natAbs_prime.2 (by norm_num) : Prime (43 : ℤ)).dvd_or_dvd
      (⟨7 * 43 ^ m - y ^ 2, by linear_combination 7 * h⟩ :
        (43 : ℤ) ∣ (7 * x - 3 * y) * (7 * x - 2 * y)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨l, hl⟩ : (43 : ℤ) ∣ -2 * x + 7 * y := by omega
      refine ih l (-k) (mul_left_cancel₀ (by norm_num : (43 : ℤ) ^ 2 ≠ 0) ?_)
      linear_combination 43 * h - (7 * (43 * l + (-2 * x + 7 * y)) + 5 * 43 * k) * hl +
        (5 * (2 * x - 7 * y) + 7 * (-43 * k - (7 * x - 3 * y))) * hk
    · obtain ⟨l, hl⟩ : (43 : ℤ) ∣ 3 * x - 7 * y := by omega
      refine ih l k (mul_left_cancel₀ (by norm_num : (43 : ℤ) ^ 2 ≠ 0) ?_)
      linear_combination 43 * h - (7 * (43 * l + (3 * x - 7 * y)) - 5 * 43 * k) * hl +
        (5 * (3 * x - 7 * y) - 7 * (43 * k + (7 * x - 2 * y))) * hk

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] {u v : M}

/-- The action of `T⁻¹` on the multiples of the generators by `43`. -/
theorem T_neg_one_smul (hu : (1 - T 1 : ℤ[T;T⁻¹]) • ((2 : ℤ) • u + (9 : ℤ) • v) = u)
    (hv : (1 - T 1 : ℤ[T;T⁻¹]) • ((-5 : ℤ) • u - v) = v) :
    (T (-1) : ℤ[T;T⁻¹]) • (43 : ℤ) • u = (41 : ℤ) • u - (9 : ℤ) • v ∧
      (T (-1) : ℤ[T;T⁻¹]) • (43 : ℤ) • v = (5 : ℤ) • u + (44 : ℤ) • v := by
  have hT (x y : M) (h : (T 1 : ℤ[T;T⁻¹]) • x = y) : (T (-1) : ℤ[T;T⁻¹]) • y = x := by
    rw [← h, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
  exact ⟨hT _ _ (by linear_combination (norm := module) (2 : ℤ) • hu + (9 : ℤ) • hv),
    hT _ _ (by linear_combination (norm := module) (-5 : ℤ) • hu - hv)⟩

/-- Every element of the module, multiplied by a power of `43`, is an integer combination of the
generators. -/
theorem exists_pow_smul_eq (hspan : Submodule.span ℤ[T;T⁻¹] {u, v} = ⊤)
    (hu : (1 - T 1 : ℤ[T;T⁻¹]) • ((2 : ℤ) • u + (9 : ℤ) • v) = u)
    (hv : (1 - T 1 : ℤ[T;T⁻¹]) • ((-5 : ℤ) • u - v) = v) (m : M) :
    ∃ (k : ℕ) (a b : ℤ), (43 ^ k : ℤ) • m = a • u + b • v := by
  have hTu : (T 1 : ℤ[T;T⁻¹]) • (43 : ℤ) • u = (44 : ℤ) • u + (9 : ℤ) • v := by
    linear_combination (norm := module) hu + (9 : ℤ) • hv
  have hTv : (T 1 : ℤ[T;T⁻¹]) • (43 : ℤ) • v = (-5 : ℤ) • u + (41 : ℤ) • v := by
    linear_combination (norm := module) (-5 : ℤ) • hu - (2 : ℤ) • hv
  obtain ⟨hTu', hTv'⟩ := T_neg_one_smul hu hv
  let P (m : M) : Prop := ∃ (k : ℕ) (a b : ℤ), (43 ^ k : ℤ) • m = a • u + b • v
  have hadd {x y : M} (hx : P x) (hy : P y) : P (x + y) := by
    obtain ⟨k, a, b, h⟩ := hx
    obtain ⟨l, c, d, h'⟩ := hy
    refine ⟨k + l, 43 ^ l * a + 43 ^ k * c, 43 ^ l * b + 43 ^ k * d, ?_⟩
    rw [pow_add]
    linear_combination (norm := module) (43 ^ l : ℤ) • h + (43 ^ k : ℤ) • h'
  have hT {x : M} (hx : P x) : P ((T 1 : ℤ[T;T⁻¹]) • x) := by
    obtain ⟨k, a, b, h⟩ := hx
    refine ⟨k + 1, 44 * a - 5 * b, 9 * a + 41 * b, ?_⟩
    rw [pow_succ]
    linear_combination (norm := module) (T 1 * 43 : ℤ[T;T⁻¹]) • h + a • hTu + b • hTv
  have hT' {x : M} (hx : P x) : P ((T (-1) : ℤ[T;T⁻¹]) • x) := by
    obtain ⟨k, a, b, h⟩ := hx
    refine ⟨k + 1, 41 * a + 5 * b, -9 * a + 44 * b, ?_⟩
    rw [pow_succ]
    linear_combination (norm := module) (T (-1) * 43 : ℤ[T;T⁻¹]) • h + a • hTu' + b • hTv'
  have hTn (n : ℤ) {x : M} (hx : P x) : P ((T n : ℤ[T;T⁻¹]) • x) := by
    induction n using Int.induction_on with
    | zero => rwa [T_zero, one_smul]
    | succ n ih => simpa only [smul_smul, ← T_add, add_comm] using hT ih
    | pred n ih => simpa only [smul_smul, ← T_add, add_comm, ← sub_eq_add_neg] using hT' ih
  have hsmul (f : ℤ[T;T⁻¹]) {x : M} (hx : P x) : P (f • x) := by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg =>
      rw [add_smul]
      exact hadd hf hg
    | C_mul_T n a =>
      obtain ⟨k, b, c, h⟩ := hTn n hx
      refine ⟨k, a * b, a * c, ?_⟩
      rw [mul_smul, eq_intCast (C : ℤ →+* ℤ[T;T⁻¹]), Int.cast_smul_eq_zsmul]
      linear_combination (norm := module) a • h
  obtain ⟨f, g, rfl⟩ := Submodule.mem_span_pair.1
    (hspan ▸ Submodule.mem_top : m ∈ Submodule.span ℤ[T;T⁻¹] {u, v})
  exact hadd (hsmul f ⟨0, 1, 0, by simp⟩) (hsmul g ⟨0, 0, 1, by simp⟩)

/-- A module with two generators, independent over the integers, and the relations of the matrix
with rows `5, 2` and `1, 9` has no additive automorphism that turns the action of `T` into that of
`T⁻¹`. -/
theorem false_of_semilinear_of_generators (hspan : Submodule.span ℤ[T;T⁻¹] {u, v} = ⊤)
    (hu : (1 - T 1 : ℤ[T;T⁻¹]) • ((2 : ℤ) • u + (9 : ℤ) • v) = u)
    (hv : (1 - T 1 : ℤ[T;T⁻¹]) • ((-5 : ℤ) • u - v) = v)
    (hind : ∀ a b : ℤ, a • u + b • v = 0 → a = 0 ∧ b = 0)
    (g : M ≃+ M) (hg : ∀ m, g ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • g m) : False := by
  have hco {a b c d : ℤ} (h : a • u + b • v = c • u + d • v) : a = c ∧ b = d := by
    have := hind (a - c) (b - d) (by linear_combination (norm := module) h)
    omega
  -- the matrix of `43 ^ k g`
  obtain ⟨k, p, r, q, s, hgu, hgv⟩ : ∃ (k : ℕ) (p r q s : ℤ),
      (43 ^ k : ℤ) • g u = p • u + r • v ∧ (43 ^ k : ℤ) • g v = q • u + s • v := by
    obtain ⟨k, a, b, h⟩ := exists_pow_smul_eq hspan hu hv (g u)
    obtain ⟨l, c, d, h'⟩ := exists_pow_smul_eq hspan hu hv (g v)
    refine ⟨k + l, 43 ^ l * a, 43 ^ l * b, 43 ^ k * c, 43 ^ k * d, ?_, ?_⟩ <;> rw [pow_add]
    · linear_combination (norm := module) (43 ^ l : ℤ) • h
    · linear_combination (norm := module) (43 ^ k : ℤ) • h'
  -- the matrix of the inverse of `g`, multiplied by `43 ^ l`
  obtain ⟨l, a, c, b, d, hgu', hgv'⟩ : ∃ (l : ℕ) (a c b d : ℤ),
      (43 ^ l : ℤ) • u = a • g u + c • g v ∧ (43 ^ l : ℤ) • v = b • g u + d • g v := by
    obtain ⟨k, a, b, h⟩ := exists_pow_smul_eq hspan hu hv (g.symm u)
    obtain ⟨l, c, d, h'⟩ := exists_pow_smul_eq hspan hu hv (g.symm v)
    have h := congrArg g h
    have h' := congrArg g h'
    simp only [map_add, map_zsmul, AddEquiv.apply_symm_apply] at h h'
    refine ⟨k + l, 43 ^ l * a, 43 ^ l * b, 43 ^ k * c, 43 ^ k * d, ?_, ?_⟩ <;> rw [pow_add]
    · linear_combination (norm := module) (43 ^ l : ℤ) • h
    · linear_combination (norm := module) (43 ^ k : ℤ) • h'
  -- the relations of `g u` and `g v`
  obtain ⟨hTu, hTv⟩ := T_neg_one_smul hu hv
  have e1 := congrArg g hu
  have e2 := congrArg g hv
  simp only [sub_smul, one_smul, map_sub, hg, map_add, map_zsmul] at e1 e2
  have f1 := hco (a := 43 * p) (b := 43 * r) (c := 2 * (2 * p + 9 * q) - 5 * (2 * r + 9 * s))
    (d := 9 * (2 * p + 9 * q) - (2 * r + 9 * s)) (by
      linear_combination (norm := module) (-43 * 43 ^ k : ℤ) • e1 +
        (43 * (1 - T (-1)) * 2 - 43 : ℤ[T;T⁻¹]) • hgu + (43 * (1 - T (-1)) * 9 : ℤ[T;T⁻¹]) • hgv -
        (2 * p + 9 * q) • hTu - (2 * r + 9 * s) • hTv)
  have f2 := hco (a := 43 * q) (b := 43 * s) (c := 2 * (-5 * p - q) - 5 * (-5 * r - s))
    (d := 9 * (-5 * p - q) - (-5 * r - s)) (by
      linear_combination (norm := module) (-43 * 43 ^ k : ℤ) • e2 -
        (43 * (1 - T (-1)) * 5 : ℤ[T;T⁻¹]) • hgu - (43 * (1 - T (-1)) + 43 : ℤ[T;T⁻¹]) • hgv -
        (-5 * p - q) • hTu - (-5 * r - s) • hTv)
  obtain rfl : s = -p := by omega
  obtain ⟨t, ht⟩ : (5 : ℤ) ∣ p - 2 * q := by omega
  obtain rfl : p = 2 * q + 5 * t := by omega
  obtain rfl : r = 3 * (q + t) := by omega
  -- the determinant
  have f3 := hco (a := 43 ^ (k + l)) (b := 0) (c := a * (2 * q + 5 * t) + c * q)
    (d := a * (3 * (q + t)) - c * (2 * q + 5 * t)) (by
      rw [pow_add]
      linear_combination (norm := module) (43 ^ k : ℤ) • hgu' + a • hgu + c • hgv)
  have f4 := hco (a := 0) (b := 43 ^ (k + l)) (c := b * (2 * q + 5 * t) + d * q)
    (d := b * (3 * (q + t)) - d * (2 * q + 5 * t)) (by
      rw [pow_add]
      linear_combination (norm := module) (43 ^ k : ℤ) • hgv' + b • hgu + d • hgv)
  have hN : 0 ≤ 7 * (q + 2 * t) ^ 2 - 5 * (q + 2 * t) * t + 7 * t ^ 2 := by
    nlinarith [sq_nonneg (q + 2 * t - t), sq_nonneg (q + 2 * t), sq_nonneg t]
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow
    (Int.prime_iff_natAbs_prime.2 (by norm_num) : Prime (43 : ℤ)) (2 * (k + l))).1
    (⟨b * c - a * d, by
      rw [mul_comm 2, pow_mul]
      linear_combination (43 ^ (k + l) : ℤ) * f4.2 +
        (b * (3 * (q + t)) - d * (2 * q + 5 * t)) * f3.1 -
        (b * (2 * q + 5 * t) + d * q) * f3.2⟩ :
      7 * (q + 2 * t) ^ 2 - 5 * (q + 2 * t) * t + 7 * t ^ 2 ∣ (43 : ℤ) ^ (2 * (k + l)))
  rcases Int.associated_iff.1 hi with h | h
  · exact ne_pow_fortyThree i _ _ h
  · have : (0 : ℤ) < 43 ^ i := by positivity
    omega

/-- **A Seifert matrix whose module is not isomorphic to its conjugate.**  A module presented by
`T V - Vᵀ`, where `V` is the matrix with rows `5, 2` and `1, 9`, has no additive automorphism that
turns the action of `T` into that of `T⁻¹`. -/
theorem false_of_semilinear
    (h : Module.IsPresentationMatrix ℤ[T;T⁻¹] M ((T 1 : ℤ[T;T⁻¹]) •
      (!![5, 2; 1, 9] : Matrix (Fin 2) (Fin 2) ℤ).map C -
        (!![5, 2; 1, 9] : Matrix (Fin 2) (Fin 2) ℤ).transpose.map C))
    (g : M ≃+ M) (hg : ∀ m, g ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • g m) : False := by
  obtain ⟨p, hp, hker⟩ := h
  have hmat (w : Fin 2 → ℤ[T;T⁻¹]) : ((T 1 : ℤ[T;T⁻¹]) •
      (!![5, 2; 1, 9] : Matrix (Fin 2) (Fin 2) ℤ).map C -
        (!![5, 2; 1, 9] : Matrix (Fin 2) (Fin 2) ℤ).transpose.map C).mulVecLin w =
      ![5 * (T 1 - 1) * w 0 + (2 * T 1 - 1) * w 1, (T 1 - 2) * w 0 + 9 * (T 1 - 1) * w 1] := by
    ext1 i
    fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hpw (a b : ℤ[T;T⁻¹]) : p ![a, b] = a • p ![1, 0] + b • p ![0, 1] := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext1 i
    fin_cases i <;> simp
  have hrel (w : Fin 2 → ℤ[T;T⁻¹]) : p ![5 * (T 1 - 1) * w 0 + (2 * T 1 - 1) * w 1,
      (T 1 - 2) * w 0 + 9 * (T 1 - 1) * w 1] = 0 := by
    rw [← hmat, ← LinearMap.mem_ker, hker]
    exact ⟨w, rfl⟩
  refine false_of_semilinear_of_generators (u := p ![1, 0]) (v := p ![0, 1]) ?_ ?_ ?_ ?_ g hg
  · refine Submodule.eq_top_iff'.2 fun m => ?_
    obtain ⟨w, rfl⟩ := hp m
    refine Submodule.mem_span_pair.2 ⟨w 0, w 1, (hpw _ _).symm.trans (congrArg p ?_)⟩
    ext1 i
    fin_cases i <;> rfl
  · have h := hrel ![0, 1]
    rw [hpw] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linear_combination (norm := module) -h
  · have h := hrel ![1, 0]
    rw [hpw] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    linear_combination (norm := module) h
  · -- evaluation at a root of the determinant, which is not real
    intro a b hab
    obtain ⟨w, hw⟩ : ![(a : ℤ[T;T⁻¹]), (b : ℤ[T;T⁻¹])] ∈ LinearMap.range _ := by
      rw [← hker, LinearMap.mem_ker, hpw, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hab]
    rw [hmat] at hw
    let z : ℂ := (1 + Real.sqrt 171 * Complex.I) / 2
    have hz : z ^ 2 = z - 43 := by
      have h1 : ((Real.sqrt 171 : ℝ) : ℂ) ^ 2 = 171 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linear_combination (Complex.I ^ 2 / 4) * h1 + (171 / 4) * Complex.I_sq
    obtain ⟨e, he⟩ : ∃ e : ℤ[T;T⁻¹] →+* ℂ, e (T 1) = (42 + z) / 43 :=
      ⟨eval₂ (Int.castRingHom ℂ) ⟨(42 + z) / 43, (43 - z) / 43,
        by linear_combination (-1 / 43 ^ 2) * hz, by linear_combination (-1 / 43 ^ 2) * hz⟩,
        by rw [eval₂_T, zpow_one]⟩
    have hw0 := congrArg e (congrFun hw 0)
    have hw1 := congrArg e (congrFun hw 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul, map_one,
      map_ofNat, map_intCast, he] at hw0 hw1
    have h0 : 9 * (a : ℂ) + (z - 2) * b = 0 := by
      linear_combination -9 * hw0 - (z - 2) * hw1 + (e (w 0) + 9 * e (w 1)) / 43 * hz
    have him : (b : ℝ) * (Real.sqrt 171 / 2) = 0 := by
      have := congrArg Complex.im h0
      simpa [z] using this
    obtain rfl : b = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · exact_mod_cast h
      · exact absurd h (by positivity)
    exact ⟨by simpa using h0, rfl⟩

end FurtherProofs.NonReversible
