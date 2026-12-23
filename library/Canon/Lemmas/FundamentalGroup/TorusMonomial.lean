/-
The inversion of the circle and monomial maps of the torus, on conjugacy classes of loops.
-/
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.FundamentalGroup.Torus
import Mathlib.Algebra.Group.Conj

/-!
# The inversion of the circle and the cat map of the torus on conjugacy classes

* The inversion of the circle sends no non-trivial element of the fundamental group to a
  conjugate of itself.
* A monomial map `(a, b) ↦ (a ^ p * b ^ q, a ^ r * b ^ s)` of the torus `Circle × Circle` acts
  on the fundamental group `ℤ²` through the matrix with rows `(p, q)` and `(r, s)`.
* The cat map `(a, b) ↦ (a² b, a b)` acts through the matrix with rows `(2, 1)` and `(1, 1)`,
  no positive power of which fixes a non-zero vector: no positive power of the cat map sends a
  non-trivial element of the fundamental group to a conjugate of itself.
-/

open FundamentalGroup

namespace Circle

/-- The inversion of the circle sends no non-trivial element of the fundamental group to a
conjugate of itself, whatever the path used to come back to the base point. -/
theorem not_isConj_mulEquivOfPath_map_inv {z : Circle} {γ : FundamentalGroup Circle z}
    (hγ : γ ≠ 1) (p : Path ((Homeomorph.inv Circle) z) z) :
    ¬ IsConj γ (fundamentalGroupMulEquivOfPath p
      (map ((Homeomorph.inv Circle : Circle ≃ₜ Circle) : C(Circle, Circle)) z γ)) := by
  intro hc
  obtain ⟨a, ha⟩ := isConj_iff.1 hc
  have h1 := congrArg (fundamentalGroupEquiv z) ha
  rw [map_mul, map_mul, map_inv, mul_comm (fundamentalGroupEquiv z a), mul_inv_cancel_right,
    fundamentalGroupEquiv_mulEquivOfPath_map_inv] at h1
  have h2 : Multiplicative.toAdd (fundamentalGroupEquiv z γ) =
      -Multiplicative.toAdd (fundamentalGroupEquiv z γ) := congrArg Multiplicative.toAdd h1
  have h3 : fundamentalGroupEquiv z γ = 1 := Multiplicative.toAdd.injective (by
    show Multiplicative.toAdd (fundamentalGroupEquiv z γ) = 0
    omega)
  exact hγ ((fundamentalGroupEquiv z).injective (h3.trans (map_one _).symm))

end Circle

namespace Torus

/-- The cat map of the torus: `(a, b) ↦ (a² b, a b)`. -/
noncomputable def catMap : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1 ^ 2 * p.2, p.1 * p.2)
  invFun p := (p.1 * p.2⁻¹, p.1⁻¹ * p.2 ^ 2)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · show p.1 ^ 2 * p.2 * (p.1 * p.2)⁻¹ = p.1
      rw [pow_two, mul_assoc p.1 p.1 p.2, mul_inv_cancel_right]
    · show (p.1 ^ 2 * p.2)⁻¹ * (p.1 * p.2) ^ 2 = p.2
      have h : (p.1 * p.2) ^ 2 = p.1 ^ 2 * p.2 * p.2 := by rw [mul_pow, pow_two p.2, mul_assoc]
      rw [h, inv_mul_cancel_left]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · show (p.1 * p.2⁻¹) ^ 2 * (p.1⁻¹ * p.2 ^ 2) = p.1
      rw [mul_pow, mul_mul_mul_comm, inv_pow, inv_mul_cancel, mul_one, pow_two,
        mul_inv_cancel_right]
    · show p.1 * p.2⁻¹ * (p.1⁻¹ * p.2 ^ 2) = p.2
      rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, pow_two, inv_mul_cancel_left]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The exponents of the `n`-th power of the cat map: the entries of the `n`-th power of the
matrix with rows `(2, 1)` and `(1, 1)`, listed by rows. -/
def catExponents : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((1, 0), (0, 1))
  | n + 1 => ((2 * (catExponents n).1.1 + (catExponents n).2.1,
      2 * (catExponents n).1.2 + (catExponents n).2.2),
      ((catExponents n).1.1 + (catExponents n).2.1, (catExponents n).1.2 + (catExponents n).2.2))

/-- The `n`-th power of the cat map is the monomial map with the exponents `catExponents n`. -/
theorem catMap_pow_apply (n : ℕ) (a b : Circle) :
    (catMap ^ n) (a, b) = (a ^ (catExponents n).1.1 * b ^ (catExponents n).1.2,
      a ^ (catExponents n).2.1 * b ^ (catExponents n).2.2) := by
  induction n with
  | zero =>
    show (a, b) = (a ^ (1 : ℤ) * b ^ (0 : ℤ), a ^ (0 : ℤ) * b ^ (1 : ℤ))
    simp
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih]
    show ((a ^ (catExponents n).1.1 * b ^ (catExponents n).1.2) ^ 2 *
        (a ^ (catExponents n).2.1 * b ^ (catExponents n).2.2),
      a ^ (catExponents n).1.1 * b ^ (catExponents n).1.2 *
        (a ^ (catExponents n).2.1 * b ^ (catExponents n).2.2)) = (a ^ (2 * (catExponents n).1.1 +
          (catExponents n).2.1) * b ^ (2 * (catExponents n).1.2 + (catExponents n).2.2),
        a ^ ((catExponents n).1.1 + (catExponents n).2.1) *
          b ^ ((catExponents n).1.2 + (catExponents n).2.2))
    refine Prod.ext ?_ ?_
    · show _ = a ^ (2 * (catExponents n).1.1 + (catExponents n).2.1) *
        b ^ (2 * (catExponents n).1.2 + (catExponents n).2.2)
      rw [zpow_add, zpow_add, two_mul, two_mul, zpow_add, zpow_add, pow_two]
      simp only [mul_assoc, mul_left_comm]
    · show _ = a ^ ((catExponents n).1.1 + (catExponents n).2.1) *
        b ^ ((catExponents n).1.2 + (catExponents n).2.2)
      rw [zpow_add, zpow_add]
      simp only [mul_assoc, mul_left_comm]

/-- The exponents of the powers of the cat map: non-negative, with determinant one, and the
diagonal ones positive. -/
theorem catExponents_spec (n : ℕ) :
    1 ≤ (catExponents n).1.1 ∧ 0 ≤ (catExponents n).1.2 ∧ 0 ≤ (catExponents n).2.1 ∧
      1 ≤ (catExponents n).2.2 ∧
      (catExponents n).1.1 * (catExponents n).2.2 -
        (catExponents n).1.2 * (catExponents n).2.1 = 1 := by
  induction n with
  | zero => simp [catExponents]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show 1 ≤ 2 * (catExponents n).1.1 + (catExponents n).2.1
      omega
    · show 0 ≤ 2 * (catExponents n).1.2 + (catExponents n).2.2
      omega
    · show 0 ≤ (catExponents n).1.1 + (catExponents n).2.1
      omega
    · show 1 ≤ (catExponents n).1.2 + (catExponents n).2.2
      omega
    · show (2 * (catExponents n).1.1 + (catExponents n).2.1) *
          ((catExponents n).1.2 + (catExponents n).2.2) -
        (2 * (catExponents n).1.2 + (catExponents n).2.2) *
          ((catExponents n).1.1 + (catExponents n).2.1) = 1
      linear_combination h5

/-- For `n > 0` the trace of the `n`-th power of the cat matrix is at least three. -/
theorem three_le_catExponents_trace {n : ℕ} (hn : 0 < n) :
    3 ≤ (catExponents n).1.1 + (catExponents n).2.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨h1, h2, h3, h4, -⟩ := catExponents_spec m
  show 3 ≤ 2 * (catExponents m).1.1 + (catExponents m).2.1 +
    ((catExponents m).1.2 + (catExponents m).2.2)
  omega

/-- No positive power of the cat matrix fixes a non-zero integral vector. -/
theorem eq_zero_of_catExponents_fixed {n : ℕ} (hn : 0 < n) {k l : ℤ}
    (h1 : (catExponents n).1.1 * k + (catExponents n).1.2 * l = k)
    (h2 : (catExponents n).2.1 * k + (catExponents n).2.2 * l = l) : k = 0 ∧ l = 0 := by
  obtain ⟨-, -, -, -, hdet⟩ := catExponents_spec n
  have htr := three_le_catExponents_trace hn
  have hD : (2 - ((catExponents n).1.1 + (catExponents n).2.2)) ≠ 0 := by omega
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination ((catExponents n).2.2 - 1) * h1 - (catExponents n).1.2 * h2 - k * hdet
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination ((catExponents n).1.1 - 1) * h2 - (catExponents n).2.1 * h1 - l * hdet

end Torus

namespace FundamentalGroup

/-- A monomial map `(a, b) ↦ (a ^ p * b ^ q, a ^ r * b ^ s)` of the torus acts on pairs of
winding numbers through the matrix with rows `(p, q)` and `(r, s)`. -/
theorem torusEquiv_map_monomial (φ : C(Circle × Circle, Circle × Circle)) (p q r s : ℤ)
    (hφ : ∀ a b : Circle, φ (a, b) = (a ^ p * b ^ q, a ^ r * b ^ s)) (z w : Circle)
    (α : FundamentalGroup (Circle × Circle) (z, w)) :
    torusEquiv (φ (z, w)).1 (φ (z, w)).2 (map φ (z, w) α) =
      ((torusEquiv z w α).1 ^ p * (torusEquiv z w α).2 ^ q,
        (torusEquiv z w α).1 ^ r * (torusEquiv z w α).2 ^ s) := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath α)
  obtain ⟨Γ₁, h₁⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map continuous_fst)
  obtain ⟨Γ₂, h₂⟩ := Circle.isAddQuotientCoveringMap_exp.exists_lift (γ.map continuous_snd)
  set k : ℤ := Multiplicative.toAdd (torusEquiv z w
    (fromPath (Path.Homotopic.Quotient.mk γ))).1 with hk
  set l : ℤ := Multiplicative.toAdd (torusEquiv z w
    (fromPath (Path.Homotopic.Quotient.mk γ))).2 with hl
  have h := (torusEquiv_apply_eq_iff γ Γ₁ Γ₂ h₁ h₂ k l).1 rfl
  have h' : torusEquiv (φ (z, w)).1 (φ (z, w)).2
      (fromPath (Path.Homotopic.Quotient.mk (γ.map φ.continuous))) =
      (Multiplicative.ofAdd (p * k + q * l), Multiplicative.ofAdd (r * k + s * l)) := by
    refine (torusEquiv_apply_eq_iff (γ.map φ.continuous)
      ⟨fun t => p • Γ₁ t + q • Γ₂ t, by fun_prop⟩ ⟨fun t => r • Γ₁ t + s • Γ₂ t, by fun_prop⟩
      (fun t => ?_) (fun t => ?_) (p * k + q * l) (r * k + s * l)).2 ⟨?_, ?_⟩
    · rw [Path.map_coe, Function.comp_apply, ← Prod.mk.eta (p := γ t), hφ]
      show Circle.exp (p • Γ₁ t + q • Γ₂ t) = (γ t).1 ^ p * (γ t).2 ^ q
      rw [Circle.exp_add, Circle.exp_zsmul, Circle.exp_zsmul]
      exact congrArg₂ (fun a b => a ^ p * b ^ q) (h₁ t) (h₂ t)
    · rw [Path.map_coe, Function.comp_apply, ← Prod.mk.eta (p := γ t), hφ]
      show Circle.exp (r • Γ₁ t + s • Γ₂ t) = (γ t).1 ^ r * (γ t).2 ^ s
      rw [Circle.exp_add, Circle.exp_zsmul, Circle.exp_zsmul]
      exact congrArg₂ (fun a b => a ^ r * b ^ s) (h₁ t) (h₂ t)
    · show p • Γ₁ 1 + q • Γ₂ 1 = p • Γ₁ 0 + q • Γ₂ 0 + ((p * k + q * l : ℤ) : ℝ) * (2 * Real.pi)
      rw [h.1, h.2]
      push_cast
      simp only [zsmul_eq_mul]
      ring
    · show r • Γ₁ 1 + s • Γ₂ 1 = r • Γ₁ 0 + s • Γ₂ 0 + ((r * k + s * l : ℤ) : ℝ) * (2 * Real.pi)
      rw [h.1, h.2]
      push_cast
      simp only [zsmul_eq_mul]
      ring
  exact h'

end FundamentalGroup

namespace Torus

/-- No positive power of the cat map sends a non-trivial element of the fundamental group of the
torus to a conjugate of itself: the `n`-th power acts on `ℤ²` through the `n`-th power of the cat
matrix, which fixes no non-zero vector when `n > 0`. -/
theorem not_isConj_mulEquivOfPath_map_catMap_pow {n : ℕ} (hn : 0 < n) {x : Circle × Circle}
    {γ : FundamentalGroup (Circle × Circle) x} (hne : γ ≠ 1) (p : Path ((catMap ^ n) x) x) :
    ¬ IsConj γ (fundamentalGroupMulEquivOfPath p
      (map ((catMap ^ n : Circle × Circle ≃ₜ Circle × Circle) :
        C(Circle × Circle, Circle × Circle)) x γ)) := by
  obtain ⟨z, w⟩ := x
  intro hconj
  obtain ⟨a, ha⟩ := isConj_iff.1 hconj
  have h1 := congrArg (torusEquiv z w) ha
  rw [map_mul, map_mul, map_inv, mul_comm (torusEquiv z w a), mul_inv_cancel_right] at h1
  have h2 := torusEquiv_map_monomial ((catMap ^ n : Circle × Circle ≃ₜ Circle × Circle) :
    C(Circle × Circle, Circle × Circle)) _ _ _ _ (catMap_pow_apply n) z w γ
  have h3 := torusEquiv_mulEquivOfPath (z := ((catMap ^ n) (z, w)).1)
    (w := ((catMap ^ n) (z, w)).2) p (map ((catMap ^ n : Circle × Circle ≃ₜ Circle × Circle) :
      C(Circle × Circle, Circle × Circle)) (z, w) γ)
  have h4 : torusEquiv z w γ = ((torusEquiv z w γ).1 ^ (catExponents n).1.1 *
      (torusEquiv z w γ).2 ^ (catExponents n).1.2,
      (torusEquiv z w γ).1 ^ (catExponents n).2.1 *
        (torusEquiv z w γ).2 ^ (catExponents n).2.2) := h1.trans (h3.trans h2)
  have h5 : (catExponents n).1.1 * Multiplicative.toAdd (torusEquiv z w γ).1 +
      (catExponents n).1.2 * Multiplicative.toAdd (torusEquiv z w γ).2 =
      Multiplicative.toAdd (torusEquiv z w γ).1 :=
    (congrArg (fun v => Multiplicative.toAdd v.1) h4).symm
  have h6 : (catExponents n).2.1 * Multiplicative.toAdd (torusEquiv z w γ).1 +
      (catExponents n).2.2 * Multiplicative.toAdd (torusEquiv z w γ).2 =
      Multiplicative.toAdd (torusEquiv z w γ).2 :=
    (congrArg (fun v => Multiplicative.toAdd v.2) h4).symm
  obtain ⟨hk, hl⟩ := eq_zero_of_catExponents_fixed hn h5 h6
  refine hne ((torusEquiv z w).injective ?_)
  rw [map_one]
  exact Prod.ext (Multiplicative.toAdd.injective hk) (Multiplicative.toAdd.injective hl)

/-- A homeomorphism of the torus given by the formula of the cat map is the cat map. -/
theorem eq_catMap_of_forall {φ : Circle × Circle ≃ₜ Circle × Circle}
    (hφ : ∀ a b : Circle, φ (a, b) = (a ^ 2 * b, a * b)) : φ = catMap :=
  Homeomorph.ext fun x => hφ x.1 x.2

/-- The fundamental group of the torus is not trivial: the class with winding numbers `(1, 0)`
is not the neutral element. -/
theorem torusEquiv_symm_ne_one (z w : Circle) :
    (torusEquiv z w).symm (Multiplicative.ofAdd 1, 1) ≠ 1 := by
  intro h
  have h1 : ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) :
      Multiplicative ℤ × Multiplicative ℤ) = 1 :=
    (MulEquiv.symm_apply_eq _).1 h |>.trans (map_one _)
  exact one_ne_zero (α := ℤ) (congrArg (fun v => Multiplicative.toAdd v.1) h1)

end Torus
