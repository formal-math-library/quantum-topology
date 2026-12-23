/-
Laurent series that expand rational functions with a value at infinity.
-/
import Canon.Lemmas.QuantumLoop.DrinfeldPolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.LaurentSeries

/-!
# Values at infinity

`HasLimit φ L` says that the Laurent series `φ` in `z` is the expansion of a rational function
with the value `L` at `z = ∞`.  Such limits are unique, pass through sums, products and quotients,
and the ratio `Q(a z) / Q(b z)` has the limit `(a / b) ^ deg Q`.

## Main declarations

* `GarsideBaxter.Transfer.HasLimit`, `HasLimit.unique`.
* `GarsideBaxter.Transfer.HasLimit.add`, `HasLimit.mul`, `HasLimit.inv`, `HasLimit.zpow`,
  `HasLimit.map`.
* `GarsideBaxter.Transfer.hasLimit_ratio`.
-/

open Polynomial LaurentSeries

namespace GarsideBaxter.Transfer

variable {F : Type*} [Field F]

/-- A polynomial as a Laurent series. -/
noncomputable def polyLaurent : F[X] →+* LaurentSeries F :=
  (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom

/-- Polynomials embed in the Laurent series. -/
theorem polyLaurent_injective : Function.Injective (polyLaurent (F := F)) :=
  HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)

/-- The Laurent series is the expansion of a rational function with value `L` at infinity. -/
def HasLimit (φ : LaurentSeries F) (L : F) : Prop :=
  ∃ P R : F[X], R ≠ 0 ∧ P.natDegree ≤ R.natDegree ∧ φ * polyLaurent R = polyLaurent P ∧
    P.coeff R.natDegree = R.leadingCoeff * L

namespace HasLimit

variable {φ ψ : LaurentSeries F} {L M : F}

/-- A constant is its own limit. -/
theorem const (c : F) : HasLimit (polyLaurent (C c)) c :=
  ⟨C c, 1, one_ne_zero, by simp, by simp, by simp⟩

/-- The limit is unique. -/
theorem unique (h : HasLimit φ L) (h' : HasLimit φ M) : L = M := by
  obtain ⟨P, R, hR, hP, hφ, hL⟩ := h
  obtain ⟨P', R', hR', hP', hφ', hM⟩ := h'
  have h : P * R' = P' * R := polyLaurent_injective (by
    rw [map_mul, map_mul, ← hφ, ← hφ', mul_right_comm])
  have h1 := congrArg (fun p : F[X] => p.coeff (R.natDegree + R'.natDegree)) h
  rw [coeff_mul_add_eq_of_natDegree_le hP le_rfl, add_comm R.natDegree,
    coeff_mul_add_eq_of_natDegree_le hP' le_rfl, coeff_natDegree, coeff_natDegree, hL, hM] at h1
  refine mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.2 hR) (leadingCoeff_ne_zero.2 hR')) ?_
  linear_combination h1

/-- Limits multiply. -/
theorem mul (h : HasLimit φ L) (h' : HasLimit ψ M) : HasLimit (φ * ψ) (L * M) := by
  obtain ⟨P, R, hR, hP, hφ, hL⟩ := h
  obtain ⟨P', R', hR', hP', hψ, hM⟩ := h'
  refine ⟨P * P', R * R', mul_ne_zero hR hR', ?_, ?_, ?_⟩
  · rw [natDegree_mul hR hR']
    exact natDegree_mul_le.trans (add_le_add hP hP')
  · rw [map_mul, map_mul, mul_mul_mul_comm, hφ, hψ]
  · rw [natDegree_mul hR hR', coeff_mul_add_eq_of_natDegree_le hP hP', hL, hM, leadingCoeff_mul]
    ring

/-- Limits add. -/
theorem add (h : HasLimit φ L) (h' : HasLimit ψ M) : HasLimit (φ + ψ) (L + M) := by
  obtain ⟨P, R, hR, hP, hφ, hL⟩ := h
  obtain ⟨P', R', hR', hP', hψ, hM⟩ := h'
  refine ⟨P * R' + R * P', R * R', mul_ne_zero hR hR', ?_, ?_, ?_⟩
  · rw [natDegree_mul hR hR']
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (add_le_add hP le_rfl))
      (natDegree_mul_le.trans (add_le_add le_rfl hP')))
  · rw [map_add, map_mul, map_mul, map_mul, ← hφ, ← hψ]
    ring
  · rw [natDegree_mul hR hR', coeff_add, coeff_mul_add_eq_of_natDegree_le hP le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl hP', coeff_natDegree, coeff_natDegree, hL, hM,
      leadingCoeff_mul]
    ring

/-- A nonzero limit may be inverted. -/
theorem inv (h : HasLimit φ L) (hL0 : L ≠ 0) : HasLimit φ⁻¹ L⁻¹ := by
  obtain ⟨P, R, hR, hP, hφ, hL⟩ := h
  have hne : P.coeff R.natDegree ≠ 0 := hL ▸ mul_ne_zero (leadingCoeff_ne_zero.2 hR) hL0
  have hdeg : P.natDegree = R.natDegree := le_antisymm hP (le_natDegree_of_ne_zero hne)
  have hP0 : P ≠ 0 := fun h => hne (by rw [h, coeff_zero])
  have hφ0 : φ ≠ 0 := fun h => hP0 (polyLaurent_injective (by rw [← hφ, h, zero_mul, map_zero]))
  refine ⟨R, P, hP0, hdeg.ge, ?_, ?_⟩
  · rw [← hφ, inv_mul_cancel_left₀ hφ0]
  · rw [hdeg, coeff_natDegree, Polynomial.leadingCoeff, Polynomial.leadingCoeff, hdeg, hL,
      Polynomial.leadingCoeff, mul_inv_cancel_right₀ hL0]

/-- The limit of `1`. -/
theorem one : HasLimit (1 : LaurentSeries F) 1 := by
  simpa using const (F := F) 1

/-- Limits take powers. -/
theorem pow (h : HasLimit φ L) : ∀ k : ℕ, HasLimit (φ ^ k) (L ^ k)
  | 0 => by simpa using one
  | k + 1 => by simpa [pow_succ] using (pow h k).mul h

/-- A nonzero limit takes integer powers. -/
theorem zpow (h : HasLimit φ L) (hL : L ≠ 0) : ∀ e : ℤ, HasLimit (φ ^ e) (L ^ e)
  | .ofNat k => by simpa using h.pow k
  | .negSucc k => by simpa using (h.pow (k + 1)).inv (pow_ne_zero _ hL)

/-- Limits of finite products. -/
theorem prod {X : Type*} (s : Finset X) {f : X → LaurentSeries F} {g : X → F}
    (h : ∀ x ∈ s, HasLimit (f x) (g x)) : HasLimit (∏ x ∈ s, f x) (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- Limits of finite sums. -/
theorem sum {X : Type*} (s : Finset X) {f : X → LaurentSeries F} {g : X → F}
    (h : ∀ x ∈ s, HasLimit (f x) (g x)) : HasLimit (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (F := F) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

end HasLimit

/-- Limits pass to extensions of the field. -/
theorem HasLimit.map {E : Type*} [Field E] (f : F →+* E) {p : PowerSeries F} {L : F}
    (h : HasLimit (HahnSeries.ofPowerSeries ℤ F p) L) :
    HasLimit (HahnSeries.ofPowerSeries ℤ E (PowerSeries.map f p)) (f L) := by
  obtain ⟨P, R, hR, hP, hφ, hL⟩ := h
  have hps : p * (R : PowerSeries F) = P :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
      rw [map_mul]
      exact hφ)
  refine ⟨P.map f, R.map f, (Polynomial.map_ne_zero_iff f.injective).2 hR, ?_, ?_, ?_⟩
  · rw [natDegree_map, natDegree_map]
    exact hP
  · have h1 := congrArg (HahnSeries.ofPowerSeries ℤ E) (congrArg (PowerSeries.map f) hps)
    rw [map_mul (PowerSeries.map f), map_mul, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe] at h1
    exact h1
  · rw [natDegree_map, coeff_map, leadingCoeff_map, hL, map_mul]


/-- **The ratio `Q(a z) / Q(b z)` tends to `(a / b) ^ deg Q`.** -/
theorem hasLimit_ratio {Q : F[X]} (hQ : Q ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    HasLimit (HahnSeries.ofPowerSeries ℤ F (PowerSeries.rescale a (Q : PowerSeries F)) /
      HahnSeries.ofPowerSeries ℤ F (PowerSeries.rescale b (Q : PowerSeries F)))
      ((a / b) ^ Q.natDegree) := by
  have hne : Q.comp (C b * X) ≠ 0 := fun h => by
    have := congrArg (fun p : F[X] => p.coeff Q.natDegree) h
    simp [Polynomial.comp_C_mul_X_coeff, hQ, hb] at this
  have hdeg : ∀ {c : F}, c ≠ 0 → (Q.comp (C c * X)).natDegree = Q.natDegree := fun hc => by
    rw [natDegree_comp, natDegree_C_mul_X _ hc, mul_one]
  refine ⟨Q.comp (C a * X), Q.comp (C b * X), hne, by rw [hdeg ha, hdeg hb], ?_, ?_⟩
  · rw [QuantumLoop.rescale_coe, QuantumLoop.rescale_coe]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ polyLaurent_injective).2 hne)
  · rw [Polynomial.leadingCoeff, hdeg hb, Polynomial.comp_C_mul_X_coeff,
      Polynomial.comp_C_mul_X_coeff, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ hb)]

end GarsideBaxter.Transfer
