/-
The horoballs of the six cusps of a congruence subgroup of the Picard group in the light cone.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.IntervalCases

/-!
# The octahedron of the Picard group in the light cone

The horoballs of height `2` at the six cusps of the congruence subgroup of level `2 + i` of the
Picard group have in the light cone the points `2 v v*`, `v` the first column of a matrix of the
Picard group.  The linear form `L(H) = (H₀₀ + H₁₁ - Re H₀₁ - Im H₀₁) / 2` takes on them the values
`|a|² + |c|² - Re (a c̄) - Im (a c̄)`, positive integers, which are `1` exactly over the six
vertices `∞, 0, 1, i, 1 + i, (1 + i)/2` of an ideal octahedron.

## Main definitions

* `Hyperbolic.Picard.octahedronVertices`: the six vertices.
* `Hyperbolic.Picard.octahedronForm`: the linear form `L`.

## Main results

* `Hyperbolic.Picard.one_le_octahedronForm`, `Hyperbolic.Picard.setOf_octahedronForm_eq_one`.
* `Hyperbolic.Picard.eq_octahedronForm_of_four`.
-/

open Matrix Complex MatrixGroups
open scoped OnePoint

noncomputable section

namespace Hyperbolic

/-- The point at infinity to which a matrix moves `∞` is the quotient of its first column. -/
theorem moebiusAtInfinity_infty_of_ne {A : SL(2, ℂ)} (h : A 1 0 ≠ 0) :
    moebiusAtInfinity A ∞ = ((A 0 0 / A 1 0 : ℂ) : OnePoint ℂ) := by
  classical
  rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
  exact if_neg h

/-- A matrix with lower left entry `0` fixes `∞`. -/
theorem moebiusAtInfinity_infty_of_eq {A : SL(2, ℂ)} (h : A 1 0 = 0) :
    moebiusAtInfinity A ∞ = ∞ :=
  OnePoint.smul_infty_eq_self_iff.2 h

/-- The null matrix of a horoball has as entries the products of the first column with its
conjugate. -/
theorem coe_mul_mul_conjTranspose_apply (A : SL(2, ℂ)) (i j : Fin 2) :
    ((A.1 * (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * A.1ᴴ : Matrix (Fin 2) (Fin 2) ℂ)) i j =
      A i 0 * (starRingEnd ℂ) (A j 0) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A dilation multiplies the first column by the square root of its factor. -/
theorem mul_dilationMatrix_apply_zero (A : SL(2, ℂ)) (r : ℝ) (hr : 0 < r) (i : Fin 2) :
    (A * dilationMatrix r hr : SL(2, ℂ)) i 0 = A i 0 * (Real.sqrt r : ℂ) := by
  show (A.1 * (dilationMatrix r hr).1) i 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, dilationMatrix]

namespace Picard

/-- The vertices `∞, 0, 1, i, 1 + i, (1 + i)/2` of an ideal octahedron. -/
def octahedronVertices : Set (OnePoint ℂ) :=
  {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((I : ℂ) : OnePoint ℂ),
    ((1 + I : ℂ) : OnePoint ℂ), (((1 + I) / 2 : ℂ) : OnePoint ℂ)}

/-- The linear form `(H₀₀ + H₁₁ - Re H₀₁ - Im H₀₁) / 2`. -/
def octahedronForm : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ where
  toFun H := ((H 0 0).re + (H 1 1).re - (H 0 1).re - (H 0 1).im) / 2
  map_add' H K := by simp; ring
  map_smul' r H := by simp; ring

/-- The value of the integral Hermitian form at a vector of Gaussian integers. -/
def octahedronValue (a c : GaussianInt) : ℤ :=
  a.re * a.re + a.im * a.im + c.re * c.re + c.im * c.im -
    (a.re * c.re + a.im * c.im) - (a.im * c.re - a.re * c.im)

/-- The form on the point of the light cone of a horoball of height `2`. -/
theorem octahedronForm_eq {A : SL(2, ℂ)} {a c : GaussianInt} (ha : A 0 0 = (a : ℂ))
    (hc : A 1 0 = (c : ℂ)) :
    octahedronForm ((A * dilationMatrix 2 two_pos : SL(2, ℂ)).1 * !![1, 0; 0, 0] *
      (A * dilationMatrix 2 two_pos : SL(2, ℂ)).1ᴴ) = (octahedronValue a c : ℝ) := by
  simp only [octahedronForm, LinearMap.coe_mk, AddHom.coe_mk, coe_mul_mul_conjTranspose_apply,
    mul_dilationMatrix_apply_zero, ha, hc, map_mul, conj_ofReal,
    GaussianInt.toComplex_def, octahedronValue]
  have e : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  simp [-GaussianInt.intCast_re, -GaussianInt.intCast_im]
  linear_combination ((a.re : ℝ) * a.re + a.im * a.im + c.re * c.re + c.im * c.im -
    (a.re * c.re + a.im * c.im) - (a.im * c.re - a.re * c.im)) / 2 * e

/-- The form is positive at nonzero vectors. -/
theorem one_le_octahedronValue {a c : GaussianInt} (h : a ≠ 0 ∨ c ≠ 0) :
    1 ≤ octahedronValue a c := by
  by_contra hlt
  have h0 : 4 * octahedronValue a c = (2 * a.re - (c.re - c.im)) ^ 2 +
      (2 * a.im - (c.re + c.im)) ^ 2 + 2 * (c.re * c.re + c.im * c.im) := by
    unfold octahedronValue; ring
  have h1 : c.re * c.re + c.im * c.im = 0 ∧ (2 * a.re - (c.re - c.im)) ^ 2 = 0 ∧
      (2 * a.im - (c.re + c.im)) ^ 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [mul_self_nonneg c.re, mul_self_nonneg c.im,
        sq_nonneg (2 * a.re - (c.re - c.im)), sq_nonneg (2 * a.im - (c.re + c.im))]
  obtain ⟨hc, h2, h3⟩ := h1
  obtain ⟨hc1, hc2⟩ : c.re = 0 ∧ c.im = 0 := mul_self_add_mul_self_eq_zero.1 hc
  rw [hc1, hc2, sq_eq_zero_iff] at h2 h3
  rcases h with h | h
  · exact h (Zsqrtd.ext (by show a.re = 0; omega) (by show a.im = 0; omega))
  · exact h (Zsqrtd.ext hc1 hc2)

/-- The vectors at which the form is `1`, up to the unit: `(1, 0)`, and `a / c` one of `0`, `1`,
`i`, `1 + i`, or `2 a = (1 + i) c`. -/
theorem cases_of_octahedronValue_eq_one {a c : GaussianInt} (h : octahedronValue a c = 1) :
    c = 0 ∨ a = 0 ∨ a = c ∨ a = ⟨0, 1⟩ * c ∨ a = ⟨1, 1⟩ * c ∨ 2 * a = ⟨1, 1⟩ * c := by
  have key : ∀ a₁ ∈ Finset.Icc (-2 : ℤ) 2, ∀ a₂ ∈ Finset.Icc (-2 : ℤ) 2,
      ∀ c₁ ∈ Finset.Icc (-1 : ℤ) 1, ∀ c₂ ∈ Finset.Icc (-1 : ℤ) 1,
        a₁ * a₁ + a₂ * a₂ + c₁ * c₁ + c₂ * c₂ - (a₁ * c₁ + a₂ * c₂) - (a₂ * c₁ - a₁ * c₂) = 1 →
        (c₁ = 0 ∧ c₂ = 0) ∨ (a₁ = 0 ∧ a₂ = 0) ∨ (a₁ = c₁ ∧ a₂ = c₂) ∨
          (a₁ = -c₂ ∧ a₂ = c₁) ∨ (a₁ = c₁ - c₂ ∧ a₂ = c₁ + c₂) ∨
          (2 * a₁ = c₁ - c₂ ∧ 2 * a₂ = c₁ + c₂) := by decide +kernel
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨c₁, c₂⟩ := c
  simp only [octahedronValue] at h
  have h0 : (2 * a₁ - (c₁ - c₂)) ^ 2 + (2 * a₂ - (c₁ + c₂)) ^ 2 +
      2 * (c₁ * c₁ + c₂ * c₂) = 4 := by linear_combination 4 * h
  have hX := sq_nonneg (2 * a₁ - (c₁ - c₂))
  have hY := sq_nonneg (2 * a₂ - (c₁ + c₂))
  have hC : c₁ * c₁ + c₂ * c₂ ≤ 2 := by linarith
  have hC₁ : c₁ * c₁ ≤ 2 := by linarith [mul_self_nonneg c₂]
  have hC₂ : c₂ * c₂ ≤ 2 := by linarith [mul_self_nonneg c₁]
  have hc₁ : -1 ≤ c₁ ∧ c₁ ≤ 1 := ⟨by nlinarith only [hC₁], by nlinarith only [hC₁]⟩
  have hc₂ : -1 ≤ c₂ ∧ c₂ ≤ 1 := ⟨by nlinarith only [hC₂], by nlinarith only [hC₂]⟩
  have hC0 := add_nonneg (mul_self_nonneg c₁) (mul_self_nonneg c₂)
  have hX' : -2 ≤ 2 * a₁ - (c₁ - c₂) ∧ 2 * a₁ - (c₁ - c₂) ≤ 2 := by
    generalize 2 * a₁ - (c₁ - c₂) = X at hX h0 ⊢
    have : X * X ≤ 4 := by linarith [sq X]
    exact ⟨by nlinarith only [this], by nlinarith only [this]⟩
  have hY' : -2 ≤ 2 * a₂ - (c₁ + c₂) ∧ 2 * a₂ - (c₁ + c₂) ≤ 2 := by
    generalize 2 * a₂ - (c₁ + c₂) = Y at hY h0 ⊢
    have : Y * Y ≤ 4 := by linarith [sq Y]
    exact ⟨by nlinarith only [this], by nlinarith only [this]⟩
  have ha₁ : -2 ≤ a₁ ∧ a₁ ≤ 2 := by omega
  have ha₂ : -2 ≤ a₂ ∧ a₂ ≤ 2 := by omega
  have := key a₁ (Finset.mem_Icc.2 ha₁) a₂ (Finset.mem_Icc.2 ha₂) c₁ (Finset.mem_Icc.2 hc₁) c₂
    (Finset.mem_Icc.2 hc₂) h
  rcases this with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
  · exact Or.inl (Zsqrtd.ext e e')
  · exact Or.inr (Or.inl (Zsqrtd.ext e e'))
  · exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext e e')))
  · refine Or.inr (Or.inr (Or.inr (Or.inl (Zsqrtd.ext ?_ ?_))))
    · simp only [Zsqrtd.re_mul]; linear_combination e
    · simp only [Zsqrtd.im_mul]; linear_combination e'
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Zsqrtd.ext ?_ ?_)))))
    · simp only [Zsqrtd.re_mul]; linear_combination e
    · simp only [Zsqrtd.im_mul]; linear_combination e'
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Zsqrtd.ext ?_ ?_)))))
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; linear_combination e
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]; linear_combination e'

/-- A matrix over the isometries of the congruence group is one of its matrices, up to sign. -/
theorem exists_eq_toSL_of_moebius_mem {h : SL(2, ℂ)} (hh : moebius h ∈ isomGamma) :
    ∃ G ∈ Gamma, h = toSL G ∨ h = -toSL G := by
  obtain ⟨G, hG, he⟩ := hh
  refine ⟨G, hG, ?_⟩
  have h1 : moebius ((toSL G)⁻¹ * h) = 1 := by
    rw [map_mul, map_inv, ← MonoidHom.comp_apply, he, inv_mul_cancel]
  rcases (moebius_eq_one_iff _).1 h1 with e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · refine Or.inr ?_
    rw [inv_mul_eq_iff_eq_mul] at e
    rw [e, mul_neg, mul_one]

/-- The first column of a translate of one of the six horoballs consists of Gaussian integers,
not both zero. -/
theorem exists_column {h : SL(2, ℂ)} (hh : moebius h ∈ isomGamma) (i : Fin 6) :
    ∃ a c : GaussianInt, (a ≠ 0 ∨ c ≠ 0) ∧ (h * cuspCoord i) 0 0 = (a : ℂ) ∧
      (h * cuspCoord i) 1 0 = (c : ℂ) := by
  have hne : ∀ k : SpecialLinearGroup (Fin 2) GaussianInt, k 0 0 ≠ 0 ∨ k 1 0 ≠ 0 := fun k => by
    by_contra hk
    simp only [not_or, not_not] at hk
    simpa [hk.1, hk.2] using entry_det k
  obtain ⟨G, -, rfl | rfl⟩ := exists_eq_toSL_of_moebius_mem hh
  · exact ⟨(G * cuspRep i) 0 0, (G * cuspRep i) 1 0, hne _,
      by rw [cuspCoord, ← map_mul]; rfl, by rw [cuspCoord, ← map_mul]; rfl⟩
  · refine ⟨-(G * cuspRep i) 0 0, -(G * cuspRep i) 1 0, (hne (G * cuspRep i)).imp
      neg_ne_zero.2 neg_ne_zero.2, ?_, ?_⟩ <;>
    · rw [cuspCoord, neg_mul, ← map_mul, SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        map_neg]
      rfl

/-- The six horoballs of height `2` and their translates lie beyond the hyperplane `L = 1`. -/
theorem one_le_octahedronForm {h : SL(2, ℂ)} (hh : moebius h ∈ isomGamma) (i : Fin 6) :
    1 ≤ octahedronForm ((h * (cuspCoord i * dilationMatrix 2 two_pos)).1 * !![1, 0; 0, 0] *
      (h * (cuspCoord i * dilationMatrix 2 two_pos)).1ᴴ) := by
  obtain ⟨a, c, hne, ha, hc⟩ := exists_column hh i
  rw [← mul_assoc h, octahedronForm_eq ha hc]
  exact_mod_cast one_le_octahedronValue hne

/-- For a matrix of the Picard group a translate of one of the six cusps has the same first
column up to a unit. -/
theorem exists_translate_eq (k : SpecialLinearGroup (Fin 2) GaussianInt) :
    ∃ (i : Fin 6) (h : SL(2, ℂ)) (u : GaussianInt), moebius h ∈ isomGamma ∧ u.norm = 1 ∧
      (h * cuspCoord i) 0 0 = (k 0 0 * u : GaussianInt) ∧
      (h * cuspCoord i) 1 0 = (k 1 0 * u : GaussianInt) := by
  obtain ⟨γ, hγ, i, hs⟩ := exists_mem_Gamma_cuspRep_inv_mul k
  set s := (cuspRep i)⁻¹ * γ * k with hsd
  have hs' : (s⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 1 0 = 0 := by
    rw [(entry_inv_one s).1, hs, neg_zero]
  have hu := entry_det s⁻¹
  rw [hs', mul_zero, sub_zero] at hu
  refine ⟨i, toSL γ⁻¹, (s⁻¹ : SpecialLinearGroup (Fin 2) GaussianInt) 0 0,
    moebius_toSL_mem_isomGamma (inv_mem hγ), norm_eq_one_of_mul_eq_one hu, ?_, ?_⟩ <;>
  · rw [cuspCoord, ← map_mul, show γ⁻¹ * cuspRep i = k * s⁻¹ by rw [hsd]; group, toSL_apply,
      entry_mul, hs', mul_zero, add_zero]

/-- The horoballs on the hyperplane `L = 1` are those at the six vertices of the octahedron. -/
theorem setOf_octahedronForm_eq_one :
    {p : OnePoint ℂ | ∃ (i : Fin 6) (h : SL(2, ℂ)), moebius h ∈ isomGamma ∧
      moebiusAtInfinity (h * (cuspCoord i * dilationMatrix 2 two_pos)) ∞ = p ∧
      octahedronForm ((h * (cuspCoord i * dilationMatrix 2 two_pos)).1 * !![1, 0; 0, 0] *
        (h * (cuspCoord i * dilationMatrix 2 two_pos)).1ᴴ) = 1} = octahedronVertices := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hd : ∀ A : SL(2, ℂ), moebiusAtInfinity (A * dilationMatrix 2 two_pos) ∞ =
      moebiusAtInfinity A ∞ := fun A => by
    by_cases h0 : A 1 0 = 0
    · rw [moebiusAtInfinity_infty_of_eq h0,
        moebiusAtInfinity_infty_of_eq (by rw [mul_dilationMatrix_apply_zero, h0, zero_mul])]
    · rw [moebiusAtInfinity_infty_of_ne h0,
        moebiusAtInfinity_infty_of_ne (by rw [mul_dilationMatrix_apply_zero]
                                          exact mul_ne_zero h0 h2),
        mul_dilationMatrix_apply_zero, mul_dilationMatrix_apply_zero, mul_div_mul_right _ _ h2]
  ext p
  constructor
  · rintro ⟨i, h, hh, rfl, hv⟩
    obtain ⟨a, c, hne, ha, hc⟩ := exists_column hh i
    rw [← mul_assoc h] at hv
    rw [octahedronForm_eq ha hc] at hv
    rw [← mul_assoc h, hd]
    have hv' : octahedronValue a c = 1 := by exact_mod_cast hv
    by_cases hc0 : (c : ℂ) = 0
    · rw [moebiusAtInfinity_infty_of_eq (hc.trans hc0)]
      simp [octahedronVertices]
    rw [moebiusAtInfinity_infty_of_ne (by rw [hc]; exact hc0), ha, hc]
    rcases cases_of_octahedronValue_eq_one hv' with e | e | e | e | e | e
    · simp [e] at hc0
    · simp [e, octahedronVertices]
    · simp [e, hc0, octahedronVertices]
    · rw [e, map_mul, mul_div_cancel_right₀ _ hc0]
      simp [octahedronVertices, GaussianInt.toComplex_def]
    · rw [e, map_mul, mul_div_cancel_right₀ _ hc0]
      simp [octahedronVertices, GaussianInt.toComplex_def]
    · have e' : (2 : ℂ) * a = (1 + I) * c := by
        have := congrArg GaussianInt.toComplex e
        rw [map_mul, map_mul, map_ofNat,
          show GaussianInt.toComplex ⟨1, 1⟩ = 1 + I by simp [GaussianInt.toComplex_def]] at this
        exact this
      rw [show (a : ℂ) / c = (1 + I) / 2 by field_simp; linear_combination e']
      simp [octahedronVertices]
  · intro hp
    have get : ∀ k : SpecialLinearGroup (Fin 2) GaussianInt,
        (∀ u : GaussianInt, u.norm = 1 → octahedronValue (k 0 0 * u) (k 1 0 * u) = 1) →
        moebiusAtInfinity (toSL k) ∞ = p →
        p ∈ {p : OnePoint ℂ | ∃ (i : Fin 6) (h : SL(2, ℂ)), moebius h ∈ isomGamma ∧
          moebiusAtInfinity (h * (cuspCoord i * dilationMatrix 2 two_pos)) ∞ = p ∧
          octahedronForm ((h * (cuspCoord i * dilationMatrix 2 two_pos)).1 * !![1, 0; 0, 0] *
            (h * (cuspCoord i * dilationMatrix 2 two_pos)).1ᴴ) = 1} := by
      intro k hk hkp
      obtain ⟨i, h, u, hh, hu, ha, hc⟩ := exists_translate_eq k
      refine ⟨i, h, hh, ?_, ?_⟩
      · have hu0 : (u : ℂ) ≠ 0 := fun h0 => by
          rw [GaussianInt.toComplex_eq_zero] at h0
          simp [h0] at hu
        rw [← hkp, ← mul_assoc h, hd]
        by_cases h0 : (k 1 0 : ℂ) = 0
        · rw [moebiusAtInfinity_infty_of_eq (by rw [hc, map_mul, h0, zero_mul]),
            moebiusAtInfinity_infty_of_eq ((toSL_apply k 1 0).trans h0)]
        · rw [moebiusAtInfinity_infty_of_ne (by rw [hc, map_mul]; exact mul_ne_zero h0 hu0),
            moebiusAtInfinity_infty_of_ne (by rw [toSL_apply]; exact h0), ha, hc, map_mul, map_mul,
            mul_div_mul_right _ _ hu0, toSL_apply, toSL_apply]
      · rw [← mul_assoc h, octahedronForm_eq ha hc, hk u hu, Int.cast_one]
    have get' : ∀ (k : SpecialLinearGroup (Fin 2) GaussianInt) (a c : GaussianInt),
        k 0 0 = a → k 1 0 = c → octahedronValue a c = 1 →
        (∀ u : GaussianInt, octahedronValue (a * u) (c * u) = u.norm * octahedronValue a c) →
        (if (c : ℂ) = 0 then ∞ else ((a / c : ℂ) : OnePoint ℂ)) = p →
        p ∈ {p : OnePoint ℂ | ∃ (i : Fin 6) (h : SL(2, ℂ)), moebius h ∈ isomGamma ∧
          moebiusAtInfinity (h * (cuspCoord i * dilationMatrix 2 two_pos)) ∞ = p ∧
          octahedronForm ((h * (cuspCoord i * dilationMatrix 2 two_pos)).1 * !![1, 0; 0, 0] *
            (h * (cuspCoord i * dilationMatrix 2 two_pos)).1ᴴ) = 1} := by
      intro k a c ha hc hv hmul hp'
      refine get k (fun u hu => by rw [ha, hc, hmul, hu, hv, mul_one]) ?_
      by_cases h0 : (c : ℂ) = 0
      · rw [moebiusAtInfinity_infty_of_eq (by rw [toSL_apply, hc]; exact h0), ← hp', if_pos h0]
      · rw [moebiusAtInfinity_infty_of_ne (by rw [toSL_apply, hc]; exact h0), ← hp', if_neg h0,
          toSL_apply, toSL_apply, ha, hc]
    have hscale : ∀ a c u : GaussianInt,
        octahedronValue (a * u) (c * u) = u.norm * octahedronValue a c := fun a c u => by
      simp [octahedronValue, Zsqrtd.norm_def]
      ring
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact get' 1 1 0 rfl rfl rfl (hscale 1 0) (by simp)
    · exact get' invn 0 1 rfl rfl rfl (hscale 0 1) (by simp)
    · exact get' (transl 1 * invn) 1 1 (by decide +kernel) (by decide +kernel) rfl (hscale 1 1)
        (by simp)
    · exact get' (transl ⟨0, 1⟩ * invn) ⟨0, 1⟩ 1 (by decide +kernel) (by decide +kernel) rfl
        (hscale _ 1) (by simp [GaussianInt.toComplex_def])
    · exact get' (transl ⟨1, 1⟩ * invn) ⟨1, 1⟩ 1 (by decide +kernel) (by decide +kernel) rfl
        (hscale _ 1) (by simp [GaussianInt.toComplex_def])
    · refine get' ⟨!![1, 0; ⟨1, -1⟩, 1], by simp [Matrix.det_fin_two]⟩ 1 ⟨1, -1⟩ rfl rfl rfl
        (hscale 1 _) ?_
      have h1 : (1 - I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
      simp [GaussianInt.toComplex_def, ← sub_eq_add_neg, h1]
      field_simp
      linear_combination Complex.I_sq

/-- A linear form that is `1` on the points of the light cone of the horoballs of height `2` at
`∞`, `0`, `1` and `i` agrees with `L` on all Hermitian matrices. -/
theorem eq_octahedronForm_of_four {L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ}
    (h₁ : L ((2 : ℝ) • idealPointMatrix ∞) = 1)
    (h₂ : L ((2 : ℝ) • idealPointMatrix ((0 : ℂ) : OnePoint ℂ)) = 1)
    (h₃ : L ((2 : ℝ) • idealPointMatrix ((1 : ℂ) : OnePoint ℂ)) = 1)
    (h₄ : L ((2 : ℝ) • idealPointMatrix ((I : ℂ) : OnePoint ℂ)) = 1)
    {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : Matrix.IsHermitian H) : L H = octahedronForm H := by
  set x := (H 0 1).re
  set y := (H 0 1).im
  have e00 : H 0 0 = ((H 0 0).re : ℂ) := (conj_eq_iff_re.1 (hH.apply 0 0)).symm
  have e11 : H 1 1 = ((H 1 1).re : ℂ) := (conj_eq_iff_re.1 (hH.apply 1 1)).symm
  have e10 : H 1 0 = (starRingEnd ℂ) (H 0 1) := (hH.apply 1 0).symm
  have e : H = (((H 0 0).re - x - y) / 2) • ((2 : ℝ) • idealPointMatrix ∞) +
      (((H 1 1).re - x - y) / 2) • ((2 : ℝ) • idealPointMatrix ((0 : ℂ) : OnePoint ℂ)) +
      (x / 2) • ((2 : ℝ) • idealPointMatrix ((1 : ℂ) : OnePoint ℂ)) +
      (y / 2) • ((2 : ℝ) • idealPointMatrix ((I : ℂ) : OnePoint ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [idealPointMatrix, e00.symm, e11.symm, e10, x, y, Complex.ext_iff] <;>
      ring_nf
  conv_lhs => rw [e]
  simp only [map_add, map_smul (_ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ) _, smul_eq_mul] at h₁ h₂ h₃ h₄ ⊢
  rw [h₁, h₂, h₃, h₄]
  simp only [octahedronForm, LinearMap.coe_mk, AddHom.coe_mk, x, y]
  ring

end Picard

end Hyperbolic

end
