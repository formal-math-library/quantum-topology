/-
The points of two glued copies of the trinion of SL₂.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.LegForm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Points of two glued copies of `ℂ² ⊗ ℂ² ⊗ ℂ²`

A point of `ℂ² ⊗ ℂ² ⊗ ℂ²` is given by two slices `m a`, matrices of size two.  A pair of such
points lies on the zero fibre of the moment map gluing the index `a` of both when the polar forms
of the determinant on the slices add up to zero.  Where the form on the slices of the first point
is nondegenerate, a change of basis of the glued index makes all slices of rank one, and then the
factor `2` can be exchanged with the factor `3` among the four that are left.

## Main definitions

* `GarsideBaxter.MooreTachikawa.IsPairZero m n`: the zero fibre.
* `GarsideBaxter.MooreTachikawa.sliceMoment₁`, `GarsideBaxter.MooreTachikawa.sliceMoment₂`: the
  quadratic functions of one point that the group of the glued index fixes.
* `GarsideBaxter.MooreTachikawa.sliceProduct`: those of the two points.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_isPairZero_swap`: the exchange of two factors.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa

/-- The polar form of the determinant of matrices of size two. -/
def detPolar {R : Type*} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R) : R :=
  A 0 0 * B 1 1 + A 1 1 * B 0 0 - A 0 1 * B 1 0 - A 1 0 * B 0 1

/-- The Gram matrix of two slices for the polar form of the determinant. -/
def sliceGram (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => detPolar (m a) (m b)

/-- The zero fibre of the moment map that glues the index of the slices of two points. -/
def IsPairZero (m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  sliceGram m + sliceGram n = 0

/-- The moment matrix of the first index of the slices. -/
def sliceMoment₁ {R : Type*} [CommRing R] (m : Fin 2 → Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  m 0 * planeForm * (m 1)ᵀ - m 1 * planeForm * (m 0)ᵀ

/-- The moment matrix of the second index of the slices. -/
def sliceMoment₂ {R : Type*} [CommRing R] (m : Fin 2 → Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  (m 0)ᵀ * planeForm * m 1 - (m 1)ᵀ * planeForm * m 0

/-- The contraction of the slices of two points. -/
def sliceProduct {R : Type*} [CommRing R] (m n : Fin 2 → Matrix (Fin 2) (Fin 2) R)
    (i j k l : Fin 2) : R :=
  m 0 i j * n 1 k l - m 1 i j * n 0 k l

/-- A change of basis of the index of the slices. -/
def mixSlices (h : Matrix (Fin 2) (Fin 2) ℂ) (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun a => h a 0 • m 0 + h a 1 • m 1

/-- The polar form is symmetric. -/
theorem detPolar_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) : detPolar A B = detPolar B A := by
  simp only [detPolar]
  ring

/-- The polar form on the diagonal is twice the determinant. -/
theorem detPolar_self (A : Matrix (Fin 2) (Fin 2) ℂ) : detPolar A A = 2 * A.det := by
  simp only [detPolar, det_fin_two]
  ring

/-- The Gram matrix after a change of basis. -/
theorem sliceGram_mixSlices (h : Matrix (Fin 2) (Fin 2) ℂ)
    (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    sliceGram (mixSlices h m) = h * sliceGram m * hᵀ := by
  ext a b
  simp [sliceGram, mixSlices, detPolar, mul_apply, Fin.sum_univ_two]
  ring

/-- The moment matrix of the first index after a change of basis. -/
theorem sliceMoment₁_mixSlices (h : Matrix (Fin 2) (Fin 2) ℂ)
    (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    sliceMoment₁ (mixSlices h m) = h.det • sliceMoment₁ m := by
  ext i j
  simp [sliceMoment₁, planeForm, mixSlices, det_fin_two, mul_apply,
    Fin.sum_univ_two]
  ring

/-- The moment matrix of the second index after a change of basis. -/
theorem sliceMoment₂_mixSlices (h : Matrix (Fin 2) (Fin 2) ℂ)
    (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    sliceMoment₂ (mixSlices h m) = h.det • sliceMoment₂ m := by
  ext i j
  simp [sliceMoment₂, planeForm, mixSlices, det_fin_two, mul_apply,
    Fin.sum_univ_two]
  ring

/-- The contraction after a change of basis. -/
theorem sliceProduct_mixSlices (h : Matrix (Fin 2) (Fin 2) ℂ)
    (m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (i j k l : Fin 2) :
    sliceProduct (mixSlices h m) (mixSlices h n) i j k l =
      h.det * sliceProduct m n i j k l := by
  simp [sliceProduct, mixSlices, det_fin_two]
  ring

/-- A nondegenerate binary quadratic form has two independent zeros. -/
theorem exists_isotropic_basis {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : Gᵀ = G) (hdet : G.det ≠ 0) :
    ∃ h : Matrix (Fin 2) (Fin 2) ℂ, h.det = 1 ∧
      (h * G * hᵀ) 0 0 = 0 ∧ (h * G * hᵀ) 1 1 = 0 := by
  have h10 : G 1 0 = G 0 1 := congrFun (congrFun hG 0) 1
  rw [det_fin_two, h10] at hdet
  rcases eq_or_ne (G 0 0) 0 with hp | hp
  · have hq : G 0 1 ≠ 0 := fun e => hdet (by rw [hp, e]; ring)
    refine ⟨!![1, 0; -G 1 1 / (2 * G 0 1), 1], by simp [det_fin_two], ?_, ?_⟩ <;>
      simp [mul_apply, vecMul, dotProduct, Fin.sum_univ_two, hp, h10]
    field_simp
    ring
  · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (G 0 1 ^ 2 - G 0 0 * G 1 1) two_pos
    have hd0 : d ≠ 0 := fun e => hdet (by rw [e] at hd; linear_combination hd)
    refine ⟨!![(-G 0 1 + d) / (2 * d), G 0 0 / (2 * d); (-G 0 1 - d) / G 0 0, 1], ?_, ?_, ?_⟩
    · simp [det_fin_two]
      field_simp
      ring
    · simp [mul_apply, vecMul, dotProduct, Fin.sum_univ_two, h10]
      field_simp
      linear_combination G 0 0 * hd
    · simp [mul_apply, vecMul, dotProduct, Fin.sum_univ_two, h10]
      field_simp
      linear_combination hd

/-- A singular matrix of size two is an outer product. -/
theorem exists_eq_vecMulVec {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det = 0) :
    ∃ u v, A = vecMulVec u v := by
  rw [det_fin_two] at h
  rcases eq_or_ne (A 0) 0 with e | e
  · refine ⟨![0, 1], A 1, Matrix.ext fun i j => ?_⟩
    fin_cases i <;> simp [vecMulVec_apply, congrFun e j]
  · obtain ⟨j₀, hj⟩ := Function.ne_iff.1 e
    refine ⟨![1, A 1 j₀ / A 0 j₀], A 0, Matrix.ext fun i j => ?_⟩
    fin_cases i
    · simp [vecMulVec_apply]
    · simp only [vecMulVec_apply]
      change A 1 j = A 1 j₀ / A 0 j₀ * A 0 j
      rw [div_mul_eq_mul_div, eq_div_iff hj]
      rcases Fin.exists_fin_two.1 ⟨j₀, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
        first | linear_combination h | linear_combination -h | ring

/-- The polar form at outer products is a product of two areas. -/
theorem detPolar_vecMulVec (u v u' v' : Fin 2 → ℂ) :
    detPolar (vecMulVec u v) (vecMulVec u' v') =
      (u 0 * u' 1 - u 1 * u' 0) * (v 0 * v' 1 - v 1 * v' 0) := by
  simp only [detPolar, vecMulVec_apply]
  ring

/-- The exchange of two factors where all slices have rank one. -/
theorem exists_isPairZero_swap_of_rankOne {u v u' v' w s w' s' : Fin 2 → ℂ}
    (hz : (u 0 * u' 1 - u 1 * u' 0) * (v 0 * v' 1 - v 1 * v' 0) =
      (w 0 * w' 1 - w 1 * w' 0) * (s 0 * s' 1 - s 1 * s' 0))
    (hne : (u 0 * u' 1 - u 1 * u' 0) * (v 0 * v' 1 - v 1 * v' 0) ≠ 0)
    {m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hm₀ : m 0 = vecMulVec u v)
    (hm₁ : m 1 = vecMulVec u' v') (hn₀ : n 0 = vecMulVec w' s') (hn₁ : n 1 = -vecMulVec w s) :
    ∃ m' n', IsPairZero m' n' ∧ sliceMoment₁ m' = sliceMoment₁ m ∧
      sliceMoment₂ m' = sliceMoment₁ n ∧ sliceMoment₁ n' = sliceMoment₂ m ∧
      sliceMoment₂ n' = sliceMoment₂ n ∧
      ∀ i j k l, sliceProduct m' n' i j k l = sliceProduct m n i k j l := by
  have hv : v 0 * v' 1 - v 1 * v' 0 ≠ 0 := right_ne_zero_of_mul hne
  have hw : w 0 * w' 1 - w 1 * w' 0 ≠ 0 := left_ne_zero_of_mul (hz ▸ hne)
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = (v 0 * v' 1 - v 1 * v' 0) / (w 0 * w' 1 - w 1 * w' 0) := ⟨_, rfl⟩
  have hβ0 : β ≠ 0 := hβ ▸ div_ne_zero hv hw
  have hb : β * (w 0 * w' 1 - w 1 * w' 0) = v 0 * v' 1 - v 1 * v' 0 := by
    rw [hβ, div_mul_cancel₀ _ hw]
  have hu : β * (u 0 * u' 1 - u 1 * u' 0) = s 0 * s' 1 - s 1 * s' 0 := mul_left_cancel₀ hw <| by
    linear_combination (u 0 * u' 1 - u 1 * u' 0) * hb + hz
  refine ⟨![vecMulVec u w, β • vecMulVec u' w'], ![β⁻¹ • vecMulVec v' s', -vecMulVec v s],
    ?_, ?_, ?_, ?_, ?_, fun i j k l => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [sliceGram, detPolar, vecMulVec_apply] <;> field_simp <;>
      first
        | linear_combination (β * (u 0 * u' 1 - u 1 * u' 0)) * hb +
            (v 0 * v' 1 - v 1 * v' 0) * hu
        | ring
  · ext a b
    simp [sliceMoment₁, planeForm, hm₀, hm₁, mul_apply, Fin.sum_univ_two, vecMulVec_apply]
    linear_combination (u a * u' b + u' a * u b) * hb
  · ext a b
    simp [sliceMoment₁, sliceMoment₂, planeForm, hn₀, hn₁, mul_apply, Fin.sum_univ_two,
      vecMulVec_apply]
    linear_combination (w a * w' b + w' a * w b) * hu
  · ext a b
    simp [sliceMoment₁, sliceMoment₂, planeForm, hm₀, hm₁, mul_apply, Fin.sum_univ_two,
      vecMulVec_apply]
    field_simp
    linear_combination -(v a * v' b + v' a * v b) * hu
  · ext a b
    simp [sliceMoment₂, planeForm, hn₀, hn₁, mul_apply, Fin.sum_univ_two, vecMulVec_apply]
    field_simp
    linear_combination -(s a * s' b + s' a * s b) * hb
  · simp [sliceProduct, hm₀, hm₁, hn₀, hn₁, vecMulVec_apply]
    field_simp

/-- **Exchange of two factors.**  A point of the zero fibre where the form on the first slices is
nondegenerate has a partner on the zero fibre with the second factor of the first point and the
first factor of the second exchanged. -/
theorem exists_isPairZero_swap {m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} (hz : IsPairZero m n)
    (hdet : (sliceGram m).det ≠ 0) :
    ∃ m' n', IsPairZero m' n' ∧ sliceMoment₁ m' = sliceMoment₁ m ∧
      sliceMoment₂ m' = sliceMoment₁ n ∧ sliceMoment₁ n' = sliceMoment₂ m ∧
      sliceMoment₂ n' = sliceMoment₂ n ∧
      ∀ i j k l, sliceProduct m' n' i j k l = sliceProduct m n i k j l := by
  obtain ⟨h, hh, h₀, h₁⟩ := exists_isotropic_basis (G := sliceGram m)
    (Matrix.ext fun a b => detPolar_comm _ _) hdet
  rw [← sliceGram_mixSlices] at h₀ h₁
  obtain ⟨p, hp⟩ : ∃ p, p = mixSlices h m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = mixSlices h n := ⟨_, rfl⟩
  rw [← hp] at h₀ h₁
  have hpq : ∀ a b, detPolar (q a) (q b) = -detPolar (p a) (p b) := fun a b => by
    have e : sliceGram p + sliceGram q = 0 := by
      rw [hp, hq, sliceGram_mixSlices, sliceGram_mixSlices, ← Matrix.add_mul, ← Matrix.mul_add,
        show sliceGram m + sliceGram n = 0 from hz]
      simp
    have := congrFun (congrFun e a) b
    simp [sliceGram] at this
    linear_combination this
  replace h₀ : detPolar (p 0) (p 0) = 0 := h₀
  replace h₁ : detPolar (p 1) (p 1) = 0 := h₁
  have hd : ∀ {A : Matrix (Fin 2) (Fin 2) ℂ}, detPolar A A = 0 → A.det = 0 := fun {A} e => by
    simpa [detPolar_self] using e
  obtain ⟨u, v, huv⟩ := exists_eq_vecMulVec (hd h₀)
  obtain ⟨u', v', huv'⟩ := exists_eq_vecMulVec (hd h₁)
  obtain ⟨w', s', hws'⟩ := exists_eq_vecMulVec (hd (by rw [hpq, h₀, neg_zero] :
    detPolar (q 0) (q 0) = 0))
  obtain ⟨w, s, hws⟩ := exists_eq_vecMulVec (A := -q 1) <| by
    rw [det_neg, hd (by rw [hpq, h₁, neg_zero] : detPolar (q 1) (q 1) = 0), mul_zero]
  have h01 : detPolar (p 0) (p 1) ≠ 0 := fun e => hdet <| by
    have hg : (sliceGram p).det = 0 := by
      simp [det_fin_two, sliceGram, h₀, e]
    rw [hp, sliceGram_mixSlices, det_mul, det_mul, det_transpose, hh, one_mul, mul_one] at hg
    exact hg
  rw [neg_eq_iff_eq_neg] at hws
  have e := hpq 0 1
  rw [huv, huv', hws', hws, detPolar_vecMulVec] at e
  simp only [detPolar, Matrix.neg_apply, vecMulVec_apply] at e
  rw [huv, huv', detPolar_vecMulVec] at h01
  obtain ⟨m', n', h', e₁, e₂, e₃, e₄, e₅⟩ :=
    exists_isPairZero_swap_of_rankOne (by linear_combination e) h01 huv huv' hws' hws
  refine ⟨m', n', h', ?_, ?_, ?_, ?_, fun i j k l => ?_⟩
  · rw [e₁, hp, sliceMoment₁_mixSlices, hh, one_smul]
  · rw [e₂, hq, sliceMoment₁_mixSlices, hh, one_smul]
  · rw [e₃, hp, sliceMoment₂_mixSlices, hh, one_smul]
  · rw [e₄, hq, sliceMoment₂_mixSlices, hh, one_smul]
  · rw [e₅, hp, hq, sliceProduct_mixSlices, hh, one_mul]

end GarsideBaxter.MooreTachikawa
