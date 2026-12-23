/-
Normal form of three parabolic isometries of hyperbolic 3-space with parabolic quotients.
-/
import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.Lemmas.Hyperbolic.Rigidity.Determination

/-!
# Normal form of three parabolic isometries

Call an isometry of hyperbolic 3-space *parabolic* here when it is the Möbius transformation of a
matrix of `SL(2, ℂ)` of trace `2`.  This property is invariant under conjugation by every
isometry, also by those that reverse the orientation, and under inversion.

Let `x`, `w`, `v` be parabolic isometries, no two of which commute, such that the products
`w * x⁻¹`, `x * v⁻¹`, `w * v⁻¹` are parabolic as well.  Then one isometry conjugates the
translation by `2` and the Möbius transformations of `parabolicMatrix 0 2` and of
`parabolicMatrix i 2` to `x`, `w`, `v`.  Indeed `x` is conjugate to the translation by `2`; the
trace of the product with its inverse then forces the lower left entries of the matrices of `w`
and `v` to be `2`, so that these are `parabolicMatrix p 2` and `parabolicMatrix q 2`; a
translation moves `p` to `0`; and the trace of the product `w * v⁻¹` gives `(p - q) ^ 2 = -1`,
so `q - p` is `i` or `-i`, and in the second case the reflection `(z, t) ↦ (conj z, t)`
exchanges the two.

* `Hyperbolic.exists_moebius_trace_eq_two_conj`, `Hyperbolic.exists_moebius_trace_eq_two_inv`:
  conjugates and inverses of parabolic isometries are parabolic.
* `Hyperbolic.eq_parabolicMatrix_of_trace_eq_two`,
  `Hyperbolic.eq_translationMatrix_of_trace_eq_two`: the matrices of `SL(2, ℂ)` of trace `2`.
* `Hyperbolic.exists_conj_eq_of_parabolic_pair`, `Hyperbolic.exists_conj_eq_of_parabolic_triple`:
  the normal form.
-/

open Complex ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- Conjugate matrices of `SL(2, ℂ)` have the same trace. -/
theorem trace_conj_eq (P A : SpecialLinearGroup (Fin 2) ℂ) :
    (P * A * P⁻¹) 0 0 + (P * A * P⁻¹) 1 1 = A 0 0 + A 1 1 := by
  have htr : ((P * A * P⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace =
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
  exact htr

/-- The conjugate by any isometry of the Möbius transformation of a matrix of trace `2` is the
Möbius transformation of a matrix of trace `2`. -/
theorem exists_moebius_trace_eq_two_conj {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∃ A : SpecialLinearGroup (Fin 2) ℂ, g = moebius A ∧ A 0 0 + A 1 1 = 2)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, h * g * h⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2 := by
  obtain ⟨A, rfl, hA⟩ := hg
  obtain ⟨P, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection h
  · exact ⟨P * A * P⁻¹, by rw [map_mul, map_mul, map_inv], by rw [trace_conj_eq, hA]⟩
  · refine ⟨P * SpecialLinearGroup.map (starRingEnd ℂ) A * P⁻¹, ?_, ?_⟩
    · have hinv : (moebius P * reflection)⁻¹ = reflection * (moebius P)⁻¹ := by
        rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc reflection, reflection_mul_reflection,
          one_mul, mul_inv_cancel]
      rw [hinv, map_mul, map_mul, map_inv, ← reflection_mul_moebius_mul_reflection]
      simp only [mul_assoc]
    · rw [trace_conj_eq]
      have h00 : SpecialLinearGroup.map (starRingEnd ℂ) A 0 0 = conj (A 0 0) := rfl
      have h11 : SpecialLinearGroup.map (starRingEnd ℂ) A 1 1 = conj (A 1 1) := rfl
      rw [h00, h11, ← map_add, hA, map_ofNat]

/-- The inverse of the Möbius transformation of a matrix of trace `2` is the Möbius
transformation of a matrix of trace `2`. -/
theorem exists_moebius_trace_eq_two_inv {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∃ A : SpecialLinearGroup (Fin 2) ℂ, g = moebius A ∧ A 0 0 + A 1 1 = 2) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, g⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2 := by
  obtain ⟨A, rfl, hA⟩ := hg
  have h : ((A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
    rw [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h00 : (A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 0 0 = A 1 1 := congrFun (congrFun h 0) 0
  have h11 : (A⁻¹ : SpecialLinearGroup (Fin 2) ℂ) 1 1 = A 0 0 := congrFun (congrFun h 1) 1
  exact ⟨A⁻¹, by rw [map_inv], by rw [h00, h11, add_comm, hA]⟩

/-- A matrix of `SL(2, ℂ)` of trace `2` whose lower left entry `c` is not zero is the matrix
`parabolicMatrix p c` with `p = (a - 1) / c`, where `a` is its upper left entry. -/
theorem eq_parabolicMatrix_of_trace_eq_two {A : SpecialLinearGroup (Fin 2) ℂ}
    (hA : A 0 0 + A 1 1 = 2) (hc : A 1 0 ≠ 0) :
    A = parabolicMatrix ((A 0 0 - 1) / A 1 0) (A 1 0) := by
  have hdet := Geodesic.det_eq A
  obtain ⟨d00, d01, d10, d11⟩ := parabolicMatrix_apply ((A 0 0 - 1) / A 1 0) (A 1 0)
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_
  · rw [d00, mul_div_cancel₀ _ hc]
    ring
  · have h1 : A 1 0 * ((A 0 0 - 1) / A 1 0) ^ 2 = (A 0 0 - 1) ^ 2 / A 1 0 := by
      field_simp
    rw [d01, h1, eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero,
      ← mul_left_inj' hc, add_mul, div_mul_cancel₀ _ hc, zero_mul]
    linear_combination (A 0 0) * hA - hdet
  · rw [d10]
  · rw [d11, mul_div_cancel₀ _ hc]
    linear_combination hA

/-- A matrix of `SL(2, ℂ)` of trace `2` whose lower left entry is zero is the matrix of a
translation. -/
theorem eq_translationMatrix_of_trace_eq_two {A : SpecialLinearGroup (Fin 2) ℂ}
    (hA : A 0 0 + A 1 1 = 2) (hc : A 1 0 = 0) : A = translationMatrix (A 0 1) := by
  have hdet := Geodesic.det_eq A
  rw [hc, mul_zero, sub_zero] at hdet
  have h0 : (A 0 0 - 1) ^ 2 = 0 := by linear_combination (A 0 0) * hA - hdet
  have h00 : A 0 0 = 1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  have h11 : A 1 1 = 1 := by linear_combination hA - h00
  exact Geodesic.ext_entries h00 rfl hc h11

/-- An isometry that is the Möbius transformation of a matrix of trace `2`, whose product with
the inverse of the translation by `2` is of this kind too, and that does not commute with the
translation by `2`, is the Möbius transformation of `parabolicMatrix p 2` for some `p`. -/
theorem exists_eq_moebius_parabolicMatrix_two {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : ∃ A : SpecialLinearGroup (Fin 2) ℂ, g = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hgx : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      g * (translation 2)⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hne : translation 2 * g ≠ g * translation 2) :
    ∃ p : ℂ, g = moebius (parabolicMatrix p 2) := by
  obtain ⟨A, rfl, hA⟩ := hg
  obtain ⟨C, hC, hCtr⟩ := hgx
  rw [translation_inv_eq, ← moebius_translationMatrix, ← map_mul] at hC
  obtain ⟨⟨h00, -, -, h11⟩, -⟩ := mul_translationMatrix_apply A (-2)
  have hc : A 1 0 = 0 ∨ A 1 0 = 2 := by
    rcases trace_eq_two_or_neg_two_of_moebius_eq hC hCtr with e | e
    · left
      rw [h00, h11] at e
      linear_combination (-1 / 2 : ℂ) * e + (1 / 2 : ℂ) * hA
    · right
      rw [h00, h11] at e
      linear_combination (-1 / 2 : ℂ) * e + (1 / 2 : ℂ) * hA
  rcases hc with hc | hc
  · exfalso
    apply hne
    rw [eq_translationMatrix_of_trace_eq_two hA hc, moebius_translationMatrix]
    exact translation_mul_translation_comm _ _
  · have hc0 : A 1 0 ≠ 0 := by
      rw [hc]
      exact two_ne_zero
    refine ⟨(A 0 0 - 1) / A 1 0, ?_⟩
    have h := eq_parabolicMatrix_of_trace_eq_two hA hc0
    rw [hc] at h
    rw [hc]
    exact congrArg moebius h

/-- Conjugation by a translation moves the fixed point of a parabolic matrix. -/
theorem translation_mul_moebius_parabolicMatrix_mul_inv (s p c : ℂ) :
    translation s * moebius (parabolicMatrix p c) * (translation s)⁻¹ =
      moebius (parabolicMatrix (p + s) c) := by
  have key : translationMatrix s * parabolicMatrix p c =
      parabolicMatrix (p + s) c * translationMatrix s := by
    obtain ⟨-, l00, l01, l10, l11⟩ := mul_translationMatrix_apply (parabolicMatrix p c) s
    obtain ⟨⟨r00, r01, r10, r11⟩, -⟩ := mul_translationMatrix_apply (parabolicMatrix (p + s) c) s
    obtain ⟨c00, c01, c10, c11⟩ := parabolicMatrix_apply p c
    obtain ⟨d00, d01, d10, d11⟩ := parabolicMatrix_apply (p + s) c
    refine Geodesic.ext_entries ?_ ?_ ?_ ?_
    · rw [l00, r00, c00, c10, d00]
      ring
    · rw [l01, r01, c01, c11, d00, d01]
      ring
    · rw [l10, r10, c10, d10]
    · rw [l11, r11, c11, d10, d11]
      ring
  rw [mul_inv_eq_iff_eq_mul, ← moebius_translationMatrix, ← map_mul, ← map_mul, key]

/-- Conjugation by a translation composed with the reflection `(z, t) ↦ (conj z, t)`: the fixed
point and the parameter of a parabolic matrix are conjugated, then the fixed point is moved. -/
theorem translation_mul_reflection_mul_moebius_parabolicMatrix_mul_inv (s p c : ℂ) :
    translation s * reflection * moebius (parabolicMatrix p c) * (translation s * reflection)⁻¹ =
      moebius (parabolicMatrix (conj p + s) (conj c)) := by
  have hinv : (translation s * reflection)⁻¹ = reflection * (translation s)⁻¹ := by
    rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc reflection, reflection_mul_reflection,
      one_mul, mul_inv_cancel]
  rw [hinv, ← translation_mul_moebius_parabolicMatrix_mul_inv, ← map_conj_parabolicMatrix,
    ← reflection_mul_moebius_mul_reflection]
  simp only [mul_assoc]

/-- Two parabolic isometries in normal position with respect to the translation by `2`. -/
theorem exists_conj_eq_of_parabolic_pair {w v : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hw : ∃ A : SpecialLinearGroup (Fin 2) ℂ, w = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hv : ∃ A : SpecialLinearGroup (Fin 2) ℂ, v = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hwx : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      w * (translation 2)⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hxv : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      translation 2 * v⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hwv : ∃ A : SpecialLinearGroup (Fin 2) ℂ, w * v⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2)
    (nxw : translation 2 * w ≠ w * translation 2) (nxv : translation 2 * v ≠ v * translation 2)
    (nwv : w * v ≠ v * w) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      translation 2 = h * translation 2 * h⁻¹ ∧ w = h * moebius (parabolicMatrix 0 2) * h⁻¹ ∧
      v = h * moebius (parabolicMatrix I 2) * h⁻¹ := by
  obtain ⟨p, rfl⟩ := exists_eq_moebius_parabolicMatrix_two hw hwx nxw
  have hvx : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      v * (translation 2)⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2 := by
    have h := exists_moebius_trace_eq_two_inv hxv
    rwa [_root_.mul_inv_rev, inv_inv] at h
  obtain ⟨q, rfl⟩ := exists_eq_moebius_parabolicMatrix_two hv hvx nxv
  rw [← map_inv, parabolicMatrix_inv] at hwv
  rcases mul_mul_sq_eq_zero_or_eq_four_of_moebius_mul hwv with h0 | h4
  · exfalso
    have h1 : (p - q) ^ 2 = 0 := by linear_combination (-1 / 4 : ℂ) * h0
    have h2 : p = q := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    rw [h2] at nwv
    exact nwv rfl
  · have hsq : (q - p - I) * (q - p + I) = 0 := by
      linear_combination (-1 / 4 : ℂ) * h4 - I_sq
    rcases mul_eq_zero.1 hsq with e | e
    · have hq : q = I + p := by linear_combination e
      refine ⟨translation p, ?_, ?_, ?_⟩
      · rw [eq_mul_inv_iff_mul_eq]
        exact translation_mul_translation_comm _ _
      · rw [translation_mul_moebius_parabolicMatrix_mul_inv, zero_add]
      · rw [translation_mul_moebius_parabolicMatrix_mul_inv, hq]
    · have hq : q = conj I + p := by
        rw [conj_I]
        linear_combination e
      refine ⟨translation p * reflection, ?_, ?_, ?_⟩
      · have hinv : (translation p * reflection)⁻¹ = reflection * (translation p)⁻¹ := by
          rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc reflection,
            reflection_mul_reflection, one_mul, mul_inv_cancel]
        have h2 : translation p * reflection * translation 2 * (reflection * (translation p)⁻¹) =
            translation p * (reflection * translation 2 * reflection) * (translation p)⁻¹ := by
          simp only [mul_assoc]
        rw [hinv, h2, reflection_mul_translation_mul_reflection, map_ofNat,
          eq_mul_inv_iff_mul_eq]
        exact translation_mul_translation_comm _ _
      · rw [translation_mul_reflection_mul_moebius_parabolicMatrix_mul_inv, map_zero, zero_add,
          map_ofNat]
      · rw [translation_mul_reflection_mul_moebius_parabolicMatrix_mul_inv, map_ofNat, hq]

/-- The translation by `2` is not the identity. -/
theorem translation_two_ne_one : translation 2 ≠ 1 := fun h =>
  two_ne_zero (translation_injective (h.trans translation_zero.symm))

/-- **Normal form of three parabolic isometries.** Let `x`, `w`, `v` be isometries of hyperbolic
3-space, no two of which commute, such that these three and the products `w * x⁻¹`, `x * v⁻¹`,
`w * v⁻¹` are Möbius transformations of matrices of trace `2`.  Then one isometry conjugates the
translation by `2` and the Möbius transformations of `parabolicMatrix 0 2` and of
`parabolicMatrix i 2` to `x`, `w`, `v`. -/
theorem exists_conj_eq_of_parabolic_triple {x w v : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hpar : ∀ g ∈ ({x, w, v, w * x⁻¹, x * v⁻¹, w * v⁻¹} :
      Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)),
      ∃ A : SpecialLinearGroup (Fin 2) ℂ, g = moebius A ∧ A 0 0 + A 1 1 = 2)
    (hxw : x * w ≠ w * x) (hxv : x * v ≠ v * x) (hwv : w * v ≠ v * w) :
    ∃ h : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      x = h * translation 2 * h⁻¹ ∧ w = h * moebius (parabolicMatrix 0 2) * h⁻¹ ∧
      v = h * moebius (parabolicMatrix I 2) * h⁻¹ := by
  -- `x` is conjugate to the translation by `2`
  obtain ⟨A, hxA, hA⟩ := hpar x (by simp)
  have hx1 : x ≠ 1 := fun h => hxw (by rw [h, one_mul, mul_one])
  have h2 : moebius (translationMatrix 2) ≠ 1 := by
    rw [moebius_translationMatrix]
    exact translation_two_ne_one
  obtain ⟨P, hP⟩ := exists_moebius_eq_conj_of_trace_eq (B₁ := translationMatrix 2) (B₂ := A) h2
    (by rw [← hxA]; exact hx1) (Or.inl (by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, hA]
      show (2 : ℂ) = 1 + 1
      norm_num))
  rw [← hxA, moebius_translationMatrix] at hP
  -- conjugation by the inverse of `moebius P`
  set k : UpperHalfSpace ≃ᵢ UpperHalfSpace := moebius P with hk
  set φ : MulAut (UpperHalfSpace ≃ᵢ UpperHalfSpace) := MulAut.conj k⁻¹ with hφ
  have φapply : ∀ g, φ g = k⁻¹ * g * k⁻¹⁻¹ := fun g => rfl
  have φx : φ x = translation 2 := by
    rw [φapply, hP]
    group
  have φpar : ∀ g ∈ ({x, w, v, w * x⁻¹, x * v⁻¹, w * v⁻¹} :
      Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)),
      ∃ A : SpecialLinearGroup (Fin 2) ℂ, φ g = moebius A ∧ A 0 0 + A 1 1 = 2 :=
    fun g hg => exists_moebius_trace_eq_two_conj (hpar g hg) k⁻¹
  have hwx' : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      φ w * (translation 2)⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2 := by
    rw [← φx, ← map_inv, ← map_mul]
    exact φpar _ (by simp)
  have hxv' : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      translation 2 * (φ v)⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2 := by
    rw [← φx, ← map_inv, ← map_mul]
    exact φpar _ (by simp)
  have hwv' : ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      φ w * (φ v)⁻¹ = moebius A ∧ A 0 0 + A 1 1 = 2 := by
    rw [← map_inv, ← map_mul]
    exact φpar _ (by simp)
  have nxw : translation 2 * φ w ≠ φ w * translation 2 := fun h => by
    rw [← φx, ← map_mul, ← map_mul] at h
    exact hxw (φ.injective h)
  have nxv : translation 2 * φ v ≠ φ v * translation 2 := fun h => by
    rw [← φx, ← map_mul, ← map_mul] at h
    exact hxv (φ.injective h)
  have nwv : φ w * φ v ≠ φ v * φ w := fun h => by
    rw [← map_mul, ← map_mul] at h
    exact hwv (φ.injective h)
  obtain ⟨h, e1, e2, e3⟩ := exists_conj_eq_of_parabolic_pair (φpar w (by simp))
    (φpar v (by simp)) hwx' hxv' hwv' nxw nxv nwv
  have back : ∀ g m, φ g = h * m * h⁻¹ → g = k * h * m * (k * h)⁻¹ := by
    intro g m hg
    have h1 : g = k * φ g * k⁻¹ := by
      rw [φapply]
      group
    rw [h1, hg]
    group
  exact ⟨k * h, back x _ (φx.trans e1), back w _ e2, back v _ e3⟩

end Hyperbolic
