/-
Parabolic Möbius transformations determined by commutation relations and by the traces of
products.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.PartnerTable

/-!
# Parabolic transformations determined by their relations with given ones

Call an isometry of hyperbolic 3-space *parabolic* here when it is the Möbius transformation of a
matrix of `SL(2, ℂ)` of trace `2`.  A parabolic isometry that commutes with the Möbius
transformation of `parabolicMatrix p c`, `c ≠ 0`, is the Möbius transformation of some
`parabolicMatrix p b`; and when the product of two parabolic isometries is parabolic, the trace of
the product of their matrices is `2` or `-2`, which is an equation for the parameters.  With the
translation by `2` and the parabolic transformations with fixed points `0` and `i` and parameter
`2` as reference, these two facts determine three further parabolic isometries.

* `Hyperbolic.mul_comm_of_moebius_mul_comm`: if two Möbius transformations commute and the first
  matrix has nonzero trace, the matrices commute.
* `Hyperbolic.exists_eq_moebius_parabolicMatrix_of_commute`: the parabolic isometries that commute
  with a parabolic transformation with fixed point `p`.
* `Hyperbolic.eq_of_parabolic_relations_of_normalized`: the determination of three parabolic
  isometries by their relations.
-/

open Complex Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- If the Möbius transformations of two matrices of `SL(2, ℂ)` are equal and the second matrix
has trace `2`, the first one has trace `2` or `-2`. -/
theorem trace_eq_two_or_neg_two_of_moebius_eq {A C : SpecialLinearGroup (Fin 2) ℂ}
    (h : moebius A = moebius C) (hC : C 0 0 + C 1 1 = 2) :
    A 0 0 + A 1 1 = 2 ∨ A 0 0 + A 1 1 = -2 := by
  rcases coe_eq_or_eq_neg_of_moebius_eq h with e | e
  · left
    have e00 := congrFun (congrFun e 0) 0
    have e11 := congrFun (congrFun e 1) 1
    rw [← hC]
    exact congrArg₂ (· + ·) e00 e11
  · right
    have e00 : A 0 0 = -C 0 0 := congrFun (congrFun e 0) 0
    have e11 : A 1 1 = -C 1 1 := congrFun (congrFun e 1) 1
    rw [e00, e11]
    linear_combination -hC

/-- If the Möbius transformations of two matrices of `SL(2, ℂ)` commute and the trace of the
first matrix is not zero, then the two matrices commute. -/
theorem mul_comm_of_moebius_mul_comm {A B : SpecialLinearGroup (Fin 2) ℂ}
    (h : moebius A * moebius B = moebius B * moebius A) (hA : A 0 0 + A 1 1 ≠ 0) :
    A * B = B * A := by
  rw [← map_mul, ← map_mul] at h
  rcases coe_eq_or_eq_neg_of_moebius_eq h with e | e
  · exact Subtype.ext e
  · exfalso
    have htr : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = -(A : Matrix (Fin 2) (Fin 2) ℂ).trace :=
      calc (A : Matrix (Fin 2) (Fin 2) ℂ).trace
          = ((A * B * B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
            rw [mul_inv_cancel_right]
        _ = (-((B * A : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              ((B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
            rw [SpecialLinearGroup.coe_mul, e]
        _ = -(((B⁻¹ : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
              ((B * A : SpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trace := by
            rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
        _ = -(A : Matrix (Fin 2) (Fin 2) ℂ).trace := by
            rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    rw [Matrix.trace_fin_two] at htr
    exact hA (by linear_combination htr / 2)

/-- A matrix of `SL(2, ℂ)` of trace `2` that commutes with `parabolicMatrix p c`, where `c ≠ 0`,
is the matrix `parabolicMatrix p b`, where `b` is its lower left entry. -/
theorem eq_parabolicMatrix_of_mul_comm {A : SpecialLinearGroup (Fin 2) ℂ} {p c : ℂ} (hc : c ≠ 0)
    (hA : A 0 0 + A 1 1 = 2) (h : A * parabolicMatrix p c = parabolicMatrix p c * A) :
    A = parabolicMatrix p (A 1 0) := by
  obtain ⟨l00, -, l10, -⟩ := Geodesic.mul_entries A (parabolicMatrix p c)
  obtain ⟨r00, -, r10, -⟩ := Geodesic.mul_entries (parabolicMatrix p c) A
  obtain ⟨c00, c01, c10, c11⟩ := parabolicMatrix_apply p c
  have h00 := l00.symm.trans
    ((congrArg (fun M : SpecialLinearGroup (Fin 2) ℂ => M 0 0) h).trans r00)
  have h10 := l10.symm.trans
    ((congrArg (fun M : SpecialLinearGroup (Fin 2) ℂ => M 1 0) h).trans r10)
  rw [c00, c01, c10] at h00
  rw [c00, c10, c11] at h10
  have e01 : A 0 1 = -(A 1 0 * p ^ 2) := by
    apply mul_left_cancel₀ hc
    linear_combination h00
  have e11 : A 1 1 = A 0 0 - 2 * p * A 1 0 := by
    apply mul_left_cancel₀ hc
    linear_combination h10
  obtain ⟨d00, d01, d10, d11⟩ := parabolicMatrix_apply p (A 1 0)
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_
  · rw [d00]
    linear_combination hA / 2 - e11 / 2
  · rw [d01, e01]
  · rw [d10]
  · rw [d11]
    linear_combination hA / 2 + e11 / 2

/-- An isometry that is the Möbius transformation of a matrix of trace `2` and commutes with the
Möbius transformation of `parabolicMatrix p c`, where `c ≠ 0`, is the Möbius transformation of
`parabolicMatrix p b` for some `b`. -/
theorem exists_eq_moebius_parabolicMatrix_of_commute {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {p c : ℂ} (hc : c ≠ 0)
    (hg : ∃ A : SpecialLinearGroup (Fin 2) ℂ, g = moebius A ∧ A 0 0 + A 1 1 = 2)
    (h : g * moebius (parabolicMatrix p c) = moebius (parabolicMatrix p c) * g) :
    ∃ b : ℂ, g = moebius (parabolicMatrix p b) := by
  obtain ⟨A, rfl, hA⟩ := hg
  have hA0 : A 0 0 + A 1 1 ≠ 0 := by
    rw [hA]
    exact two_ne_zero
  exact ⟨A 1 0, congrArg moebius
    (eq_parabolicMatrix_of_mul_comm hc hA (mul_comm_of_moebius_mul_comm h hA0))⟩

/-- If the product of the Möbius transformations of `parabolicMatrix p c` and
`parabolicMatrix q d` is the Möbius transformation of a matrix of trace `2`, then
`c * d * (p - q) ^ 2` is `0` or `4`. -/
theorem mul_mul_sq_eq_zero_or_eq_four_of_moebius_mul {p c q d : ℂ}
    (h : ∃ C : SpecialLinearGroup (Fin 2) ℂ,
      moebius (parabolicMatrix p c) * moebius (parabolicMatrix q d) = moebius C ∧
        C 0 0 + C 1 1 = 2) :
    c * d * (p - q) ^ 2 = 0 ∨ c * d * (p - q) ^ 2 = 4 := by
  obtain ⟨C, hC, htr⟩ := h
  rw [← map_mul] at hC
  have key := trace_parabolicMatrix_mul p c q d
  rcases trace_eq_two_or_neg_two_of_moebius_eq hC htr with e | e
  · left
    linear_combination key - e
  · right
    linear_combination key - e

/-- If the product of the translation by `w` and the Möbius transformation of
`parabolicMatrix p c` is the Möbius transformation of a matrix of trace `2`, then `c * w` is `0`
or `-4`. -/
theorem mul_eq_zero_or_eq_neg_four_of_translation_mul {w p c : ℂ}
    (h : ∃ C : SpecialLinearGroup (Fin 2) ℂ,
      translation w * moebius (parabolicMatrix p c) = moebius C ∧ C 0 0 + C 1 1 = 2) :
    c * w = 0 ∨ c * w = -4 := by
  obtain ⟨C, hC, htr⟩ := h
  rw [← moebius_translationMatrix, ← map_mul] at hC
  have key := trace_translationMatrix_mul_parabolicMatrix w p c
  rcases trace_eq_two_or_neg_two_of_moebius_eq hC htr with e | e
  · left
    linear_combination e - key
  · right
    linear_combination e - key

/-- The product of the Möbius transformation of `parabolicMatrix 0 2` and the inverse of the
translation by `2` is the Möbius transformation of `parabolicMatrix 1 (-2)`. -/
theorem moebius_parabolicMatrix_mul_inv_translation_two :
    moebius (parabolicMatrix 0 2) * (translation 2)⁻¹ = moebius (parabolicMatrix 1 (-2)) := by
  rw [translation_inv_eq, ← moebius_translationMatrix, ← map_mul,
    parabolicMatrix_mul_translationMatrix_eq_neg, moebius_neg_matrix]

/-- **Three parabolic isometries determined by their relations.** Let `t`, `y`, `z` be isometries
of hyperbolic 3-space other than the identity such that `t`, `y`, `z` and the products `y * v`,
`t * y`, `t * z⁻¹` are Möbius transformations of matrices of trace `2`, where `v` is the Möbius
transformation of `parabolicMatrix i 2`.  If `t` commutes with the translation by `2`, `z`
commutes with `v`, and `y` commutes with the Möbius transformation of `parabolicMatrix 1 (-2)`,
then `t` is the translation by `4i`, and `y` and `z` are the Möbius transformations of
`parabolicMatrix 1 i` and of `parabolicMatrix i (-i)`. -/
theorem eq_of_parabolic_relations_of_normalized {t y z : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hpar : ∀ g ∈ ({t, y, z, y * moebius (parabolicMatrix I 2), t * y, t * z⁻¹} :
      Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)),
      ∃ A : SpecialLinearGroup (Fin 2) ℂ, g = moebius A ∧ A 0 0 + A 1 1 = 2)
    (ht : t ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (htx : t * translation 2 = translation 2 * t)
    (hzv : z * moebius (parabolicMatrix I 2) = moebius (parabolicMatrix I 2) * z)
    (hyu : y * moebius (parabolicMatrix 1 (-2)) = moebius (parabolicMatrix 1 (-2)) * y) :
    t = translation (4 * I) ∧ y = moebius (parabolicMatrix 1 I) ∧
      z = moebius (parabolicMatrix I (-I)) := by
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  obtain ⟨η, rfl⟩ := exists_eq_moebius_parabolicMatrix_of_commute (neg_ne_zero.2 two)
    (hpar y (by simp)) hyu
  obtain ⟨b, rfl⟩ := exists_eq_moebius_parabolicMatrix_of_commute two (hpar z (by simp)) hzv
  obtain ⟨K, rfl, -⟩ := hpar t (by simp)
  obtain ⟨τ, hτ⟩ := exists_eq_translation_of_commute_translation two htx
  rw [hτ] at hpar ht ⊢
  have hη : η ≠ 0 := fun h => hy ((moebius_parabolicMatrix_eq_one_iff _ _).2 h)
  have hb : b ≠ 0 := fun h => hz ((moebius_parabolicMatrix_eq_one_iff _ _).2 h)
  have hτ0 : τ ≠ 0 := fun h => ht (by rw [h, translation_zero])
  -- the product `y * v` is parabolic
  have hsq : ((1 : ℂ) - I) ^ 2 = -2 * I := by linear_combination I_sq
  have eη : η = I := by
    rcases mul_mul_sq_eq_zero_or_eq_four_of_moebius_mul (hpar _ (by simp :
      moebius (parabolicMatrix 1 η) * moebius (parabolicMatrix I 2) ∈ _)) with h | h
    · rw [hsq] at h
      exact absurd (by linear_combination (I / 4) * h + η * I_sq) hη
    · rw [hsq] at h
      linear_combination (I / 4) * h + η * I_sq
  -- the product `t * y` is parabolic
  have eτ : τ = 4 * I := by
    rcases mul_eq_zero_or_eq_neg_four_of_translation_mul (hpar _ (by simp :
      translation τ * moebius (parabolicMatrix 1 η) ∈ _)) with h | h
    · rw [eη] at h
      exact absurd (by linear_combination (-I) * h + τ * I_sq) hτ0
    · rw [eη] at h
      linear_combination (-I) * h + τ * I_sq
  -- the product `t * z⁻¹` is parabolic
  have eb : b = -I := by
    have h3 := hpar (translation τ * (moebius (parabolicMatrix I b))⁻¹) (by simp)
    rw [← map_inv, parabolicMatrix_inv] at h3
    rcases mul_eq_zero_or_eq_neg_four_of_translation_mul h3 with h | h
    · rw [eτ] at h
      exact absurd (by linear_combination (I / 4) * h + b * I_sq) hb
    · rw [eτ] at h
      linear_combination (I / 4) * h + b * I_sq
  exact ⟨by rw [eτ], by rw [eη], by rw [eb]⟩

end Hyperbolic
