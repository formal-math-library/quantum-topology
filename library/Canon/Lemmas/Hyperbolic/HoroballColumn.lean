/-
Horoballs determine the products of the first columns of their coordinates.
-/
import Canon.Hyperbolic.CuspCompactification
import Canon.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Hyperbolic.PicardCanonicalCell

/-!
# Horoballs and first columns

A horoball `g • {1 < t}` determines the null Hermitian matrix `v v*` of the first column `v` of
`g` and its centre, and every isometry carries horoballs to horoballs.
-/

noncomputable section

open Matrix Set ComplexConjugate
open scoped MatrixGroups

namespace Hyperbolic

open UpperHalfSpace

/-- The matrix `v v*` of the first column `v` of a matrix. -/
def columnProduct (g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (g : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, 0] * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ

/-- A matrix that fixes the horoball at `∞` of height one fixes its column product. -/
theorem columnProduct_eq_one_of_horoball_eq {g : SL(2, ℂ)} (h : horoball g = horoball 1) :
    columnProduct g = columnProduct 1 := by
  have hmem : ∀ q : UpperHalfSpace, 1 < q.t → 1 < (g • q).t := fun q hq => by
    have : g • q ∈ horoball g := ⟨q, hq, rfl⟩
    rw [h] at this
    obtain ⟨p, hp, e⟩ := this
    rw [← e]
    simpa using hp
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hn : 0 < Complex.normSq (g 1 0) := Complex.normSq_pos.2 hc
    set T := max 2 (2 / Complex.normSq (g 1 0))
    have hT : 1 < T := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have hT' : 2 ≤ Complex.normSq (g 1 0) * T := by
      rw [mul_comm, ← div_le_iff₀ hn]
      exact le_max_right _ _
    have h1 : 1 < (poincareExtension g (mk 0 T (one_pos.trans hT))).t :=
      hmem (mk 0 T (one_pos.trans hT)) hT
    simp only [poincareExtension, mk_z, mk_t, mul_zero, zero_add] at h1
    have h0 := Complex.normSq_nonneg (g 1 1)
    rw [lt_div_iff₀ (by positivity), one_mul] at h1
    nlinarith
  have ha : 0 < Complex.normSq (g 0 0) := by
    refine Complex.normSq_pos.2 fun ha => ?_
    have := HalfSpaceAux.det_entries g
    simp [ha, hc] at this
  have ha1 : Complex.normSq (g 0 0) = 1 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have : mk 0 ((1 + Complex.normSq (g 0 0)) / 2) (by positivity) ∈ horoball g := by
        rw [h]
        exact ⟨_, show 1 < (1 + Complex.normSq (g 0 0)) / 2 by linarith, one_smul _ _⟩
      obtain ⟨q, (hq : 1 < q.t), e⟩ := this
      have ht := congrArg UpperHalfSpace.t e
      simp only [smul_t_of_lower_left_eq_zero g hc, mk_t] at ht
      nlinarith
    · have := hmem (mk 0 (2 / (1 + Complex.normSq (g 0 0))) (by positivity))
        (by rw [mk_t, lt_div_iff₀ (by positivity)]; linarith)
      rw [smul_t_of_lower_left_eq_zero g hc, mk_t, mul_div_assoc', lt_div_iff₀ (by positivity)]
        at this
      linarith
  ext i j
  have hn : g 0 0 * conj (g 0 0) = 1 := by rw [Complex.mul_conj, ha1, Complex.ofReal_one]
  fin_cases i <;> fin_cases j <;>
    simp [columnProduct, Matrix.mul_apply, Fin.sum_univ_two, hc, hn]

/-- The column product depends only on the horoball. -/
theorem columnProduct_eq_of_horoball_eq {g h : SL(2, ℂ)} (e : horoball g = horoball h) :
    columnProduct g = columnProduct h := by
  have h1 : horoball (h⁻¹ * g) = horoball 1 := by
    rw [← moebius_image_horoball, e, moebius_image_horoball, inv_mul_cancel]
  have key : ∀ a b : SL(2, ℂ), columnProduct (a * b) =
      (a : Matrix (Fin 2) (Fin 2) ℂ) * columnProduct b * (a : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
    fun a b => by simp [columnProduct, Matrix.mul_assoc]
  rw [show g = h * (h⁻¹ * g) by group, key, columnProduct_eq_one_of_horoball_eq h1, ← key,
    mul_one]

/-- The centre of a horoball depends only on the horoball. -/
theorem moebiusAtInfinity_infty_eq_of_horoball_eq {g h : SL(2, ℂ)} (e : horoball g = horoball h) :
    moebiusAtInfinity g (OnePoint.infty) = moebiusAtInfinity h (OnePoint.infty) := by
  have e' := columnProduct_eq_of_horoball_eq e
  have h11 : g 1 0 * conj (g 1 0) = h 1 0 * conj (h 1 0) := by
    simpa [columnProduct, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) e'
  have h01 : g 0 0 * conj (g 1 0) = h 0 0 * conj (h 1 0) := by
    simpa [columnProduct, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) e'
  by_cases hc : g 1 0 = 0
  · have hc' : h 1 0 = 0 := by
      rw [hc, zero_mul, eq_comm, Complex.mul_conj, Complex.ofReal_eq_zero] at h11
      exact Complex.normSq_eq_zero.1 h11
    rw [moebiusAtInfinity_infty_of_eq hc, moebiusAtInfinity_infty_of_eq hc']
  · have hc' : h 1 0 ≠ 0 := fun hc' => hc (by simpa [hc'] using h11)
    rw [moebiusAtInfinity_infty_of_ne hc, moebiusAtInfinity_infty_of_ne hc']
    congr 1
    rw [← mul_div_mul_right (g 0 0) (g 1 0) ((map_ne_zero (starRingEnd ℂ)).2 hc), h01, h11,
      mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).2 hc')]

/-- The reflection `(z, t) ↦ (conj z, t)` carries a horoball to the one with the conjugate
coordinate. -/
theorem exists_reflection_image_horoball (g : SL(2, ℂ)) :
    ∃ g', reflection '' horoball g = horoball g' := by
  have hsmul : ∀ p : UpperHalfSpace,
      Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g • reflection p = reflection (g • p) := by
    intro p
    refine UpperHalfSpace.ext ?_ ?_
    · show (poincareExtension _ _).z = conj (poincareExtension _ _).z
      simp [poincareExtension, map_div₀, Complex.normSq_conj, ← map_mul, ← map_add]
      simp [map_mul, map_add, Complex.conj_ofReal]
    · show (poincareExtension _ _).t = (poincareExtension _ _).t
      simp [poincareExtension, Complex.normSq_conj, ← map_mul, ← map_add]
  refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨reflection p, hp, hsmul p⟩
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨g • reflection p, ⟨reflection p, hp, rfl⟩, (hsmul _).symm.trans ?_⟩
    have e : reflection (reflection p) = p := DFunLike.congr_fun reflection_mul_reflection p
    exact congrArg (fun q => Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g • q) e

/-- Every isometry of hyperbolic space carries horoballs to horoballs. -/
theorem exists_image_horoball (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g : SL(2, ℂ)) :
    ∃ g', γ '' horoball g = horoball g' := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection γ
  · exact ⟨A * g, moebius_image_horoball A g⟩
  · obtain ⟨g', hg'⟩ := exists_reflection_image_horoball g
    refine ⟨A * g', ?_⟩
    rw [IsometryEquiv.coe_mul, image_comp, hg', moebius_image_horoball]

end Hyperbolic

end
