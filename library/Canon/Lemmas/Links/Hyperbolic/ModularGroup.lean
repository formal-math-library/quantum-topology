/-
The modular group as a group of isometries of the upper half-space model of dimension two.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Published.Hyperbolic.FixedAtInfinity
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous

/-!
# The modular group in the upper half-space model

The group `SL(2, ℤ)` acts on the upper half-plane by isometries. Through the isometry with the upper
half-space model of dimension two this is a discrete group of isometries of that model.
-/

noncomputable section

open Hyperbolic Set
open scoped MatrixGroups UpperHalfPlane

namespace Published.Hyperbolic

/-- The isometry of the upper half-space model of dimension two that belongs to a matrix of
`SL(2, ℤ)`. -/
def modularIsometry : SL(2, ℤ) →* (HalfSpaceModel 1 ≃ᵢ HalfSpaceModel 1) where
  toFun g := upperHalfPlaneIsometryEquiv.symm.trans
    ((IsometryEquiv.constSMul (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g)).trans
      upperHalfPlaneIsometryEquiv)
  map_one' := IsometryEquiv.ext fun x => by
    simp
  map_mul' g h := IsometryEquiv.ext fun x => by
    simp [mul_smul]

/-- The isometry of a matrix is its action on the upper half-plane. -/
theorem modularIsometry_apply (g : SL(2, ℤ)) (z : ℍ) :
    modularIsometry g (upperHalfPlaneIsometryEquiv z) = upperHalfPlaneIsometryEquiv (g • z) := by
  have h : Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g • z = g • z :=
    UpperHalfPlane.ext (by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp)
  change upperHalfPlaneIsometryEquiv (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g •
    upperHalfPlaneIsometryEquiv.symm (upperHalfPlaneIsometryEquiv z)) = _
  rw [upperHalfPlaneIsometryEquiv.symm_apply_apply, h]

/-- The modular group acts properly discontinuously. -/
theorem properlyDiscontinuousSMul_modularIsometry :
    ProperlyDiscontinuousSMul modularIsometry.range (HalfSpaceModel 1) := by
  let e := upperHalfPlaneIsometryEquiv
  rw [Subgroup.properlyDiscontinuousSMul_iff]
  intro K L hK hL
  have h1 := Subgroup.properlyDiscontinuousSMul_iff 𝒮ℒ |>.1 properlyDiscontinuousSL2ZRange
    (e.toHomeomorph.isCompact_preimage.2 hK) (e.toHomeomorph.isCompact_preimage.2 hL)
  have h2 := h1.preimage (Matrix.SpecialLinearGroup.mapGL_injective (R := ℤ) (S := ℝ)).injOn
  refine (h2.image modularIsometry).subset ?_
  rintro _ ⟨⟨g, rfl⟩, y, ⟨x, hx, rfl⟩, hy⟩
  refine mem_image_of_mem _ ⟨⟨g, rfl⟩, g • e.symm x, ⟨e.symm x, ?_, rfl⟩, ?_⟩
  · simpa using hx
  · have h3 := modularIsometry_apply g (e.symm x)
    rw [e.apply_symm_apply] at h3
    exact (congrArg (· ∈ L) h3).mp hy

/-- The height of the image of a point under a modular transformation with the lower row
`(c, d)`. -/
theorem height_modularIsometry (g : SL(2, ℤ)) (z : ℍ) :
    (modularIsometry g (upperHalfPlaneIsometryEquiv z)).height =
      z.im / ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  have h : Complex.normSq (UpperHalfPlane.denom g z) =
      (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp
    ring
  rw [modularIsometry_apply, ← h, ← ModularGroup.im_smul_eq_div_normSq]
  rfl

/-- The powers of the matrix `T` are the translations by integers. -/
theorem modularIsometry_T_zpow (k : ℤ) : modularIsometry (ModularGroup.T ^ k) =
    similarity 1 one_pos (.refl ℝ _) (WithLp.toLp 2 ![(k : ℝ)]) := by
  refine IsometryEquiv.ext fun x => ?_
  obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
  rw [modularIsometry_apply]
  refine ext_point ?_ ?_
  · rw [base_similarity, one_smul]
    ext i
    fin_cases i
    exact ModularGroup.re_T_zpow_smul z k
  · rw [height_similarity, one_mul]
    exact ModularGroup.im_T_zpow_smul z k

/-- The translations of the modular group act cocompactly on each horizontal line. -/
theorem exists_isCompact_modularIsometry_height {t : ℝ} (ht : 0 < t) :
    ∃ K, IsCompact K ∧ ∀ x : HalfSpaceModel 1, x.height = t →
      ∃ γ ∈ stabilizerAtInfinity modularIsometry.range OnePoint.infty, γ x ∈ K := by
  have hc : Continuous fun a : EuclideanSpace ℝ (Fin 1) => point a t ht :=
    Continuous.subtype_mk (by unfold vector; fun_prop) _
  refine ⟨_, (isCompact_closedBall 0 (1 / 2)).image hc, fun x hx => ?_⟩
  refine ⟨modularIsometry (ModularGroup.T ^ (-round (base x 0))), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · change boundaryMap _ _ = _
    rw [modularIsometry_T_zpow, boundaryMap_similarity_infty]
  · rw [modularIsometry_T_zpow]
    refine ⟨base x + WithLp.toLp 2 ![((-round (base x 0) : ℤ) : ℝ)], ?_, ext_point ?_ ?_⟩
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
      simpa [← sub_eq_add_neg] using abs_sub_round (base x 0)
    · rw [base_point, base_similarity, one_smul]
      rfl
    · rw [height_point, height_similarity, one_mul, hx]

/-- Each point of the hyperbolic plane can be moved by the modular group to a compact set or to a
point above a given height. -/
theorem exists_isCompact_modularIsometry_cover (t : ℝ) :
    ∃ K, IsCompact K ∧ ∀ x : HalfSpaceModel 1, ∃ γ ∈ modularIsometry.range,
      γ x ∈ K ∨ t < (γ x).height := by
  refine ⟨upperHalfPlaneIsometryEquiv '' ModularGroup.truncatedFundamentalDomain t,
    (ModularGroup.isCompact_truncatedFundamentalDomain t).image
      upperHalfPlaneIsometryEquiv.continuous, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := upperHalfPlaneIsometryEquiv.surjective x
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨modularIsometry g, ⟨g, rfl⟩, ?_⟩
  rw [modularIsometry_apply]
  exact (le_or_gt (g • z).im t).imp (fun h => ⟨g • z, ⟨hg, h⟩, rfl⟩) id

end Published.Hyperbolic

end
