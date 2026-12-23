/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.ShearIsotopy
import Canon.Lemmas.Homfly.FramedSkein.SlopePowerSums
import Canon.Lemmas.Homfly.FramedSkein.Spanning.Decoration

/-!
# Decorations along slopes and the two flips of the solid torus

The decoration along a slope depends on the first column of the matrix only.  The flips of the
thickened annulus reverse the core; one goes with the negative of a slope, the other with the
action of `-1` on the boundary.

## Main definitions

* `Homfly.Cables.flipAcross`, `Homfly.Cables.flipUp`: the flips.

## Main results

* `Homfly.TorusAlgebra.decorate_congr`: only the first column counts.
* `Homfly.TorusAlgebra.decorate_neg`: the negative of a slope is a flip.
* `Homfly.TorusAlgebra.mappingClassMap_decorate`: the mapping classes move the slopes.
-/

open Skein Function Matrix
open scoped Manifold ContDiff

noncomputable section

namespace Homfly

namespace Cables

/-- The half turn of the solid torus which reverses the core and the annulus across. -/
def flipAcross (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1⁻¹, -q.1.2), q.2)

/-- The half turn of the solid torus which reverses the core and the height. -/
def flipUp (q : (Circle × ℝ) × ℝ) : (Circle × ℝ) × ℝ :=
  ((q.1.1⁻¹, q.1.2), -q.2)

/-- A map which is linear of positive determinant in the angle coordinates keeps orientation. -/
theorem preserves_of_comp_solidCover {j : (Circle × ℝ) × ℝ → (Circle × ℝ) × ℝ}
    (hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ j)
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (hL : 0 < LinearMap.det L)
    (h : ∀ q, j (Lens.solidCover (2 * Real.pi) q) = Lens.solidCover (2 * Real.pi) (L q)) :
    (thickenedOrientation annulusOrientation).Preserves
      (thickenedOrientation annulusOrientation) j := by
  intro p
  obtain ⟨q, rfl⟩ := (Lens.hasSmoothSections_solidCover Real.two_pi_pos.ne').surjective p
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (Lens.preserves_solidCover Real.two_pi_pos q) ?_ (hj.mdifferentiableAt (by simp))
    ((Lens.contMDiff_solidCover _).mdifferentiableAt (by simp))
  rw [show j ∘ Lens.solidCover (2 * Real.pi) =
    Lens.solidCover (2 * Real.pi) ∘ LinearMap.toContinuousLinearMap L from funext h]
  exact Manifold.Orientation.PreservesAt.comp (Lens.preserves_solidCover Real.two_pi_pos _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [(LinearMap.toContinuousLinearMap L).fderiv]; exact hL))
    ((Lens.contMDiff_solidCover _).mdifferentiableAt (by simp))
    (((LinearMap.toContinuousLinearMap L).contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))

/-- The linear map of the signs `c₀, c₁, c₂`. -/
def signs (c : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[c 0 * q 0, c 1 * q 1, c 2 * q 2]
  map_add' q q' := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r q := by ext i; fin_cases i <;> simp <;> ring

/-- The determinant of the signs. -/
theorem det_signs (c : Fin 3 → ℝ) : LinearMap.det (signs c) = c 0 * c 1 * c 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, signs]

/-- The first flip is smooth. -/
theorem contMDiff_flipAcross : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ flipAcross :=
  ((((contMDiff_inv (𝓡 1) ∞).comp (contMDiff_fst.comp contMDiff_fst))).prodMk
    (contMDiff_snd.comp contMDiff_fst).neg).prodMk contMDiff_snd

/-- The first flip is an embedding. -/
theorem injective_flipAcross : Injective flipAcross :=
  Involutive.injective fun q => by simp [flipAcross]

/-- The first flip keeps orientation. -/
theorem preserves_flipAcross : (thickenedOrientation annulusOrientation).Preserves
    (thickenedOrientation annulusOrientation) flipAcross :=
  preserves_of_comp_solidCover contMDiff_flipAcross (signs ![-1, -1, 1]) (by simp [det_signs])
    fun q => by simp [flipAcross, signs, Lens.solidCover_apply, Circle.exp_neg]

/-- The second flip is smooth. -/
theorem contMDiff_flipUp : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ flipUp :=
  ((((contMDiff_inv (𝓡 1) ∞).comp (contMDiff_fst.comp contMDiff_fst))).prodMk
    (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd.neg

/-- The second flip is an embedding. -/
theorem injective_flipUp : Injective flipUp :=
  Involutive.injective fun q => by simp [flipUp]

/-- The second flip keeps orientation. -/
theorem preserves_flipUp : (thickenedOrientation annulusOrientation).Preserves
    (thickenedOrientation annulusOrientation) flipUp :=
  preserves_of_comp_solidCover contMDiff_flipUp (signs ![-1, 1, -1]) (by simp [det_signs])
    fun q => by simp [flipUp, signs, Lens.solidCover_apply, Circle.exp_neg]

end Cables

namespace TorusAlgebra

open TorusPlacement Cables

variable {R : Type*} [CommRing R] {a z δ : R}

/-- The decoration along a slope depends on the first column only. -/
theorem decorate_congr {γ γ' : SpecialLinearGroup (Fin 2) ℤ} (h₀ : γ' 0 0 = γ 0 0)
    (h₁ : γ' 1 0 = γ 1 0) : decorate a z δ γ' = decorate a z δ γ :=
  FramedSkein.hom_ext fun n b hb => by
    rw [decorate_mk_bands, decorate_mk_bands]
    exact (FramedSkein.mk_congr _ a z δ (mk_slopeEmbedding_eq h₀ h₁ hb)).symm

/-- The negative of a slope is the flipped decoration. -/
theorem decorate_neg (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ (-γ) x = decorate a z δ γ (FramedSkein.map a z δ contMDiff_flipAcross
      injective_flipAcross preserves_flipAcross x) := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext (g := (decorate a z δ γ).comp
    (FramedSkein.map a z δ contMDiff_flipAcross injective_flipAcross preserves_flipAcross))
    fun n b hb => ?_) x
  rw [LinearMap.comp_apply, FramedSkein.map_mk, decorate_mk_bands, decorate_mk_bands]
  congr 1
  funext i p
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (b i p).1.1
  rw [show b i p = ((Circle.exp θ, (b i p).1.2), (b i p).2) by rw [hθ]]
  simp only [slopeEmbedding_neg, flipAcross, Circle.exp_neg]

/-- The mapping classes move the slopes of decorations. -/
theorem mappingClassMap_decorate (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    mappingClassMap a z δ γ (decorate a z δ γ' x) = decorate a z δ (γ * γ') x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (f := (mappingClassMap a z δ γ).comp (decorate a z δ γ')) fun n b hb => ?_) x
  rw [LinearMap.comp_apply, decorate_mk_bands, decorate_mk_bands, map_thickMatrix_mk]
  congr 1
  funext i p
  exact (thickMatrix_product γ γ' _).symm

/-- A multiple of a primitive vector determines the factor and the vector. -/
theorem eq_of_mul_col_eq {γ γ' : SpecialLinearGroup (Fin 2) ℤ} {k k' : ℕ} (hk : 0 < k)
    (h₀ : (k' : ℤ) * γ' 0 0 = k * γ 0 0) (h₁ : (k' : ℤ) * γ' 1 0 = k * γ 1 0) :
    k' = k ∧ γ' 0 0 = γ 0 0 ∧ γ' 1 0 = γ 1 0 := by
  have hd : ∀ g : SpecialLinearGroup (Fin 2) ℤ, Int.gcd (g 0 0) (g 1 0) = 1 := fun g =>
    Int.isCoprime_iff_gcd_eq_one.1 (g.isCoprime_col 0)
  have h := congrArg₂ Int.gcd h₀ h₁
  rw [Int.gcd_mul_left, Int.gcd_mul_left, hd, hd, Int.natAbs_natCast, Int.natAbs_natCast, mul_one,
    mul_one] at h
  subst h
  have hk' : (k' : ℤ) ≠ 0 := by omega
  exact ⟨rfl, mul_left_cancel₀ hk' h₀, mul_left_cancel₀ hk' h₁⟩

end TorusAlgebra

end Homfly
