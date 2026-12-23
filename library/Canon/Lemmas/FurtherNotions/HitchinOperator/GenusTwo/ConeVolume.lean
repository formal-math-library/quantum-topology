/-
The derivative of the density of homogeneous coordinates in the complex structure.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeOperator

/-!
# The density of homogeneous coordinates for varying complex structures

The imaginary part of the Levi form of the norm is the symplectic form of the cone over the moduli
space, which does not depend on the complex structure.  So the density changes by the Jacobian
determinants of the maps between the homogeneous coordinates.

## Main results

* `FurtherNotions.HitchinOperator.im_dotProduct_levi_coneNorm`: the symplectic form of the cone.
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Disproofs
open scoped Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ V)
  (hm : moduliDim g n + 2 = 2 * m)
include hF hy hm

/-- The derivatives of the coordinates along a vector and along its horizontal part. -/
theorem exists_rawDeriv_eq_add_horizontal (p : IrrTotal Q)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    ∃ v₁ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)), Q.θ p v₁ = 0 ∧ Q.dproj p v₁ = Q.dproj p v ∧
      rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v =
        (-(Q.θ p v * Complex.I)) • Z y p.1 + rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
          (fun p : IrrTotal Q => Z y p.1) p v₁ := by
  obtain ⟨v₁, h1, h2⟩ := exists_eq_smul_add_horizontal hF hy hm p (rawDeriv (𝓡 (moduliDim g n + 1))
    𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p v)
  rw [hF.frameCovector_dotProduct_rawDeriv hy hm p v] at h2
  refine ⟨v₁, h1, ?_, h2⟩
  have h3 := hF.dproj_eq_zero y hy p (v - v₁) (-(Q.θ p v * Complex.I))
    ((map_sub _ _ _).trans (sub_eq_iff_eq_add.2 h2))
  obtain ⟨D, -, hD⟩ := exists_dprojL Q p
  rw [hD, map_sub, ← hD, ← hD, sub_eq_zero] at h3
  exact h3.symm

/-- **The symplectic form of the cone** does not depend on the complex structure. -/
theorem im_dotProduct_levi_coneNorm (p : IrrTotal Q) (t t' : ℝ)
    (v v' : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    ((t • Z y p.1 + rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p v) ⬝ᵥ levi (coneNorm Z y) (Z y p.1) *ᵥ
        star (t' • Z y p.1 + rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
          (fun p : IrrTotal Q => Z y p.1) p v')).im = t * Q.θ p v' - Q.θ p v * t' +
      Q.curvatureForm (Q.projIrr p) (Q.dproj p v') (Q.dproj p v) / 2 := by
  obtain ⟨w, hw, hπ, hwv⟩ := exists_rawDeriv_eq_add_horizontal hF hy hm p v
  obtain ⟨w', hw', hπ', hwv'⟩ := exists_rawDeriv_eq_add_horizontal hF hy hm p v'
  obtain ⟨u, hu⟩ := (bijective_dproj_θ Q p).2
    (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) (Q.projIrr p) (Q.dproj p w'), 0)
  have hβ := hF.isFrameCovector_formDbar hy hm (Prod.ext_iff.1 hu).1
  have h1 := levi_coneNorm_rawDeriv hF hy hm hw' hβ
  set β := formDbar Q.θ (fun p : IrrTotal Q => Z y p.1) p w' u
  have h2 : β ⬝ᵥ rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
      (fun p : IrrTotal Q => Z y p.1) p w = _ := hβ.apply_mfderiv w
  have h3 := hF.frameCovector_dotProduct_rawDeriv hy hm p w
  rw [hw, Complex.ofReal_zero, zero_mul, neg_zero] at h3
  rw [hπ, hπ'] at h2
  have h4 : ∀ (t : ℝ) (a : ℂ) (ξ : Fin m → ℂ), t • Z y p.1 + (a • Z y p.1 + ξ) =
      (t + a : ℂ) • Z y p.1 + ξ := fun t a ξ => by
    rw [← add_assoc, add_smul, Complex.coe_smul]
  rw [hwv, hwv', h4, h4, star_add, star_smul, mulVec_add, mulVec_smul, levi_coneNorm_self hF hy hm,
    h1, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [smul_dotProduct, dotProduct_smul]
  rw [dotProduct_comm (Z y p.1), dotProduct_comm (Z y p.1), dotProduct_comm _ (frameCovector Z y p),
    dotProduct_comm _ β, hF.frameCovector_dotProduct_self hy hm, hβ.apply_self, h2, h3]
  simp
  ring

end FurtherNotions.HitchinOperator

end
