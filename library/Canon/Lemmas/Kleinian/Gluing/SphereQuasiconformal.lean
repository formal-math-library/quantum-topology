/-
Quasiconformal homeomorphisms of the sphere.
-/
import Canon.Lemmas.Kleinian.Gluing.ReversingQuasiconformal
import Canon.Lemmas.Kleinian.Teichmueller.QuasidiscExistence

/-!
# Quasiconformal homeomorphisms of the sphere

A homeomorphism of the sphere is quasiconformal when it is a Möbius transformation after a
normalised quasiconformal map of the plane.  These homeomorphisms form a group which contains the
Möbius transformations and is stable under conjugation by the reflection, and one that fixes `0`,
`1` and `∞` is a normalised quasiconformal map.

## Main definitions

* `Kleinian.Gluing.IsSphereQuasiconformal`: the notion.

## Main results

* `Kleinian.Gluing.IsSphereQuasiconformal.trans`, `symm`, `conj_conj`: closure properties.
* `Kleinian.Gluing.IsSphereQuasiconformal.exists_isNormalisedQC`: the normalised ones.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere)

noncomputable section

namespace Kleinian.Gluing

/-- A Möbius transformation after a normalised quasiconformal map. -/
def IsSphereQuasiconformal (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop :=
  ∃ (k : ℝ) (F : ℂ ≃ₜ ℂ) (A : SL(2, ℂ)), 0 ≤ k ∧ k < 1 ∧ IsNormalisedQC k F ∧
    ∀ x, Φ x = moebiusAtInfinity A (F.onePointCongr x)

/-- The composite of the maps on the sphere. -/
theorem onePointCongr_trans (F G : ℂ ≃ₜ ℂ) (x : OnePoint ℂ) :
    (F.trans G).onePointCongr x = G.onePointCongr (F.onePointCongr x) := by
  induction x using OnePoint.rec <;> rfl

/-- A Möbius transformation is quasiconformal. -/
theorem isSphereQuasiconformal_moebiusHomeomorph (A : SL(2, ℂ)) :
    IsSphereQuasiconformal (moebiusHomeomorph A) :=
  ⟨0, Homeomorph.refl ℂ, A, le_rfl, zero_lt_one, isNormalisedQC_refl, fun x => by
    induction x using OnePoint.rec <;> rfl⟩

/-- A normalised quasiconformal map is quasiconformal on the sphere. -/
theorem isSphereQuasiconformal_onePointCongr {k : ℝ} {F : ℂ ≃ₜ ℂ} (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hF : IsNormalisedQC k F) : IsSphereQuasiconformal F.onePointCongr :=
  ⟨k, F, 1, h₀, h₁, hF, fun x => by simp [moebiusAtInfinity_one]⟩

namespace IsSphereQuasiconformal

variable {Φ Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- The composite is quasiconformal. -/
theorem trans (hΦ : IsSphereQuasiconformal Φ) (hΨ : IsSphereQuasiconformal Ψ) :
    IsSphereQuasiconformal (Φ.trans Ψ) := by
  obtain ⟨k, F, A, h₀, h₁, hF, hA⟩ := hΦ
  obtain ⟨k', G, B, h₀', h₁', hG, hB⟩ := hΨ
  obtain ⟨G', M, hG', hM⟩ := exists_isNormalisedQC_moebius h₀' h₁' hG A⁻¹
  obtain ⟨hK₀, hK₁⟩ := composedBound_nonneg_lt_one h₀ h₁ h₀' h₁'
  refine ⟨_, F.trans G', B * M⁻¹, hK₀, hK₁, hF.trans hG' h₀ h₁ h₀' h₁', fun x => ?_⟩
  have e := hM (moebiusAtInfinity A (F.onePointCongr x))
  rw [moebiusAtInfinity_inv_apply] at e
  rw [Homeomorph.trans_apply, hB, hA, onePointCongr_trans, e, moebiusAtInfinity_mul,
    moebiusAtInfinity_inv_apply]

/-- The inverse is quasiconformal. -/
theorem symm (hΦ : IsSphereQuasiconformal Φ) : IsSphereQuasiconformal Φ.symm := by
  obtain ⟨k, F, A, h₀, h₁, hF, hA⟩ := hΦ
  have e : Φ.symm = (moebiusHomeomorph A⁻¹).trans F.symm.onePointCongr := by
    refine Homeomorph.ext fun x => Φ.injective ?_
    rw [Homeomorph.apply_symm_apply, hA, Homeomorph.trans_apply]
    induction h : moebiusHomeomorph A⁻¹ x using OnePoint.rec with
    | infty =>
      rw [show F.onePointCongr (F.symm.onePointCongr ∞) = ∞ from rfl, ← h,
        moebiusHomeomorph_apply, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
    | coe z =>
      rw [onePointCongr_coe, onePointCongr_coe, F.apply_symm_apply, ← h, moebiusHomeomorph_apply,
        ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  rw [e]
  exact (isSphereQuasiconformal_moebiusHomeomorph _).trans
    (isSphereQuasiconformal_onePointCongr h₀ h₁ (hF.symm h₀ h₁))

/-- Conjugation by the reflection keeps the notion. -/
theorem conj_conj (hΦ : IsSphereQuasiconformal Φ) :
    IsSphereQuasiconformal ((conjSphere.trans Φ).trans conjSphere) := by
  obtain ⟨k, F, A, h₀, h₁, hF, hA⟩ := hΦ
  refine ⟨k, _, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A, h₀, h₁,
    isNormalisedQC_conj_conj hF, fun x => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hA, conjSphere_moebiusAtInfinity_map]
  congr 1
  induction x using OnePoint.rec <;> rfl

/-- One that fixes `0`, `1` and `∞` is normalised quasiconformal. -/
theorem exists_isNormalisedQC (hΦ : IsSphereQuasiconformal Φ)
    (h0 : Φ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (h1 : Φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ)) (hi : Φ ∞ = ∞) :
    ∃ (k : ℝ) (F : ℂ ≃ₜ ℂ), 0 ≤ k ∧ k < 1 ∧ IsNormalisedQC k F ∧ Φ = F.onePointCongr := by
  obtain ⟨k, F, A, h₀, h₁, hF, hA⟩ := hΦ
  rw [hA, onePointCongr_coe, hF.map_zero] at h0
  rw [hA, onePointCongr_coe, hF.map_one] at h1
  rw [hA, show F.onePointCongr ∞ = ∞ from rfl] at hi
  refine ⟨k, F, h₀, h₁, hF, Homeomorph.ext fun x => ?_⟩
  rw [hA]
  rcases eq_or_eq_neg_one_of_fixed h0 h1 hi with rfl | rfl
  · rw [moebiusAtInfinity_one]
  · rw [← sphereMap_moebius, moebius_neg_one, sphereMap_one]

end IsSphereQuasiconformal

end Kleinian.Gluing
