/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorDivision

/-!
# The flat members of a family of tensor products

The tensor products of the extensions of a line bundle by a trivial bundle with a fixed flat bundle
are a family of bundles with trivial determinant.  A member is flat exactly if the extension is.

## Main results

* `TwistedModuli.IsProjectiveFrame.exists_family`
-/

noncomputable section

open Matrix UpperHalfPlane HopfAlgebra FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open HopfAlgebra.SpecialLinearFunctions UnitaryBundles TensorProduct
open FurtherProofs.LaszloSection
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups Kronecker

namespace TwistedModuli

variable {g m N r L : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ζ : Subgroup.center (specialUnitaryGroup (Fin (m + 1)) ℂ)}
  {ζ' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {ρ₀ : centralHolonomyVariety g _ ζ}
  {e₀ : {z // z ∉ U.D₀} → GL (Fin (m + 1)) ℂ} {e₁ : {z // z ∉ U.D₁} → GL (Fin (m + 1)) ℂ}
  {G : GL (Fin (m + 1)) C.A}

/-- **The tensor products** of a family of extensions with the bundle of `σ` form a family of
bundles with trivial determinant.  Its flat members are those of the flat extensions, and isomorphic
extensions have isomorphic members. -/
theorem IsProjectiveFrame.exists_family [NeZero L] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (he : IsProjectiveFrame U ρ₀ e₀ e₁ G) (w : Fin N → C.A) (σ : centralHolonomyVariety g _ ζ')
    (e : Fin (m + 1) × Fin r ≃ Fin L) (hz : kroneckerHom e (ζ, ζ') = specialUnitaryCentre L 0) :
    ∃ T : TwoChartTorsor (SpecialLinearFunctions ℂ L) C (MvPolynomial (Fin m × Fin N) ℂ),
      (∀ v ρ, IsTwistedFlat U ρ₀ e₀ G ρ (familyMatrix G.1.det w v) →
        U.IsFlatAt (unitaryPoint L) (surfaceHom (combine hz σ ρ)) T (MvPolynomial.aeval v)) ∧
      (∀ v (τ : centralHolonomyVariety g _ (specialUnitaryCentre L 0)),
        U.IsFlatAt (unitaryPoint L) (surfaceHom τ) T (MvPolynomial.aeval v) →
          ∃ ρ, IsTwistedFlat U ρ₀ e₀ G ρ (familyMatrix G.1.det w v) ∧
            (Quotient.mk'' τ : SpecialUnitaryModuli g L 0) = Quotient.mk'' (combine hz σ ρ)) ∧
      ∀ v v', IsEquivalent (familyMatrix G.1.det w v) (familyMatrix G.1.det w v') →
        ∃ T₀ : TwoChartTorsor (SpecialLinearFunctions ℂ L) C ℂ,
          Nonempty (TwoChartTorsor.Hom (MvPolynomial.aeval v : _ →ₐ[ℂ] ℂ) T T₀) ∧
            Nonempty (TwoChartTorsor.Hom (MvPolynomial.aeval v' : _ →ₐ[ℂ] ℂ) T T₀) := by
  obtain ⟨τ₁, hτ₁⟩ := surjective_surfaceHom (g := g) (n := L) 1
  have hM v : (familyMatrix G.1.det w v : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A).det = G.1.det :=
    det_extensionMatrix _ _
  have hD {D : Set ℍ} {A : Type} [CommRing A] [Algebra ℂ A] {v : {z // z ∉ D} → A →ₐ[ℂ] ℂ}
      (hv : IsChart (mirrorHom h) D v) : ∃ α : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ,
        IsFlatHom (mirrorHom h) (combine hz σ ρ₀) τ₁ α ∧ ∀ z, (α z).det = 1 := by
    obtain ⟨S, -, ⟨q, hq⟩, hS⟩ := hv.exists_finite
    obtain ⟨f, hf, df⟩ := exists_isFlatHom_trivial (τ := combine hz σ ρ₀) hg hh
      ⟨q, (hS q).2 ⟨1, by simpa using hq⟩⟩ hv.smul_mem_iff hτ₁
    exact ⟨_, hf.inv df, fun z => by rw [det_nonsing_inv, df, Ring.inverse_one]⟩
  obtain ⟨α₀, h₀, d₀⟩ := hD U.isChart₀
  obtain ⟨α₁, h₁, d₁⟩ := hD U.isChart₁
  obtain ⟨T, γ, hγ, hQ⟩ := he.isScalarFrame₀.exists_isGluedBy (G := G) w hτ₁ h₀ h₁ d₀ d₁
  refine ⟨T, fun v ρ hρ => hρ.isFlatAt hτ₁ h₀ h₁ d₀ d₁ hγ (hQ v), fun v τ hτ => ?_,
    fun v v' hv => hv.exists_hom (hM v) (hM v') he hτ₁ h₀ h₁ d₀ d₁ hγ (hQ v) (hQ v')⟩
  obtain ⟨m₀, m₁, k₀, k₁, δ₀, δ₁, hm⟩ := (isFlatAt_iff_exists_isFlatHom hτ₁ hγ).1 hτ
  refine exists_isTwistedFlat (isProperCocompact_mirrorHom hg hh) (hM v) ((k₀.inv δ₀).mul h₀)
    (fun z => ?_) ((k₁.inv δ₁).mul h₁) (fun z => ?_) fun z => ?_
  · rw [det_mul, det_nonsing_inv, δ₀, d₀, Ring.inverse_one, one_mul]
  · rw [det_mul, det_nonsing_inv, δ₁, d₁, Ring.inverse_one, one_mul]
  · rw [mul_assoc, ← hQ, ← mul_assoc]
    refine congrArg (· * _) (inv_eq_left_inv ?_)
    rw [mul_assoc, ← hm, nonsing_inv_mul _ (δ₀ _ ▸ isUnit_one)]

end TwistedModuli
