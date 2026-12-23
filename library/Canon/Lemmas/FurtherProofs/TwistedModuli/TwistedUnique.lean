/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatHoms

/-!
# The bundle of a representation

Two matrices that glue the bundle of a representation are equivalent.

## Main results

* `TwistedModuli.IsTwistedFlat.isEquivalent`
-/

noncomputable section

open Matrix UpperHalfPlane FlatConnection UnitaryBundles
open ClassicalLanglands.Picard (TwoChartCurve)
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open scoped MatrixGroups

namespace TwistedModuli

variable {g n : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {j : RelatorGroup g →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
  {ρ₀ ρ : centralHolonomyVariety g _ ζ}

/-- The automorphisms with determinant one, in a frame. -/
theorem IsScalarFrame.exists_eq_conj_of_det_eq_one {D : Set ℍ} {e : {z // z ∉ D} → GL (Fin n) ℂ}
    {E : Type} [CommRing E] [Algebra ℂ E] {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ}
    (he : IsScalarFrame j ρ₀ e) (hv : IsChart j D v) {f : {z // z ∉ D} → Matrix (Fin n) (Fin n) ℂ}
    (h : IsFlatHom j ρ₀ ρ₀ f) (hf : ∀ z, (f z).det = 1) :
    ∃ X : GL (Fin n) E, ∀ z, f z = (e z).1 * X.1.map (v z) * (e z)⁻¹.1 := by
  obtain ⟨X, hX⟩ := he.exists_eq_conj hv h
  have h1 : X.det = 1 := hv.eq_of_forall fun z => by
    have h2 := hf z
    rw [hX, det_mul, det_mul, mul_right_comm, ← det_mul, Units.mul_inv, det_one, one_mul] at h2
    rw [map_one, ← h2]
    exact (v z).map_det X
  exact ⟨GeneralLinearGroup.mk'' X (h1 ▸ isUnit_one), hX⟩

/-- **The matrices that glue the bundle of a representation** are equivalent. -/
theorem IsTwistedFlat.isEquivalent {e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ}
    {e₁ : {z // z ∉ U.D₁} → GL (Fin n) ℂ} {G : GL (Fin n) C.A} (he : IsProjectiveFrame U ρ₀ e₀ e₁ G)
    {M M' : Matrix (Fin n) (Fin n) C.A} (h : IsTwistedFlat U ρ₀ e₀ G ρ M)
    (h' : IsTwistedFlat U ρ₀ e₀ G ρ M') : IsEquivalent M M' := by
  obtain ⟨h₀, h₁, hf₀, hf₁, hd₀, hd₁, hM⟩ := h
  obtain ⟨h₀', h₁', hf₀', hf₁', hd₀', hd₁', hM'⟩ := h'
  have hu₀ (z) : IsUnit (h₀ z).det := hd₀ z ▸ isUnit_one
  have hu₁ (z) : IsUnit (h₁ z).det := hd₁ z ▸ isUnit_one
  obtain ⟨X₀, hX₀⟩ := he.isScalarFrame₀.exists_eq_conj_of_det_eq_one U.isChart₀
    ((hf₀.inv hd₀).mul hf₀') fun z => by
      rw [det_mul, det_nonsing_inv, hd₀, hd₀', Ring.inverse_one, one_mul]
  obtain ⟨X₁, hX₁⟩ := he.isScalarFrame₁.exists_eq_conj_of_det_eq_one U.isChart₁
    ((hf₁.inv hd₁).mul hf₁') fun z => by
      rw [det_mul, det_nonsing_inv, hd₁, hd₁', Ring.inverse_one, one_mul]
  have hX₀' (z) : h₀' z = h₀ z * ((e₀ z).1 * X₀.1.map (U.v₀ z) * (e₀ z)⁻¹.1) := by
    rw [← hX₀, mul_nonsing_inv_cancel_left _ _ (hu₀ z)]
  have hX₁' (z) : h₁' z = h₁ z * ((e₁ z).1 * X₁.1.map (U.v₁ z) * (e₁ z)⁻¹.1) := by
    rw [← hX₁, mul_nonsing_inv_cancel_left _ _ (hu₁ z)]
  refine ⟨X₀, X₁, Matrix.ext fun a b => U.isChart.eq_of_forall fun z => ?_⟩
  obtain ⟨r, hr⟩ := he.eq_smul z
  have h1 := hX₁' ⟨z, fun h => z.2 (.inr h)⟩
  rw [hM, hM', hX₀', conj_eq_of_eq_smul (b := e₀ _ * G.map (U.v z).toRingHom) hr] at h1
  set Γ := GeneralLinearGroup.map (U.v z).toRingHom G
  have hΓ : G⁻¹.1.map (U.v z) = Γ⁻¹.1 :=
    congrArg Units.val (map_inv (GeneralLinearGroup.map (U.v z).toRingHom) G)
  have h2 := (isUnit_iff_isUnit_det _).2 (hu₀ ⟨z, fun h => z.2 (.inl h)⟩)
  simp only [Matrix.map_mul, hΓ, _root_.mul_inv_rev, Units.val_mul, mul_assoc,
    Units.inv_mul_cancel_left, h2.mul_right_inj, Units.mul_right_inj] at h1
  simp only [← mul_assoc, Units.mul_left_inj] at h1
  simpa only [mul_apply, map_sum, map_mul, map_apply, U.apply_i₀, U.apply_i₁] using
    congrFun (congrFun h1.symm a) b

end TwistedModuli
