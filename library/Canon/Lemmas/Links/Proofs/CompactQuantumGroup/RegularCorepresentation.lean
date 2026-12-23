import Canon.Lemmas.Links.CompactQuantumGroup.RegularCoefficient
import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.Convolution
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularPairing
import Canon.StandardForms.CompactQuantumGroup.Haar.Proofs

/-!
# The regular corepresentation of a compact quantum group, defined twice

`StandardForms.CompactQuantumGroup` and `Published.CompactQuantumGroup` both define the GNS maps of
the Haar state and the coefficients of the regular corepresentation on their Hilbert space.

`StandardForms.CompactQuantumGroup.IsRegularGNS` is stated for a state that is invariant on the left
only. On a compact quantum group such a state is the Haar state, and the two notions of GNS map
agree. The coefficients are the same wherever they are defined.

## Main results

* `Published.Links.RegularCorepresentation.isRegularGNS_iff`: the GNS maps of a compact quantum
  group are the same.
* `Published.Links.RegularCorepresentation.isHaarGNSMap_iff_isRegularGNS`: for any comultiplication
  the notions differ only in whether there is a Haar state at all. An example where there is none is
  in `exists_isRegularGNS_and_not_isHaarGNSMap`.
* `Published.Links.RegularCorepresentation.regCoeff_eq`: the coefficients agree.
-/

open CStarAlgebra CStarMinTensor CompactMatrixQuantumGroup
open StandardForms.CompactQuantumGroup (IsRegularGNS IsCompactQuantumGroup regCoeff
  regCoeff_apply rowPairing rowPairing_tmul)
open scoped ComplexOrder InnerProductSpace

universe u

namespace Published.Links.RegularCorepresentation

open Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A} {Λ : A →L[ℂ] H}

/-- The slice maps of a Haar state are those of the state as a bounded functional, so the state is
invariant on both sides. -/
theorem invariant_of_isHaarState (hh : IsHaarState Δ h.toLinearMap) :
    (∀ a, QuantumHaar.rightConv Δ h a = h a • 1) ∧ ∀ a, QuantumHaar.leftConv Δ h a = h a • 1 := by
  obtain ⟨hst, L, R, hL, hR, hinv⟩ := hh
  obtain rfl : L = rightSlice h := clm_ext fun a b => (hL a b).trans (rightSlice_tmul hst a b).symm
  obtain rfl : R = leftSlice h := clm_ext fun a b => (hR a b).trans (leftSlice_tmul hst a b).symm
  exact ⟨fun a => (hinv a).1, fun a => (hinv a).2⟩

/-- The slices `rowPairing` by a vector `ξ` are those by the functional `⟪ξ, Λ ·⟫`. -/
theorem rowPairing_eq (hG : IsRegularGNS Δ h Λ) (ξ : H) :
    rowPairing h Λ ξ = sliceLeft ((innerSL ℂ ξ).comp Λ) :=
  clm_ext fun a b => by
    rw [rowPairing_tmul hG, sliceLeft_tmul]
    rfl

variable [CompleteSpace H]

/-- For any comultiplication, the GNS maps `Published.CompactQuantumGroup.IsHaarGNSMap` of the Haar
state are the maps `StandardForms.CompactQuantumGroup.IsRegularGNS`, provided that there is a Haar
state. -/
theorem isHaarGNSMap_iff_isRegularGNS :
    IsHaarGNSMap Δ h.toLinearMap Λ ↔ IsRegularGNS Δ h Λ ∧ ∃ k : A →ₗ[ℂ] ℂ, IsHaarState Δ k := by
  rw [isHaarGNSMap_iff]
  refine ⟨fun ⟨hh, hin, hd⟩ => ⟨⟨hh.1, (invariant_of_isHaarState hh).2, hin, hd⟩, _, hh⟩,
    fun ⟨hG, k, hk⟩ => ⟨?_, hG.inner_apply, hG.denseRange⟩⟩
  let k' : StrongDual ℂ A := k.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ hk.1.norm_apply_le a
  have hk' : IsHaarState Δ k'.toLinearMap := hk
  have hinv := invariant_of_isHaarState hk'
  rwa [QuantumHaar.eq_of_invariant hk'.1 hG.isState hinv.1 hinv.2 (.inr hG.left_inv)]

/-- **The GNS maps of the Haar state agree**: for a compact quantum group,
`StandardForms.CompactQuantumGroup.IsRegularGNS` and `Published.CompactQuantumGroup.IsHaarGNSMap`
hold for the same states and maps. -/
theorem isRegularGNS_iff (hΔ : IsCompactQuantumGroup Δ) :
    IsRegularGNS Δ h Λ ↔ IsHaarGNSMap Δ h.toLinearMap Λ := by
  have := hΔ.nontrivial
  rw [isHaarGNSMap_iff_isRegularGNS, and_iff_left]
  exact (StandardForms.CompactQuantumGroup.existsUnique_isHaarState_proved hΔ).2.exists

/-- **The coefficients of the regular corepresentation agree**:
`StandardForms.CompactQuantumGroup.regCoeff` is `Published.CompactQuantumGroup.regularCoeff`. -/
theorem regCoeff_eq (hΔ : IsCompactQuantumGroup Δ) (hG : IsRegularGNS Δ h Λ) :
    regCoeff hG = regularCoeff hΔ ((isRegularGNS_iff hΔ).1 hG) :=
  ContinuousLinearMap.ext fun ξ => ((isRegularGNS_iff hΔ).1 hG).clm_ext fun a => by
    rw [regCoeff_apply, rowPairing_eq hG, IsHaarGNSMap.regularCoeff_map]
    rfl

/-- The comultiplication `a ↦ a ⊗ 1` of the functions on two points leaves every state invariant on
the left, but has no Haar state. So the two notions of GNS map differ for it. -/
theorem exists_isRegularGNS_and_not_isHaarGNSMap :
    ∃ (Δ : ℂ × ℂ →⋆ₐ[ℂ] CStarMinTensor (ℂ × ℂ) (ℂ × ℂ)) (h : StrongDual ℂ (ℂ × ℂ))
      (Λ : ℂ × ℂ →L[ℂ] ℂ), IsRegularGNS Δ h Λ ∧ ¬IsHaarGNSMap Δ h.toLinearMap Λ := by
  have hst : IsState (ContinuousLinearMap.fst ℂ ℂ ℂ).toLinearMap :=
    ⟨fun a => star_mul_self_nonneg a.1, rfl⟩
  refine ⟨inl _ _, .fst ℂ ℂ ℂ, .fst ℂ ℂ ℂ, ⟨hst, fun a => ?_, fun a b => ?_, ?_⟩, fun hH => ?_⟩
  · exact leftSlice_tmul hst a 1
  · simp [mul_comm]
  · exact (Prod.fst_surjective).denseRange
  · have h := (invariant_of_isHaarState (isHaarGNSMap_iff.1 hH).1).1 (0, 1)
    have h' : QuantumHaar.rightConv (inl (ℂ × ℂ) (ℂ × ℂ)) (.fst ℂ ℂ ℂ) (0, 1) = (0, 1) :=
      (rightSlice_tmul hst _ _).trans (one_smul _ _)
    rw [h'] at h
    simpa using congrArg Prod.snd h

end Published.Links.RegularCorepresentation
