/-
Stokes matrices of transseries with one common power of the variable.
-/
import Canon.Lemmas.KnotResurgence.LowerStokesLaw
import Canon.Lemmas.KnotResurgence.StokesChains
import Canon.Lemmas.KnotResurgence.StokesProduct

/-!
# Stokes matrices with a common power of `τ`

The Stokes matrices of the transseries `exp (V_σ / (2 π i τ)) τ^(w σ) φ_σ` are defined one
half-plane at a time.  If all powers are equal, the powers `0` of Garoufalidis, Gu and Mariño
included, they are the Stokes matrices `S⁺` and `S⁻` of the family.

## Main results

* `Resurgence.ExponentialFamily.hasWeightedJump_const_iff`
-/

open Complex Filter Set

open scoped Real

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- **Stokes matrices with a common power.**  The matrices of the transseries `τ^c Φ_σ` for the
upper half-plane and of the transseries `τ^c' Φ_σ` for the lower one are the Stokes matrices `S⁺`
and `S⁻` of the family. -/
theorem hasWeightedJump_const_iff (c c' : ℂ) (M M' : J → J → ℤ → ℂ) :
    F.HasWeightedUpperJump (fun _ => c) M ∧ F.HasWeightedLowerJump (fun _ => c') M' ↔
      ∃ S, F.IsStokesData S ∧ M = F.upperStokesMatrix S ∧ M' = F.lowerStokesMatrix S := by
  classical
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, ⟨S', hS', rfl⟩⟩
    set T : J → J → ℤ → ℂ := fun a b k =>
      if F.singularPoint a b k ∈ upperHalf then S a b k else S' a b k with hT
    have hu : ∀ a b k, F.singularPoint a b k ∈ upperHalf → T a b k = S a b k :=
      fun a b k h => if_pos h
    have hl : ∀ a b k, F.singularPoint a b k ∈ lowerHalf → T a b k = S' a b k := by
      refine fun a b k h => if_neg ?_
      rintro (h' | h') <;> obtain h | h := h <;> linarith
    have h0 : ∀ a b k, F.singularPoint a b k = 0 → T a b k = 0 := fun a b k h => by
      simp [hT, hS.2.1 a b k h, hS'.2.1 a b k h]
    refine ⟨T, (F.isStokesData_iff_isLowerWeightedStokesData c c' T).2
      ⟨⟨hS.1, h0, fun θ hθ => ?_⟩, hS'.1, h0, fun θ hθ => ?_⟩, ?_, ?_⟩
    · obtain ⟨r, hr, h⟩ := hS.2.2 θ hθ
      refine ⟨r, hr, fun t ht => ?_⟩
      obtain ⟨u, l, hul, hs⟩ := h t ht
      refine ⟨u, l, hul, fun σ => (hs σ).congr_fun fun p => ?_⟩
      rw [hu _ _ _ (upperHalf_eq_rays ▸ ⟨θ, hθ, p.2⟩)]
    · obtain ⟨r, hr, h⟩ := hS'.2.2 θ hθ
      refine ⟨r, hr, fun t ht => ?_⟩
      obtain ⟨u, l, hul, hs⟩ := h t ht
      refine ⟨u, l, hul, fun σ => (hs σ).congr_fun fun p => ?_⟩
      rw [hl _ _ _ (lowerHalf_eq_rays ▸ ⟨θ, hθ, p.2⟩)]
    · exact (StokesChains.stokesMatrix_congr F hu).symm
    · exact (StokesChains.stokesMatrix_congr F hl).symm
  · rintro ⟨S, hS, rfl, rfl⟩
    have h := (F.isStokesData_iff_isLowerWeightedStokesData c c' S).1 hS
    exact ⟨⟨S, h.1, rfl⟩, ⟨S, h.2, rfl⟩⟩

end Resurgence.ExponentialFamily
