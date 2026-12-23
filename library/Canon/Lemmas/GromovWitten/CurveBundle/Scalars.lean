/-
The action of the scalars on curve bundles.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Basic

/-!
# The scalars on a curve bundle

Every fibre of a curve bundle has coordinates on which the scalars act with the weights.  So they
act on the total space.

## Main results

* `GromovWitten.CurveBundle.exists_frame`.
-/

open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- Every fibre has coordinates on which the scalars act with the weights. -/
theorem exists_frame (C : StableNodalCurve g n) : ∃ φ : V.fibre C ≃ₗ[ℂ] (ι → ℂ),
    ∀ t v i, φ (V.dilate C t v) i = t ^ w i * φ v i := by
  obtain ⟨F, f, P, r, hN, -⟩ := exists_coverDiscs C 0
  obtain ⟨e, he, -⟩ := F.exists_iso_curveFamily_zero ⟨f, P, r, hN⟩
  refine ⟨(V.map e he).trans (V.frame F ⟨f, P, r, hN⟩ 0), fun t v i => ?_⟩
  rw [LinearEquiv.trans_apply, V.map_dilate, V.frame_dilate, LinearEquiv.trans_apply]

/-- The scalars act on the total space. -/
instance : MulAction ℂ V.Total where
  one_smul x := by
    obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    obtain ⟨φ, hφ⟩ := V.exists_frame C
    exact congrArg Total.mk (φ.injective (funext fun i => by rw [hφ, one_pow, one_mul]))
  mul_smul a b x := by
    obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    obtain ⟨φ, hφ⟩ := V.exists_frame C
    exact congrArg Total.mk (φ.injective (funext fun i => by
      rw [hφ, hφ, hφ, mul_pow, mul_assoc]))

end GromovWitten.CurveBundle
