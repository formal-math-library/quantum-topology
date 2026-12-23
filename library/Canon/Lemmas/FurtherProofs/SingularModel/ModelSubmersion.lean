/-
Model maps are submersions along the link.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap

/-!
# Model maps are submersions along the link

The map to `ℂ × ℂ` which describes a link with an arc has a number which vanishes on the link.  On
the 3-sphere this number is a submersion there.

## Main result

* `FurtherProofs.SingularModel.IsModelMap.exists_surjective_mfderiv`
-/

open scoped Manifold ContDiff Quaternion
open Function Manifold Metric SingularInstanton Module

noncomputable section

namespace FurtherProofs.SingularModel

/-- **On the link** one of the two numbers vanishes, and it is a submersion there. -/
theorem IsModelMap.exists_surjective_mfderiv {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ : ℍ[ℝ] → ℂ × ℂ}
    (h : IsModelMap Γ Ψ) (i : Fin n) (t : ℝ) : ∃ T : ℂ × ℂ →L[ℝ] ℂ,
      (T = .snd ℝ ℂ ℂ ∨ T = .fst ℝ ℂ ℂ) ∧ T (Ψ (toQuaternion (Γ.link i t))) = 0 ∧
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
          (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => T (Ψ (toQuaternion y)))
            (Γ.link i t)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨T, hT, hT0, hT1⟩ := h.link i t
  refine ⟨T, hT, hT0, ?_⟩
  set x := Γ.link i t
  let Q : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] ℍ[ℝ] := Quaternion.linearIsometryEquivTuple.symm
  let J : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3)
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    T.comp ((fderiv ℝ Ψ (Q x.1)).comp ((Q.toContinuousLinearEquiv : _ →L[ℝ] ℍ[ℝ]).comp J))
  have hB : mfderiv (𝓡 3) 𝓘(ℝ, ℂ)
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => T (Ψ (toQuaternion y))) x = B := by
    have h1 : HasFDerivAt (fun u => T (Ψ (toQuaternion u))) _ x.1 :=
      T.hasFDerivAt.comp _ ((h.contDiff.differentiable (by simp) (Q x.1)).hasFDerivAt.comp _
        Q.toContinuousLinearEquiv.hasFDerivAt)
    refine (mfderiv_comp x h1.differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp))).trans ?_
    rw [mfderiv_eq_fderiv, h1.fderiv]
    rfl
  have hker : finrank ℝ B.ker ≤ 1 := by
    have hJ : Injective (Q.toLinearEquiv.toLinearMap ∘ₗ J.toLinearMap) :=
      Q.injective.comp (injective_mfderiv_coe_sphere (m := 3) x)
    rw [(Submodule.equivMapOfInjective _ hJ B.ker).finrank_eq]
    refine (Submodule.finrank_mono (t := ℝ ∙ toQuaternion
      (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)) ?_).trans
        ((finrank_span_le_card {_}).trans (by simp))
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨l, hl⟩ := hT1 (Q (J w)) (by
      refine (Q.inner_map_map x.1 (J w)).trans ?_
      have h1 : J w ∈ (ℝ ∙ x.1)ᗮ := (range_mvfderiv_subtypeVal (n := 3) x).le ⟨w, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1) hw
    exact Submodule.mem_span_singleton.2 ⟨l, hl.symm⟩
  have h1 := B.toLinearMap.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace_fin] at h1
  have h2 : B.range = ⊤ := Submodule.eq_top_of_finrank_eq (by
    have h3 := Submodule.finrank_le B.range
    rw [Complex.finrank_real_complex] at h3 ⊢
    omega)
  rw [hB]
  exact LinearMap.range_eq_top.1 h2

end FurtherProofs.SingularModel
