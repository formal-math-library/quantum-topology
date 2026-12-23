/-
The added unknowns of the linear problem of a disc may be changed by sections.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Spaces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# Other unknowns

The images of the added unknowns of a framed problem may be multiplied by factors that are not zero,
and changed by the images of sections on which the forms vanish.

## Main results

* `KnotContact.DiscProblem.IsFramedBy.of_image`: a framed problem with other unknowns.
-/

open SingularInstanton

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem}

/-- **Other unknowns.**  The images of the added unknowns of a framed problem may be multiplied by
factors that are not zero, and changed by the images of sections on which the forms vanish. -/
theorem IsFramedBy.of_image {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} (h : P.IsFramedBy Q)
    {ψ : Fin P.unknowns → ℂ → Vec} {c : Fin P.unknowns → ℝ} (hc : ∀ j, c j ≠ 0)
    {ξ : Fin P.unknowns → ℂ → Vec} (hξ : ∀ j, ξ j ∈ P.sections) (hQ : ∀ i j, Q i (ξ j) = 0)
    (hψ : ∀ j, ψ j = c j • P.image j + P.operator (ξ j)) (hT : ∀ j, ψ j ∈ discTargets P.puncture) :
    ({ P with image := ψ } : DiscProblem).IsFramedBy Q := by
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  let S := discSectionSpace P.puncture P.frame P.radial
  let L : S →ₗ[ℝ] ℂ → Vec :=
    { toFun η := P.operator η
      map_add' η η' := dbarOperator_add η.2.2.1 η'.2.2.1
      map_smul' a η := dbarOperator_smul η.2.2.1 a }
  let q : S →ₗ[ℝ] Fin n → ℝ :=
    { toFun η i := Q i η
      map_add' η η' := h3 η η.2 η' η'.2
      map_smul' a η := h4 a η η.2 }
  let ζ (v : Fin P.unknowns → ℝ) : S := ∑ j, v j • ⟨ξ j, hξ j⟩
  have hq (v : Fin P.unknowns → ℝ) : q (ζ v) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, show q ⟨ξ j, hξ j⟩ = 0 from funext fun i => hQ i j, smul_zero]
  have hL (η : S) (v : Fin P.unknowns → ℝ) :
      L (η + ζ v) + ∑ j, (v j * c j) • P.image j = L η + ∑ j, v j • ψ j := by
    have h1 (j) : L ⟨ξ j, hξ j⟩ = P.operator (ξ j) := rfl
    simp only [hψ, map_add, ζ, map_sum, map_smul, h1, smul_add, Finset.sum_add_distrib, smul_smul]
    abel
  refine ⟨hT, h2, h3, h4, fun f hf y => ?_⟩
  obtain ⟨⟨η, w⟩, ⟨hη, hw⟩, hu⟩ := h5 f hf y
  lift η to S using hη
  have hw' := Prod.mk.inj hw
  simp only [Border.ψ, Border.Q, Border.M, Matrix.zero_mulVec, add_zero] at hw'
  have hc' (j) : w j / c j * c j = w j := div_mul_cancel₀ _ (hc j)
  refine ⟨(η - ζ fun j => w j / c j, fun j => w j / c j), ⟨(η - ζ _).2, Prod.ext ?_ ?_⟩, ?_⟩
  · refine (hL (η - ζ _) _).symm.trans ?_
    simp only [sub_add_cancel, hc']
    exact hw'.1
  · have h6 : q (η - ζ fun j => w j / c j) = q η := by rw [map_sub, hq, sub_zero]
    refine Eq.trans ?_ (h6.trans hw'.2)
    simp only [Border.extend, Border.Q, Border.M, Matrix.zero_mulVec, add_zero]
    rfl
  · rintro ⟨η', v⟩ ⟨h6, h7⟩
    lift η' to S using h6
    have h8 := Prod.mk.inj h7
    simp only [Border.ψ, Border.Q, Border.M, Matrix.zero_mulVec, add_zero] at h8
    have h9 : q (η' + ζ v) = q η' := by rw [map_add, hq, add_zero]
    have h10 := Prod.mk.inj (hu ((η' + ζ v : S), fun j => v j * c j)
      ⟨(η' + ζ v).2, Prod.ext ((hL η' v).trans h8.1) (Eq.trans (by
        simp only [Border.extend, Border.Q, Border.M, Matrix.zero_mulVec, add_zero]
        rfl) (h9.trans h8.2))⟩)
    have h11 : η = η' + ζ v := Subtype.ext h10.1.symm
    have h12 (j) : w j / c j = v j := by rw [← h10.2, mul_div_cancel_right₀ _ (hc j)]
    simp [h11, h12]

end KnotContact.DiscProblem

end
