/-
The structures of a family of contact variations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Universal
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedStructure

/-!
# The structures of a family of variations

Contact variations are invariant under translation in the symplectisation, so that their bounds hold
at all scales, and their sums define one family of structures.

## Main result

* `KnotContact.IsVariationFamily.isVariedFamily`
-/

open Set

noncomputable section

namespace KnotContact

variable {O : Set Phase} {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}

/-- Contact variations look the same at all scales. -/
theorem IsContactVariation.rescale_eq (h : IsContactVariation J W) {c : ℝ} (hc : 0 < c) {x : Phase}
    (hx : x.2 ≠ 0) : rescale c W x = W x := by
  refine ContinuousLinearMap.ext fun v => ?_
  change scaleFibre c⁻¹ (W (scaleFibre c x) (scaleFibre c v)) = W x v
  rw [h.apply_scale x c hx hc, scaleFibre_scaleFibre, inv_mul_cancel₀ hc.ne']
  exact Prod.ext rfl (one_smul ℝ _)

/-- The sums of a family of contact variations define a family of structures. -/
theorem IsVariationFamily.isVariedFamily (hJ : IsCylindrical J) (h : IsVariationFamily J O μ) :
    IsVariedFamily J 0 μ where
  isCylindrical := hJ
  bound := by
    have h1 : FloerAnalysis.HasUniformDerivBounds ⊤
        (fun a : Option ℕ × Ioi (0 : ℝ) => a.1.elim 0 μ) {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} := by
      refine ⟨?_, fun k hk => (h.bound.2 k hk).imp fun C hC => ?_⟩
      · rintro ⟨_ | i, -⟩
        exacts [contDiffOn_const, h.bound.1 i]
      · rintro ⟨_ | i, -⟩ x hx
        · have h2 : iteratedFDerivWithin ℝ k (0 : Phase → Phase →L[ℝ] Phase)
              {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} x = 0 := by simp
          exact (norm_eq_zero.2 h2).trans_le ((norm_nonneg _).trans (hC 0 x hx))
        · exact hC i x hx
    refine h1.congr ?_
    rintro ⟨_ | i, c⟩ x hx
    · exact ContinuousLinearMap.ext fun v => by simp [rescale]
    · exact (h.isContactVariation i).rescale_eq c.2 (norm_pos_iff.1 (one_half_pos.trans hx.1))
  isContraction t ht x hx := by
    rw [Pi.zero_apply, zero_add]
    exact (h.isContactVariation_combine hJ ht.le).isContraction hJ hx

end KnotContact

end
