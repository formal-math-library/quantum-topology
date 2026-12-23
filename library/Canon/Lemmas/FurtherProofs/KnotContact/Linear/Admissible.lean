/-
The bounds of the operator of a linear problem with punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeEquiv
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Targets
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Admissible problems

The linear problem of a disc with added equations that read values is an admissible operator on the
half plane with marked points, for all small weights.

## Main results

* `KnotContact.exists_finsupp_of_mem_discForms`: equations as sums of linear functions of values.
* `KnotContact.DiscProblem.HasIndex.exists_isAdmissible`: the bounds.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KnotContact

open Gluing (endWeight isWeight_endWeight)
open ScaledHalfPlane (area scale)

/-- A form of the half plane with punctures is a finite sum of linear functions of values. -/
theorem exists_finsupp_of_mem_discForms {k : ℕ} {x : Fin k → ℝ} {q : (ℂ → Vec) → ℝ}
    (hq : q ∈ discForms x) : ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ puncturedHalf x) ∧
      q = fun ξ => f.sum fun z ℓ => ℓ (ξ z) := by
  classical
  refine Submodule.span_induction (fun q hq => ?_) ⟨0, by simp, by ext; simp⟩
    (fun q q' _ _ h h' => ?_) (fun c q _ h => ?_) hq
  · obtain ⟨z, hz, ℓ, rfl⟩ := hq
    refine ⟨.single z ℓ, fun w hw => ?_, by simp⟩
    rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hw)]
  · obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨f', hf', rfl⟩ := h'
    refine ⟨f + f', fun z hz => ?_, funext fun ξ => ?_⟩
    · exact (Finset.mem_union.1 (Finsupp.support_add hz)).elim (hf z) (hf' z)
    · exact (Finsupp.sum_add_index' (by simp) (by simp)).symm
  · obtain ⟨f, hf, rfl⟩ := h
    refine ⟨c • f, fun z hz => hf z (Finsupp.support_smul hz), funext fun ξ => ?_⟩
    rw [Finsupp.sum_smul_index' (by simp)]
    exact Finset.mul_sum _ _ _

variable {P : DiscProblem} {k : ℤ} {X : Finset ℂ}

/-- The operator of a problem with punctures is admissible for all small weights. -/
theorem DiscProblem.HasIndex.exists_isAdmissible (h : P.HasIndex k) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ {n : ℕ} (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture) →
        ∃ C, (P.bordered X (endWeight X δ 0) f).IsAdmissible X.card C := by
  obtain ⟨-, hi, Φ, T, n, hΦ, -, -⟩ := h
  choose δ₁ hδ₁ h₁ using fun j => exists_memLp_scale_smul hX (hi j)
  obtain ⟨δ₀, hδ₀, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (Filter.eventually_all.2 fun j => Ioo_mem_nhdsGT (hδ₁ j))
  obtain ⟨C₁, hC₁⟩ := hΦ.exists_norm_potential_le hX
  refine ⟨δ₀, hδ₀, fun δ hδ m f hf => ?_⟩
  have h₃ (j : Fin P.unknowns) : eLpNorm (fun z => scale X z • P.image j z) 4
      (area X (endWeight X δ 0)) < ∞ :=
    (h₁ j δ (h₂ hδ j) 0 (by rw [abs_zero]; exact hδ₁ j)).2
  obtain ⟨C₂, hC₂⟩ := (finite_range fun j => (eLpNorm (fun z => scale X z • P.image j z) 4
    (area X (endWeight X δ 0))).toReal).bddAbove
  obtain ⟨C₃, hC₃⟩ := (finite_range fun i => (f i).sum fun z ℓ => ‖ℓ‖ / endWeight X δ 0 z).bddAbove
  obtain ⟨C₄, hC₄⟩ := isWeight_endWeight hX.1 δ 0
  set C := max (max C₁ C₂) (max C₃ (max C₄ 0))
  have h₅ {x : ℝ} (h : x ≤ C₁ ∨ x ≤ C₂ ∨ x ≤ C₃ ∨ x ≤ C₄ ∨ x ≤ 0) : x ≤ C := by
    simpa [C, or_assoc] using h
  refine ⟨C, hX.1, le_rfl, hC₄.mono (h₅ (by simp)), ?_, fun z hz => h₅ (.inl (hC₁ z hz)),
    fun j => ?_, fun j => ?_, fun i z hz => ?_, fun i => h₅ (.inr (.inr (.inl (hC₃ ⟨i, rfl⟩))))⟩
  · exact hX.sdiff_eq ▸ hΦ.contDiffOn_potential.continuousOn
  · exact hX.sdiff_eq ▸ (hi j).2.1.continuousOn
  · exact (ENNReal.le_ofReal_iff_toReal_le (h₃ j).ne (h₅ (by simp))).2
      (h₅ (.inr (.inl (hC₂ ⟨j, rfl⟩))))
  · exact hX.sdiff_eq ▸ hf i z hz

end KnotContact
end
