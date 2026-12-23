/-
The contraction along a seam, the pairing of states and the glued state are determined.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.ProductBasis
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Restriction
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Seam

/-!
# Uniqueness of the pairing along a seam

The contraction along a seam is defined by a representation of the dependence on the seam fields.
When the second function is formal, so linear in its entries, every representation gives the same
value.  Hence there is at most one pairing of two functions, and at most one glued state.

## Main results

* `FurtherNotions.GluedState.isSeamContraction_unique`
* `FurtherNotions.GluedState.isSeamPairing_unique`
* `FurtherNotions.GluedState.isGluedState_unique`
-/

open scoped Manifold ContDiff
open Finset Module Set
open BVBFV BVBFV.BoundaryGluing

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {ħ : ℝ}
  {f₁ : List (stateFields P₁).Point → ℂ} {f₂ : List (stateFields P₂).Point → ℂ}

/-- A sum of products of seam integrals which is zero contracts to zero with a formal function. -/
theorem sum_mul_seamFields_eq_zero (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ)
    (c : List (stateFields P₂).Point) {k : ℕ} (q : Fin k → Fin (n + 1)) {τ : Type} [Fintype τ]
    (γ : τ → ℂ) (J : τ → ∀ i, formsOn P₂ (range G.seam₂) (n - (q i : ℕ)))
    (h : ∀ β : ∀ i, formsOn P₁ (range G.seam₁) (q i : ℕ),
      ∑ t, γ t * ∏ i, (seamIntegral G (β i) (J t i) : ℂ) = 0) :
    ∑ t, γ t * f₂ (List.ofFn (fun i => seamFieldA G (J t i)) ++ c) = 0 :=
  sum_mul_apply_eq_zero (P := fun i => G.seamPairing (q i))
    (fun i => G.eq_zero_of_forall_seamIntegral_eq_zero
      (Nat.add_sub_of_le (Nat.lt_succ_iff.1 (q i).2))) γ J h
    (entryMultilinear h₂ (fun i => Sum.inr (Sum.inl (n - (q i : ℕ))))
      (fun i => G.seamInclusionA (n - (q i : ℕ))) c)

/-- **The contraction along the seam does not depend on the representation.** -/
theorem isSeamContraction_unique (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ)
    {a : List (stateFields P₁).Point} {c : List (stateFields P₂).Point} {z z' : ℂ}
    (h : IsSeamContraction G ħ f₁ f₂ a c z) (h' : IsSeamContraction G ħ f₁ f₂ a c z') :
    z = z' := by
  obtain ⟨K, T, coeff, J, hK, hrep, rfl⟩ := h
  obtain ⟨K', T', coeff', J', hK', hrep', rfl⟩ := h'
  wlog hle : K ≤ K' generalizing K K' T T' coeff coeff' J J'
  · exact (this K' T' coeff' J' hK' hrep' K T coeff J hK hrep (le_of_not_ge hle)).symm
  refine Eq.trans (sum_congr rfl fun k hk => congrArg _ (sum_congr rfl fun q _ => congrArg _ ?_))
    (sum_subset (range_mono (by omega : K + 1 ≤ K' + 1)) fun k hk' hk => mul_eq_zero_of_right _
      (sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_))
  · have hk := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have := sum_mul_seamFields_eq_zero (G := G) h₂ c q (Sum.elim (coeff k q) fun t => -coeff' k q t)
      (Sum.elim (J k q) (J' k q)) fun β => by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib]
        rw [← hrep k hk q β, ← hrep' k (hk.trans hle) q β, add_neg_cancel]
    simpa [← sub_eq_add_neg, sub_eq_zero] using this
  · rw [Finset.mem_range] at hk hk'
    exact sum_mul_seamFields_eq_zero h₂ c q (coeff' k q) (J' k q) fun β => by
      rw [← hrep' k (by omega) q β]
      exact hK k (by omega) (fun i => q i) β

/-- **Two functions have at most one pairing along the seam.** -/
theorem isSeamPairing_unique (h₂ : f₂ ∈ formalFunctionals (stateFields P₂) ℂ)
    {f f' : List (gluedFields G).Point → ℂ} (h : IsSeamPairing G ħ f₁ f₂ f)
    (h' : IsSeamPairing G ħ f₁ f₂ f') : f = f' := by
  obtain ⟨-, r₁, r₂, hr, hf⟩ := h
  obtain ⟨-, r₁', r₂', hr', hf'⟩ := h'
  obtain rfl : r₁ = r₁' := funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).1.trans
    (G.isFieldRestriction_unique x _ _ (hr' x)).1.symm
  obtain rfl : r₂ = r₂' := funext fun x => (G.isFieldRestriction_unique x _ _ (hr x)).2.trans
    (G.isFieldRestriction_unique x _ _ (hr' x)).2.symm
  funext l
  obtain ⟨z, hz, hl⟩ := hf l
  obtain ⟨z', hz', hl'⟩ := hf' l
  rw [hl, hl']
  exact congrArg List.sum (List.map_congr_left fun s hs => congrArg _
    (isSeamContraction_unique h₂ (hz s hs) (hz' s hs)))

/-- **Two half-densities have at most one glued state.** -/
theorem isGluedState_unique
    {Ψ₁ : GradedBasis (ResidualFields P₁) → List (stateFields P₁).Point → ℂ}
    {Ψ₂ : GradedBasis (ResidualFields P₂) → List (stateFields P₂).Point → ℂ}
    (h₂ : ∀ e, Ψ₂ e ∈ formalFunctionals (stateFields P₂) ℂ)
    {Ψ Ψ' : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (h : IsGluedState G ħ Ψ₁ Ψ₂ Ψ) (h' : IsGluedState G ħ Ψ₁ Ψ₂ Ψ') : Ψ = Ψ' := by
  have := fun g => finiteDimensional_residualFields P₁ g
  have := fun g => finiteDimensional_residualFields P₂ g
  set u₁ : GradedBasis (ResidualFields P₁) := fun g => finBasis ℝ _
  set u₂ : GradedBasis (ResidualFields P₂) := fun g => finBasis ℝ _
  obtain ⟨u, hu⟩ := exists_productBasis u₁ u₂
  exact h.1.eq_of_apply_eq h'.1 (isSeamPairing_unique (h₂ u₂) (h.2 u₁ u₂ u hu) (h'.2 u₁ u₂ u hu))

end FurtherNotions.GluedState
