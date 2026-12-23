/-
Constant potentials on a wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.NearLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideLines

/-!
# Constant potentials on a wide strip

Operators on the strip `[0, 1] × ℝ` with potentials that do not depend on the time have the sign
one. So they do on a wide strip, where the walls may move slowly from one place to another one.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.exists_forall_apply_eq_one`
-/

open scoped Topology BoundedContinuousFunction
open Filter MeasureTheory ContinuousLinearMap FloerAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- An operator without clocks and further unknowns. -/
private theorem coprod_clockOperator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H)
    (θ : SquarePaths H →L[ℝ] Fin 0 → ℝ) (N : (Fin 0 → ℝ) →L[ℝ] SquarePaths H × (Fin 0 → ℝ)) :
    (clockOperator R b θ).coprod N = withoutBorder (greenOperator R b) := by
  refine (eq_withoutBorder _).trans (congrArg withoutBorder (ContinuousLinearMap.ext fun x => ?_))
  change greenOperator R b x + (N 0).1 = _
  rw [map_zero, Prod.fst_zero, add_zero]

/-- **Constant potentials** have the sign one on a wide strip, also if the walls move. Both ends of
the wide strip belong to the potential `Q`. -/
theorem IsGreenLine.exists_forall_apply_eq_one {d : ℕ} {σ : ℝ} {hσ : σ * σ = 1} {𝓙 : Type*}
    {b₀ : 𝓙 → IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    {τ : 𝓙 → 𝓙 → BorderFunction (SquarePaths (IntervalFunctions d 0 1))
      (SquarePaths (IntervalFunctions d 0 1))}
    (hτ : IsGreenLine hσ (timeGreen (intervalInverse 0 1)) b₀ τ) {x : 𝓙}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hQ : pageStripTerm 0 1 Q = .const ℝ (b₀ x)) :
    ∃ A₀ : ℝ, ∀ {𝓛 : Type*} {l : 𝓛 → 𝓙} {A K κ r L α β c : ℝ} {hc : 0 < c}
      {b : 𝓛 → IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {τ' : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions d α β))
        (SquarePaths (IntervalFunctions d α β))}, A₀ ≤ A →
      KeepsWideSigns σ K κ r L A hc (fun s => b₀ (l s)) b (fun s t => τ (l s) (l t)) τ' →
      ∀ {s t : 𝓛} {B B' : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}, l s = x →
        l t = x → IsWideTerm K κ r L α β Q B → Tendsto (fun t => B (σ * t)) atBot (𝓝 (b s)) →
        Tendsto (fun t => B (σ * t)) atTop (𝓝 (b t)) → (∀ t, B' t = B (t / c)) →
        let S := greenOperator (dilatedOperator hc (timeGreen (intervalInverse α β))) B'
        S.IsInvertible ∧ τ' s t (withoutBorder S) = 1 := by
  obtain ⟨e, he⟩ := hτ.isInvertible x
  refine ⟨max (max ‖e.symm.toContinuousLinearMap‖ ‖Q‖) 0,
    fun {𝓛 l A K κ r L α β c hc b τ'} hA h {s t B B'} hs ht hB h₀ h₁ hB' => ?_⟩
  obtain ⟨h1, hA0⟩ := max_le_iff.1 hA
  obtain ⟨h1, h2⟩ := max_le_iff.1 h1
  have h3 := h (s := s) (t := t) (m := 0) (n := 0) (θ := 0) (N := 0) h2 (by simpa using hA0)
    (by simpa using hA0) (by simp only [hQ, hs]; exact tendsto_const_nhds)
    (by simp only [hQ, ht]; exact tendsto_const_nhds) h₀ h₁ hB hB'
  rw [coprod_clockOperator, hQ] at h3
  obtain ⟨h4, h5⟩ := h3 (isInvertible_withoutBorder ⟨e, he⟩) fun y => by
    have h6 := e.symm.toContinuousLinearMap.le_of_opNorm_le h1 (e y.1)
    rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h6
    rw [← he, Prod.norm_def, Subsingleton.elim y.2 0, norm_zero, max_eq_left (norm_nonneg _)]
    exact h6.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hA0)
  refine ⟨(isInvertible_equiv_comp (e := .prodUnique ℝ (SquarePaths (IntervalFunctions d α β))
    (Fin 0 → ℝ))).2 (isInvertible_coprod_iff.1 h4), ?_⟩
  rw [coprod_clockOperator] at h5
  refine h5.trans ?_
  change τ (l s) (l t) _ = 1
  rw [hs, ht]
  exact hτ.apply_const _

end FurtherProofs.InstantonKnot
