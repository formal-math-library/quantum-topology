/-
The Fredholm index of diagonal Cauchy-Riemann operators on the strip with limits at the ends.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.CR.Assembly
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelFredholm
import Canon.Lemmas.FloerAnalysis.LP.StripComplete

/-!
# Diagonal Cauchy-Riemann operators on the strip

The operator `∂/∂s + i ∂/∂t + i diag (κ_k(t))` on sections with real boundary values is Fredholm
when the functions `κ_k` have limits outside `π ℤ` at both ends. Its index counts the multiples of
`π` that they cross.

## Main result

* `Published2.DiskIndex.isFredholm_index_diagTerm`: the index.
-/

open scoped ContDiff ENNReal Topology

open FloerAnalysis HeegaardFloer MeasureTheory Set Filter

namespace Published2.DiskIndex

/-- The operator `∂/∂s + i ∂/∂t + i diag (κ_k(t))` is Fredholm, with the index that counts the
multiples of `π` between the limits of the functions `κ_k` at the two ends. -/
theorem isFredholm_index_diagTerm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {κ : Fin d → ℝ → ℝ} {a b : Fin d → ℝ} (hκ : ∀ k, Continuous (κ k))
    (hκa : ∀ k, Tendsto (κ k) atBot (𝓝 (a k))) (hκb : ∀ k, Tendsto (κ k) atTop (𝓝 (b k)))
    (ha : ∀ k, ∀ n : ℤ, a k ≠ n * Real.pi) (hb : ∀ k, ∀ n : ℤ, b k ≠ n * Real.pi) :
    ∃ D : stripBoundarySpace (fun _ => Submodule.span ℝ (realVectors d))
        (fun _ => Submodule.span ℝ (realVectors d)) p →L[ℝ]
          Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      IsCauchyRiemannOperator (CR.diagTerm κ) D ∧ D.IsFredholm ∧
        D.toLinearMap.index = ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  rw [show Submodule.span ℝ (realVectors d) = CR.realSubspace d from
    Submodule.span_eq (CR.realSubspace d)]
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have hrep := CR.hasEquicontinuousReps (d := d) hp hp' (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d)
  set κ' : Fin d → ℝ → ℝ := fun k t => a k + Real.smoothTransition ((t + 1) / 2) * (b k - a k)
  have hends : ∀ k, HasEndValues (κ' k) (a k) (b k) 1 := fun k =>
    CR.hasEndValues_ramp (a k) (b k) le_rfl
  obtain ⟨hF, hi⟩ := CR.isFredholm_index_diagTerm_of_bound hp hp' hrep
    (fun c hc => CR.exists_norm_le_crOperator_const hp hp' c hc) (κ := κ')
    (fun k => contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2)).mul contDiff_const)) hends ha hb
  obtain ⟨hc', hcb'⟩ := CR.diagTerm_props hends
  have hc : ContinuousOn (CR.diagTerm κ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (CR.continuous_diagTerm hκ).continuousOn
  -- the difference to the model tends to zero
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| →
      ‖CR.diagTerm κ x - CR.diagTerm κ' x‖ ≤ ε := by
    intro ε hε
    have h1 : ∀ᶠ t in atTop, ∀ k, |κ k t - κ' k t| ≤ ε := by
      refine eventually_all.2 fun k => ?_
      filter_upwards [Metric.tendsto_nhds.1 (hκb k) ε hε, eventually_ge_atTop 1] with t ht ht1
      rw [(hends k).right t ht1]
      exact (Real.dist_eq _ _ ▸ ht).le
    have h2 : ∀ᶠ t in atBot, ∀ k, |κ k t - κ' k t| ≤ ε := by
      refine eventually_all.2 fun k => ?_
      filter_upwards [Metric.tendsto_nhds.1 (hκa k) ε hε, eventually_le_atBot (-1)] with t ht ht1
      rw [(hends k).left t ht1]
      exact (Real.dist_eq _ _ ▸ ht).le
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 h1
    obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 h2
    refine ⟨max R₁ (-R₂), fun x _ hx => ?_⟩
    have hdiff : CR.diagTerm κ x - CR.diagTerm κ' x = CR.diagTerm (fun k t => κ k t - κ' k t) x :=
      ContinuousLinearMap.ext fun v => funext fun k => by
        simp [sub_mul]
    rw [hdiff]
    refine CR.norm_diagTerm_le hε.le ?_
    rcases abs_cases x.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hx
    · exact hR₁ _ ((le_max_left _ _).trans hx)
    · exact hR₂ _ (by linarith [(le_max_right R₁ (-R₂)).trans hx])
  have hcb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖CR.diagTerm κ x‖ ≤ C := by
    obtain ⟨C', hC'⟩ := hcb'
    obtain ⟨R, hR⟩ := hsmall 1 one_pos
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) (CR.continuous_diagTerm hκ).continuousOn
    refine ⟨max C (1 + C'), fun x hx => ?_⟩
    rcases le_total R |x.2| with h | h
    · have := norm_add_le (CR.diagTerm κ x - CR.diagTerm κ' x) (CR.diagTerm κ' x)
      rw [sub_add_cancel] at this
      exact (this.trans (add_le_add (hR x hx h) (hC' x hx))).trans (le_max_right _ _)
    · exact (hC x ⟨hx.1, abs_le.1 h⟩).trans (le_max_left _ _)
  obtain ⟨hF', hi'⟩ := CR.isFredholm_index_eq_of_sub_tendsto hrep hc hcb hc' hcb' hsmall hF
  exact ⟨_, CR.isCauchyRiemannOperator_crOperator hc hcb, hF', hi'.trans hi⟩

end Published2.DiskIndex
