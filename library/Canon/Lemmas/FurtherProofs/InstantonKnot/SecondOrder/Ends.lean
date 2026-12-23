/-
The second derivatives of the exhaustion of a manifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Exhaustion
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products

/-!
# Manifolds with cylindrical ends

On the ends of a manifold with cylindrical ends the exhaustion is the time, up to the sign.  Its
second covariant derivative does not change under translations, so it is bounded.

## Main result

* `FurtherProofs.InstantonKnot.IsEndSystem.isSecondExhaustion`: the exhaustion has bounded first
  and second derivatives.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}

/-- The second covariant derivative of the time on a cylinder over a closed manifold is bounded. -/
private theorem exists_norm_gradient_time_le [CompactSpace N] (T : MetricFrame I N n) (s : ℝ) :
    ∃ C, ∀ p, ‖(trivial T.cylinder ℝ).forms.gradient
      ((trivial T.cylinder ℝ).gradient fun q => s * q.1) p‖ ≤ C := by
  set G := trivial T.cylinder ℝ
  set φ : ℝ × N → ℝ := fun q => s * q.1
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ := contMDiff_const.mul contMDiff_fst
  have hφ' : G.IsSmooth φ := isSmooth_trivial.2 hφ
  have hg := isSmooth_gradient (isSmooth_gradient hφ')
  obtain ⟨C, hC⟩ := (isCompact_singleton.prod isCompact_univ :
    IsCompact (({0} : Set ℝ) ×ˢ (univ : Set N))).exists_bound_of_continuousOn
      hg.continuous_norm.continuousOn
  have h1 (c : ℝ) := isIdentification_trivial ℝ (T.isIdentification_translate c)
  have h2 (c : ℝ) : G.gradient φ ∘ translate N c = G.gradient φ := funext fun p => by
    have h3 : φ ∘ translate N c = fun q => φ q + s * c := funext fun q => mul_add s q.1 c
    rw [Function.comp_apply, ← (h1 c).gradient_comp (mem_univ p) (hφ'.isDiffAt _), h3]
    ext i
    refine (deriv_trivial i _ p).trans ((frameDeriv_fun_add _ _ (hφ.mdifferentiableAt (by simp))
      mdifferentiableAt_const).trans ?_)
    rw [frameDeriv_fun_const, add_zero]
    exact (deriv_trivial i φ p).symm
  refine ⟨C, fun p => ?_⟩
  have h3 := (h1 (-p.1)).forms.gradient_comp (f := G.gradient φ) (mem_univ p)
    ((isSmooth_gradient hφ').isDiffAt _)
  rw [h2] at h3
  rw [h3]
  refine (norm_norm _).symm.trans_le (hC _ ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩)

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M (n + 1)} {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J}

/-- **The exhaustion of a manifold with cylindrical ends** has bounded first and second
derivatives. -/
theorem IsEndSystem.isSecondExhaustion (h : IsEndSystem τ Φ) : IsSecondExhaustion T τ where
  toIsExhaustion := h.isExhaustion
  exists_bound_gradient := by
    have hτ : (trivial T ℝ).IsSmooth τ := isSmooth_trivial.2 h.contMDiff
    have hg := isSmooth_gradient (isSmooth_gradient hτ)
    obtain ⟨C, hC⟩ :=
      (h.isCompact_le 0).exists_bound_of_continuousOn hg.continuous_norm.continuousOn
    choose D hD using fun k => exists_norm_gradient_time_le (Φ k).frame (Φ k).sign
    have := Fintype.ofFinite κ
    have hD0 : 0 ≤ ∑ k, |D k| := Finset.sum_nonneg fun k _ => abs_nonneg (D k)
    refine ⟨|C| + ∑ k, |D k|, fun x => ?_⟩
    obtain hx | hx := le_or_gt (τ x) 0
    · exact (norm_norm _).symm.trans_le ((hC x hx).trans ((le_abs_self C).trans
        (le_add_of_nonneg_right hD0)))
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
      have h1 := isIdentification_trivial ℝ (Φ k).isIdentification
      have h2 : (trivial T ℝ).gradient τ ∘ (Φ k).map =ᶠ[𝓝 p]
          (trivial (Φ k).frame.cylinder ℝ).gradient fun q => (Φ k).sign * q.1 := by
        filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq
        rw [Function.comp_apply, ← h1.gradient_comp hq (hτ.isDiffAt _)]
        refine gradient_congr ?_
        filter_upwards [(Φ k).map.open_source.mem_nhds hq] with q' hq'
        exact h.apply_map k q' hq'
      rw [← h1.forms.gradient_comp hp ((isSmooth_gradient hτ).isDiffAt _), gradient_congr h2]
      exact (hD k p).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun l => |D l|)
        (fun l _ => abs_nonneg (D l)) (Finset.mem_univ k)).trans
          (le_add_of_nonneg_left (abs_nonneg C))))

end FurtherProofs.InstantonKnot
