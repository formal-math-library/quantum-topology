import Canon.Published2.Morse.Path
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Reparametrised paths of Morse functions

A path of Morse functions may be run through at any smooth speed, and two paths with a common end
may be joined after they are brought to rest there.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {f₀ f₁ f₂ : M → ℝ} {f g : ℝ → M → ℝ}

/-- At a smooth speed the path is smooth for all real times. -/
theorem IsMorsePath.contMDiff_comp (h : IsMorsePath I f₀ f₁ f) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμ' : ∀ t, μ t ∈ Icc (0 : ℝ) 1) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : M × ℝ => f (μ p.2) p.1 := by
  rw [← contMDiffOn_univ]
  exact h.isFunctionPath.1.comp (contMDiff_fst.prodMk (hμ.contMDiff.comp contMDiff_snd)).contMDiffOn
    fun p _ => ⟨mem_univ _, hμ' p.2⟩

/-- Two paths of Morse functions with a common end are joined to one, which is smooth for all real
times. -/
theorem IsMorsePath.exists_trans (h : IsMorsePath I f₀ f₁ f) (h' : IsMorsePath I f₁ f₂ g) :
    ∃ F, IsMorsePath I f₀ f₂ F ∧
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : M × ℝ => F p.2 p.1 := by
  set μ : ℝ → ℝ := fun t => Real.smoothTransition (3 * t)
  set ν : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 2)
  have hI (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hμ : ContDiff ℝ ∞ μ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hν : ContDiff ℝ ∞ ν := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 (t : ℝ) (ht : 1 / 3 ≤ t) : μ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 (t : ℝ) (ht : t ≤ 2 / 3) : ν t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  set F : ℝ → M → ℝ := fun t => if t ≤ 1 / 2 then f (μ t) else g (ν t)
  have h3 (t : ℝ) (ht : t < 2 / 3) : F t = f (μ t) := by
    by_cases h4 : t ≤ 1 / 2
    · exact if_pos h4
    · rw [h1 t (by linarith), h.isFunctionPath.2.2, ← h'.isFunctionPath.2.1, ← h2 t ht.le]
      exact if_neg h4
  have h4 (t : ℝ) (ht : 1 / 3 < t) : F t = g (ν t) := by
    by_cases h5 : t ≤ 1 / 2
    · rw [h2 t (by linarith), h'.isFunctionPath.2.1, ← h.isFunctionPath.2.2, ← h1 t ht.le]
      exact if_pos h5
    · exact if_neg h5
  have h5 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : M × ℝ => F p.2 p.1 := fun p => by
    rcases lt_or_ge p.2 (1 / 2) with hp | hp
    · refine (h.contMDiff_comp hμ (fun t => hI _) p).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (gt_mem_nhds (show p.2 < 2 / 3 by linarith))]
        with q hq using congrFun (h3 q.2 hq) q.1
    · refine (h'.contMDiff_comp hν (fun t => hI _) p).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (lt_mem_nhds (show 1 / 3 < p.2 by linarith))]
        with q hq using congrFun (h4 q.2 hq) q.1
  refine ⟨F, ⟨⟨h5.contMDiffOn, ?_, ?_⟩, fun t _ => ?_⟩, h5⟩
  · rw [h3 0 (by norm_num), ← h.isFunctionPath.2.1]
    exact congrArg f (Real.smoothTransition.zero_of_nonpos (by norm_num))
  · rw [h4 1 (by norm_num), ← h'.isFunctionPath.2.2]
    exact congrArg g (Real.smoothTransition.one_of_one_le (by norm_num))
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · rw [h3 t (by linarith)]
      exact h.nondegenerate _ (hI _)
    · rw [h4 t (by linarith)]
      exact h'.nondegenerate _ (hI _)

end Published2.Morse
