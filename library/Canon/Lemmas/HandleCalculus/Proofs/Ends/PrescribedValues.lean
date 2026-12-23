/-
Tame Morse functions with prescribed critical values.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Cut
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues

/-!
# Rearrangement of critical values on a manifold with standard ends

A standard cut, constant near the two ends, is a bounded step.  So a standard pseudo-gradient
of a tame Morse function is one of a tame Morse function with any prescribed critical values
which increase along its connecting orbits: up to a bounded function a multiple of the first.

## Main results

* `HandleCalculus.Ends.IsGradient.exists_prescribed_criticalValues`: the rearranged function.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- **Rearrangement.**  Values at the critical points which increase strictly along the connecting
orbits of a standard pseudo-gradient are the critical values of a tame Morse function with the
same pseudo-gradient, which near each critical point is a multiple of the first one shifted. -/
theorem IsGradient.exists_prescribed_criticalValues (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hφ : IsFlowOf φ X) (v : M → ℝ)
    (hv : ∀ x a b, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → v a < v b) :
    ∃ g : M → ℝ, E.IsMorse g ∧ E.IsGradient g X ∧
      (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      ∃ ε > 0, ∀ p, IsCriticalPoint (𝓡 n) f p → g p = v p ∧
        g =ᶠ[𝓝 p] fun x => v p + ε * (f x - f p) := by
  obtain ⟨g, hg, hgX, hiff, ε, hε, hgerm, B, hB⟩ := exists_prescribed_criticalValues_of_steps
    hf.isMorse hf.finite_setOf_isCriticalPoint hX.pseudo hφ (fun L hL => by
      obtain ⟨h, hcut, -, hneg, hrate, hloc, hend⟩ := hX.exists_isFlowCut hf hφ hL
      obtain ⟨K, hK, hKh⟩ := mem_cocompact.1 hend
      obtain ⟨B, hB⟩ := (hK.image hcut.contMDiff.continuous.abs).bddAbove
      refine ⟨fun x => h x + 1 / 2, hcut.contMDiff.add contMDiff_const, fun x => ?_,
        fun p hp => ?_, max B (1 / 2) + 1 / 2, fun x => ?_⟩
      · have e : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => h y + 1 / 2) x (X x) =
            differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) := by
          refine hφ.differential_eq_of_hasDerivAt (hcut.contMDiff.add contMDiff_const) ?_
          have hd := (hφ.hasDerivAt_comp (hcut.contMDiff.mdifferentiable (by simp)) x 0).add_const
            (1 / 2 : ℝ)
          rw [hφ.map_zero] at hd
          exact hd
        exact e ▸ hrate x
      · obtain ⟨habs, hev⟩ := hloc p hp
        refine ⟨fun hpL => ?_, fun hpL => ?_⟩ <;> filter_upwards [hev] with x hx <;> rw [hx]
        · rw [abs_of_neg ((hneg p hp).2 hpL)] at habs
          linarith
        · rw [abs_of_nonneg (not_lt.1 fun h1 => hpL ((hneg p hp).1 h1))] at habs
          linarith
      · refine (abs_add_le _ _).trans (add_le_add ?_ (abs_of_pos one_half_pos).le)
        by_cases hx : x ∈ K
        · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
        · exact (hKh hx).le.trans (le_max_right _ _)) v hv
  have hmem : ∀ᶠ x in cocompact M, ¬IsCriticalPoint (𝓡 n) g x :=
    hf.isTame.eventually_not_isCriticalPoint.mono fun x hx h => hx ((hiff x).1 h)
  refine ⟨g, ⟨hg, ?_, ?_, ?_⟩, ⟨hgX, hX.std⟩, hiff, ε, hε, hgerm⟩
  · exact tendsto_atTop_mono (fun x => show ε * f x + -B ≤ g x by linarith [(abs_le.1 (hB x)).1])
      (tendsto_atTop_add_const_right _ (-B) (hf.isTame.tendsto_top.const_mul_atTop hε))
  · exact tendsto_atBot_mono (fun x => show g x ≤ ε * f x + B by linarith [(abs_le.1 (hB x)).2])
      (tendsto_atBot_add_const_right _ B (hf.isTame.tendsto_bot.const_mul_atBot hε))
  · filter_upwards [hX.std, hmem] with x h₁ h₂
    exact h₁ ▸ hgX.pos x h₂

end Ends

end HandleCalculus

end
