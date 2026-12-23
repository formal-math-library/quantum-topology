/-
Proper arcs of the half-plane in coordinates.
-/
import Canon.Lemmas.Surface.HalfPlaneArcs
import Canon.Published2.ProperArc

/-!
# Proper arcs of the half-plane

For a curve of the closed half-plane `x₀ ≥ 0` with smooth coordinates, the conditions for a proper
arc are conditions on the two coordinate functions and their derivatives.

## Main results

* `Published2.ProperArc.isProperArc_halfPlane_iff`: proper arcs of the half-plane in coordinates.
-/

open Set Surface.HalfPlaneArcs
open scoped Manifold ContDiff

namespace Published2.ProperArc

/-- A curve of the half-plane with the smooth coordinates `f₀`, `f₁` is a proper arc exactly when
the two derivatives have no common zero, `f₀` vanishes at the ends only, and its derivative does not
vanish there. -/
theorem isProperArc_halfPlane_iff {f₀ f₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁)
    {γ : ℝ → EuclideanHalfSpace 2} (hγ₀ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 0 = f₀ t)
    (hγ₁ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 1 = f₁ t) :
    IsProperArc (𝓡∂ 2) γ ↔ (∀ t ∈ Icc (0 : ℝ) 1, deriv f₀ t ≠ 0 ∨ deriv f₁ t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f₀ t = 0 ↔ t = 0 ∨ t = 1) ∧ deriv f₀ 0 ≠ 0 ∧ deriv f₀ 1 ≠ 0 := by
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := by
    apply Manifold.contMDiffOn_of_model_comp
    rw [contMDiffOn_iff_contDiffOn]
    have h : ContDiff ℝ ∞ (fun t : ℝ => (!₂[f₀ t, f₁ t] : EuclideanSpace ℝ (Fin 2))) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
    refine h.contDiffOn.congr fun t ht => PiLp.ext fun i => ?_
    fin_cases i
    · exact hγ₀ t ht
    · exact hγ₁ t ht
  have hv₀ : ∀ t ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)).ofLp 0 = deriv f₀ t := fun t ht =>
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      (hasDerivWithinAt_val_apply (hs.mdifferentiableOn (by simp) t ht) 0)
      ((h₀.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr hγ₀ (hγ₀ t ht))
  have hv₁ : ∀ t ∈ Icc (0 : ℝ) 1, (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)).ofLp 1 = deriv f₁ t := fun t ht =>
    (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      (hasDerivWithinAt_val_apply (hs.mdifferentiableOn (by simp) t ht) 1)
      ((h₁.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.congr hγ₁ (hγ₁ t ht))
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0 ↔
      deriv f₀ t ≠ 0 ∨ deriv f₁ t ≠ 0 := by
    intro t ht
    rw [← not_and_or, not_iff_not]
    constructor
    · intro h
      rw [← hv₀ t ht, ← hv₁ t ht, h]
      exact ⟨rfl, rfl⟩
    · intro h
      refine ContinuousLinearMap.ext_ring (PiLp.ext fun i => ?_)
      fin_cases i
      · exact (hv₀ t ht).trans h.1
      · exact (hv₁ t ht).trans h.2
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ f₀ t = 0 :=
    fun t ht => by rw [Manifold.mem_boundary_euclideanHalfSpace_iff, hγ₀ t ht]
  have ht : ∀ t ∈ Icc (0 : ℝ) 1, f₀ t = 0 →
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) t (1 : ℝ) ∈
        Manifold.boundaryTangentSpace (𝓡∂ 2) (γ t) ↔ deriv f₀ t = 0) := fun t ht h => by
    rw [← hv₀ t ht]
    exact mem_boundaryTangentSpace_iff ((hb t ht).2 h) _
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  constructor
  · intro h
    have hz : ∀ t ∈ Icc (0 : ℝ) 1, f₀ t = 0 ↔ t = 0 ∨ t = 1 := fun t ht =>
      (hb t ht).symm.trans (h.mem_boundary_iff t ht)
    exact ⟨fun t ht => (hne t ht).1 (h.mfderivWithin_ne_zero t ht), hz,
      fun e => h.notMem_boundaryTangentSpace 0 (.inl rfl) ((ht 0 m0 ((hz 0 m0).2 (.inl rfl))).2 e),
      fun e => h.notMem_boundaryTangentSpace 1 (.inr rfl) ((ht 1 m1 ((hz 1 m1).2 (.inr rfl))).2 e)⟩
  · rintro ⟨h1, hz, h3, h4⟩
    refine ⟨hs, fun t ht => (hne t ht).2 (h1 t ht), fun t ht => (hb t ht).trans (hz t ht), ?_⟩
    rintro t (rfl | rfl)
    · exact fun e => h3 ((ht 0 m0 ((hz 0 m0).2 (.inl rfl))).1 e)
    · exact fun e => h4 ((ht 1 m1 ((hz 1 m1).2 (.inr rfl))).1 e)

end Published2.ProperArc
