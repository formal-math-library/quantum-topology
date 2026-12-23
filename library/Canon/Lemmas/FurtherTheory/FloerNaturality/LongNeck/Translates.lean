/-
The limits of the translates of a family of paths that joins two paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Translates
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Translates

/-!
# Translates of a joining family

Let a family of paths join two paths.  Seen from any sequence of times its translates subconverge to
a translate, the two paths included as the translates by infinite times.  The limit of translates is
determined by the limit of the times.

## Main results

* `FloerAnalysis.Continuation.isPathJoining_const`: a path as a family.
* `FloerAnalysis.eq_of_isTranslateLimit`: the limit of structures is unique.
* `FloerAnalysis.Continuation.IsPathJoining.isTranslateLimit`: the limit of translates.
* `FloerAnalysis.Continuation.IsPathJoining.hasTranslateLimits`: subconvergence.
-/

open Filter Set HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open FurtherProofs.FloerNaturality (HasTranslateLimits IsTranslateLimit)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The limit of translated structures is unique** on the strip. -/
theorem eq_of_isTranslateLimit
    {F : ℕ → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {τ : ℕ → ℝ}
    {G G' : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (h : IsTranslateLimit F τ G) (h' : IsTranslateLimit F τ G') {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : G z = G' z := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  set φ := chartAt E x
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ φ.source := mem_chart_source E x
  have heq := ContinuousLinearMap.ext_iff.1 (tendsto_nhds_unique (h x z hz _ (φ.map_source hx))
    (h' x z hz _ (φ.map_source hx))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v)
  have hval : ∀ H : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      chartCoeff φ H (z, φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (H z x v) := fun H => by
    simp only [chartCoeff]
    rw [φ.left_inv hx]
    exact congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x (H z x w))
      (mfderiv_symm_apply_mfderiv hφ hx v)
  rw [hval, hval] at heq
  exact (mfderiv_symm_apply_mfderiv hφ hx _).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (φ x)) heq).trans
      (mfderiv_symm_apply_mfderiv hφ hx _))

namespace Continuation

/-- A path is a family that stays at it. -/
theorem isPathJoining_const [FiniteDimensional ℝ E] {J : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) : IsPathJoining (fun _ => J) J J 0 where
  isPath _ := hJ
  eq_bot _ _ := rfl
  eq_top _ _ := rfl
  contDiffOn x₀ := (PathCoefficients.contDiffOn_coefficients hJ.2 x₀).comp contDiffOn_snd
    fun _ ha => ha.2

variable {S : ℝ → EndomorphismPath 𝓘(ℝ, E) X} {J J' : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

/-- **The limit of translates** is the translate by the limit of the times. -/
theorem IsPathJoining.isTranslateLimit (h : IsPathJoining S J J' T) {r : ℕ → EReal} {τ : ℕ → ℝ}
    {a : EReal} (ha : Tendsto (fun n => r n + (τ n : EReal)) atTop (𝓝 a)) :
    IsTranslateLimit (fun n => translates S J J' (r n)) τ (translates S J J' a) :=
  fun x z hz y hy => (h.tendsto_translates ha x hz hy).congr fun p => by
    simp only [chartCoeff, ← translates_shift]
    rfl

/-- **Translates subconverge** to translates, seen from any times. -/
theorem IsPathJoining.hasTranslateLimits (h : IsPathJoining S J J' T) (r : ℕ → EReal)
    (l : Filter (ℕ × ℝ)) :
    HasTranslateLimits l (fun n => translates S J J' (r n)) (translates S J J') := fun χ τ _ => by
  obtain ⟨a, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => r (χ n) + (τ n : EReal)) fun n => mem_univ _
  exact ⟨ψ, a, hψ, h.isTranslateLimit hlim⟩

end Continuation

end FloerAnalysis
