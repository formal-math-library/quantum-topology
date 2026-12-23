/-
Lemmas of `Double`, with lighter imports.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel

/-!
# The double of a filling with the reflected height

The lemmas of `Manifold.Rokhlin.Double` that the proofs of the Floer groups use.

## Main results

* `Canon.isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt'`
-/

noncomputable section

open Set Function Filter Topology

open scoped Manifold ContDiff

namespace Canon

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {g : N → ℝ} {x : M}

/-- A point is non-degenerate critical when it is so after composing with a local
diffeomorphism. -/
theorem isNondegenerateCriticalPoint_of_comp_isLocalDiffeomorphAt'
    (hφ : IsLocalDiffeomorphAt I J ∞ φ x) (hint : J.IsInteriorPoint (φ x))
    (hg : ContMDiffAt J 𝓘(ℝ, ℝ) 2 g (φ x))
    (h : IsNondegenerateCriticalPoint I (g ∘ φ) x) :
    IsNondegenerateCriticalPoint J g (φ x) := by
  have hc := (MorseTransfer.isCriticalPoint_comp_iff hφ
    (hg.mdifferentiableAt (by simp))).1 h.2.2.1
  refine ⟨hint, hg, hc, fun u hu => ?_⟩
  let e := hφ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J φ x v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hφ (by simp)) v
  obtain ⟨u, rfl⟩ := e.surjective u
  refine (congrArg e (h.2.2.2 u fun v => ?_)).trans (map_zero e)
  refine (MorseTransfer.chartHessian_comp hφ hint hg hc u v).trans ?_
  exact (congrArg₂ (fun a b : E' => chartHessian J g (φ x) a b) (he u) (he v)).symm.trans (hu _)

end Transfer

end Canon

end
