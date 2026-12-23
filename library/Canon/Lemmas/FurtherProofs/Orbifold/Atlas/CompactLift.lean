/-
Maps to a branched double cover.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots

/-!
# Maps to a branched double cover

A compact branched double cover consists of the square roots of the values of a function.  Each
other manifold on which the function has a square root is mapped to it.

## Main result

* `FurtherProofs.Orbifold.exists_lift_of_isRootAt`: the map is a local diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [IsManifold I' ∞ N'] [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ M]
  {p : N → M} {p' : N' → M} {f : M → ℂ} {w : N → ℂ} {w' : N' → ℂ} {σ : N → N'}

/-- A continuous map over the identity which keeps the square roots is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_lift {y : N} (h : IsRootAt I J p f w y)
    (h' : IsRootAt I' J p' f w' (σ y)) (hσ : ContinuousAt σ y) (hp : ∀ y, p' (σ y) = p y)
    (hw : ∀ y, w' (σ y) = w y) (hE : finrank ℝ E = finrank ℝ F) (hE' : finrank ℝ E' = finrank ℝ F)
    (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f)
    (hs : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y))) :
    IsLocalDiffeomorphAt I I' ∞ σ y := by
  have hd := hf.mdifferentiable (by simp)
  by_cases h0 : f (p y) = 0
  · obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hs h0)
    obtain ⟨t, ht, ht0⟩ := exists_coordinates hm (hs h0)
    rw [← hp y] at ht ht0
    refine .of_comp_left hσ (h'.isLocalDiffeomorphAt (hE'.trans hm) (hd _) ht ht0) ?_
    rw [hp y] at ht ht0
    rw [show (fun u => (w' u, (t ∘ p') u)) ∘ σ = fun u => (w u, (t ∘ p) u) from
      funext fun u => Prod.ext (hw u) (congrArg t (hp u))]
    exact h.isLocalDiffeomorphAt (hE.trans hm) (hd _) ht ht0
  · refine .of_comp_left hσ (h'.isLocalDiffeomorphAt_proj hE' (hd _) (by rwa [hp y])) ?_
    rw [show p' ∘ σ = p from funext hp]
    exact h.isLocalDiffeomorphAt_proj hE (hd _) h0

/-- **The lifting property** of a compact branched double cover. -/
theorem exists_lift_of_isRootAt [CompactSpace N'] [T2Space M] (h : ∀ y, IsRootAt I J p f w y)
    (h' : ∀ z, IsRootAt I' J p' f w' z) (hu : ∀ x u, u ^ 2 = f x → ∃! z, p' z = x ∧ w' z = u)
    (hE : finrank ℝ E = finrank ℝ F) (hE' : finrank ℝ E' = finrank ℝ F)
    (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f)
    (hs : ∀ x, f x = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f x)) :
    ∃ σ : N → N', IsLocalDiffeomorph I I' ∞ σ ∧ (∀ y, p' (σ y) = p y) ∧ ∀ y, w' (σ y) = w y := by
  choose σ hσ hσ' using fun y => (hu (p y) (w y) (h y).eventually_sq.self_of_nhds).exists
  refine ⟨σ, fun y => ?_, hσ, hσ'⟩
  have h1 : Topology.IsClosedEmbedding fun z => (p' z, w' z) := by
    refine Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun z =>
      (h' z).eventually_contMDiffAt_proj.self_of_nhds.continuousAt.prodMk
        (h' z).eventually_contMDiffAt.self_of_nhds.continuousAt) fun z z' e => ?_
    exact (hu (p' z') (w' z') (h' z').eventually_sq.self_of_nhds).unique (Prod.ext_iff.1 e)
      ⟨rfl, rfl⟩
  have h2 : ContinuousAt σ y := by
    rw [h1.isInducing.continuousAt_iff]
    refine ((h y).eventually_contMDiffAt_proj.self_of_nhds.continuousAt.prodMk
      (h y).eventually_contMDiffAt.self_of_nhds.continuousAt).congr (.of_forall fun u => ?_)
    exact Prod.ext (hσ u).symm (hσ' u).symm
  exact isLocalDiffeomorphAt_lift (h y) (h' _) h2 hσ hσ' hE hE' hf (hs _)

end FurtherProofs.Orbifold
