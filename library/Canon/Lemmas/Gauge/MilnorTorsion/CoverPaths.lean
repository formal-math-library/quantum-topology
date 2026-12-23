/-
The parallel transport on a covering is determined by the smooth paths.
-/
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Mathlib.Topology.Homotopy.Lifting

/-!
# Smooth paths and the parallel transport on a covering

Two points of a path connected covering space of a manifold are joined by a path with smooth image
in the manifold.  So the parallel transport of a connection on the covering, if it exists, is
determined by the holonomy along such paths.

## Main results

* `Manifold.exists_path_contMDiffOn_map`
* `Gauge.eq_of_hasHolonomyAlong_map`
-/

open scoped Manifold ContDiff
open Set

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M X : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace X]
  {p : X → M}

variable (I) in
/-- **Paths with smooth image.**  Two points of a covering space of a manifold that are joined by a
path are joined by a path with smooth image in the manifold. -/
theorem Manifold.exists_path_contMDiffOn_map (hp : IsCoveringMap p) {a b : X} (c : Path a b) :
    ∃ c' : Path a b, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c'.map hp.continuous).extend (Icc 0 1) := by
  obtain ⟨f, δ, hf, -, hδ, hom⟩ := exists_contMDiff_path_homotopic (I := I) (c.map hp.continuous)
  have h0 : (δ : C(unitInterval, M)) 0 = p a := δ.source
  have h1 : hp.liftPath δ a h0 1 = b :=
    (hp.liftPath_apply_one_eq_of_homotopicRel hom a h0 ((c.map hp.continuous).source)).trans
      ((congrFun ((hp.eq_liftPath_iff _).2 ⟨c.continuous, rfl, c.source⟩) 1).symm.trans c.target)
  refine ⟨⟨hp.liftPath δ a h0, hp.liftPath_zero _ _ _, h1⟩, hf.contMDiffOn.congr fun t ht => ?_⟩
  rw [Path.extend_apply _ ht, ← hδ ⟨t, ht⟩]
  exact congrFun (hp.liftPath_lifts δ a h0) ⟨t, ht⟩

/-- **The parallel transport on a covering is unique.**  Two functions on a path connected covering
space whose value at `b` is the holonomy along the image of every path from `e₀` to `b` with smooth
image are equal. -/
theorem Gauge.eq_of_hasHolonomyAlong_map [PathConnectedSpace X] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {A : Connection I M G} (hp : IsCoveringMap p) {e₀ : X}
    {P P' : X → 𝔸}
    (h : ∀ (b : X) (c : Path e₀ b),
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c.map hp.continuous).extend (Icc 0 1) →
        A.HasHolonomyAlong (c.map hp.continuous).extend (P b))
    (h' : ∀ (b : X) (c : Path e₀ b),
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c.map hp.continuous).extend (Icc 0 1) →
        A.HasHolonomyAlong (c.map hp.continuous).extend (P' b)) : P = P' := by
  funext b
  obtain ⟨c, hc⟩ := Manifold.exists_path_contMDiffOn_map I hp (PathConnectedSpace.somePath e₀ b)
  exact (h b c hc).unique (h' b c hc)
