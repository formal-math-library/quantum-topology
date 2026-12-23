/-
Framed links over a set of parameters.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.EmbeddedFamily
import Canon.Published2.FramedCurve.Link

/-!
# Bands over a set of parameters and framed links

The proofs about families of framed links ask, at the parameters in a set `K`, for the independence
and the injectivity of a framed link (`Canon.Skein.IsBandOn`).  For smooth closed curves these are
the conditions of the official framed links over a set of parameters.

## Main result

* `Published2.Links.FramedCurve.isFramedLinkOn_iff`.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.FramedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **Bands over a set of parameters are framed links there.** Curves of tangent vectors are an
official framed link of period one over the parameters in `K`, on all the circles, exactly when they
are closed, smooth at these parameters and a band over `K` in the sense of the proofs. -/
theorem isFramedLinkOn_iff {b : Fin n → ℝ → TangentBundle I M} {K : Set ℝ} :
    Published2.FramedCurve.IsFramedLinkOn I 1 b (univ ×ˢ K) ↔
      (∀ i, Function.Periodic (b i) 1) ∧
        (∀ i, ∀ t ∈ K, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (b i) t) ∧ Canon.Skein.IsBandOn b K := by
  refine and_congr_right fun _ => ⟨fun h => ⟨fun i t ht => (h.1 (i, t) ⟨mem_univ i, ht⟩).1,
    fun i t ht => (h.1 (i, t) ⟨mem_univ i, ht⟩).2, fun i j s hs t ht e => ?_⟩, fun h =>
    ⟨fun p hp => ⟨h.1 _ _ hp.2, h.2.independent _ _ hp.2⟩, fun p hp q hq e => ?_⟩⟩
  · obtain ⟨hij, k, hk⟩ := h.2 (i, s) ⟨mem_univ i, hs⟩ (j, t) ⟨mem_univ j, ht⟩ e
    exact ⟨hij, k, by linarith⟩
  · obtain ⟨hij, k, hk⟩ := h.2.injective _ _ _ hp.2 _ hq.2 e
    exact ⟨hij, k, by linarith⟩

end Published2.Links.FramedCurve
