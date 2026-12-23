import Canon.Lemmas.Gauge.TorsionExistence.LocalFrames
import Canon.Published2.GaugeTheory.ParallelFrame

/-!
# Parallel frames of the adjoint bundle

The proofs use orthonormal parallel frames of the adjoint bundle on any set of points near which
they are smooth.  On open sets they are the official ones.

## Main results

* `Published2.Links.Gauge.isParallelFrameOn_iff`: the two notions agree on open sets.
-/

namespace Published2.Links.Gauge

open _root_.Gauge
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- **Parallel frames.**  On an open set the orthonormal parallel frames of the proofs are the
official ones. -/
theorem isParallelFrameOn_iff {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {U : Set M}
    {e : Fin r → M → 𝔸} : GaugeTheory.IsParallelFrameOn A B U e ↔
      IsOpen U ∧ IsParallelFrameOn A B U e := by
  constructor
  · intro h
    have hort : ∀ x ∈ U, ∀ i j, B (e i x) (e j x) = if i = j then 1 else 0 := fun x hx i j => by
      split_ifs with hij
      · rw [hij, h.apply_self x hx]
      · exact h.apply_ne x hx i j hij
    refine ⟨h.isOpen, fun i x hx => (h.contMDiffOn i).contMDiffAt (h.isOpen.mem_nhds hx),
      fun i x hx => h.span_eq x hx ▸ Submodule.subset_span ⟨i, rfl⟩, fun i x hx v => ?_, hort,
      fun x hx Y hY => ?_⟩
    · have := h.parallel i x hx v
      rw [add_eq_zero_iff_eq_neg, neg_sub] at this
      exact this
    · rw [← h.span_eq x hx] at hY
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hY
      simp [hort x hx]
  · rintro ⟨hU, h⟩
    refine ⟨hU, fun i x hx => (h.contMDiffAt i x hx).contMDiffWithinAt, fun i x hx v => ?_,
      fun x hx => le_antisymm ?_ ?_, fun x hx i => by simp [h.orthonormal x hx],
      fun x hx i j hij => by simp [h.orthonormal x hx, hij]⟩
    · rw [add_eq_zero_iff_eq_neg, neg_sub]
      exact h.deriv_eq i x hx v
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact h.mem_span i x hx
    · intro Y hY
      rw [← h.sum_smul_eq x hx Y hY]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Published2.Links.Gauge
