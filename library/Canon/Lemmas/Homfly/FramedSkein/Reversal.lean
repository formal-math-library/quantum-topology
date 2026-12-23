/-
Families of bands run backwards.
-/
import Canon.Lemmas.Skein.BandLengthwise

/-!
# Families of bands run backwards

## Main results

* `Skein.IsBandFamily.comp_reverse`: the bands `(s, t) ↦ b i (-s, t)` of a family form a family.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Running all the bands of a family backwards gives a family of bands. -/
theorem IsBandFamily.comp_reverse {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsBandFamily I fun i p => b i (-p.1, p.2) := by
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => hb.2.2.2.2 i _ t ht⟩
  · exact (hb.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_fst.neg.prodMk contDiff_snd))
  · show b i (-(s + 1), t) = b i (-s, t)
    rw [show -(s + 1) = -s - 1 by ring, ← hb.2.1 i (-s - 1) t, sub_add_cancel]
  · exact injective_mfderiv_comp_of_injective (g := fun q : ℝ × ℝ => (-q.1, q.2)) (hb.1 i) (s, t)
      (differentiable_fst.neg.prodMk differentiable_snd).differentiableAt
      (hb.2.2.1 i (-s) t ht)
      (injective_fderiv_prodMap_id differentiableAt_id.neg (by simp))
  · obtain ⟨hij, htt, k, hk⟩ := hb.2.2.2.1 i j (-s) t (-s') t' ht ht' heq
    exact ⟨hij, htt, -k, by push_cast; linarith⟩

end Skein
