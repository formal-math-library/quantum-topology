/-
The smooth structure of the loop group.
-/
import Canon.FurtherTheory.BanachLoopGroup
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.Pointwise

/-!
# The smooth structure of the loop group

The loops in a compact Lie group `G` have one smooth structure modelled on the loop algebra for
which a map into the loops is smooth exactly when its composites with the smooth functions on `G`
are.  This is the structure of the Banach Lie group of loops.

## Main results

* `FurtherTheory.BanachLoopGroup.contMDiff_equiv_iff`: the smooth maps into the loops determine the
  smooth structure.
-/

open LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.BanachLoopGroup

attribute [local instance] BanachLieGroup.topologicalSpace BanachLieGroup.chartedSpace

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)]

/-- **The smooth structure of the loop group is given by its smooth maps**: a Banach Lie group whose
elements are the loops has this structure exactly when the smooth maps into it are those whose
composites with the smooth functions on `G` are smooth. -/
theorem contMDiff_equiv_iff (H : BanachLieGroup (LoopAlgebra E s))
    (e : H.carrier ≃ (BanachLoopGroup E G s).carrier) :
    ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ e ∧
        ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞ e.symm ↔
      ∀ (P N : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace N]
        [ChartedSpace P N] (φ : N → H.carrier), ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
          ∀ (f : G → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f),
            ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra ℝ s) ∞ fun p => SobolevLoop.comp (e (φ p)) f hf := by
  refine ⟨fun ⟨h, h'⟩ P N _ _ _ _ φ => ?_, fun h => ⟨?_, ?_⟩⟩
  · rw [← LoopGroup.contMDiff_iff_forall_real (φ := fun p => e (φ p))]
    exact ⟨h.comp, fun hφ => (h'.comp hφ).congr fun p => (e.symm_apply_apply _).symm⟩
  · exact LoopGroup.contMDiff_iff_forall_real.2 ((h _ _ id).1 contMDiff_id)
  · exact (h _ _ _).2 fun f hf => (LoopGroup.contMDiff_iff_forall_real.1 contMDiff_id f hf).congr
      fun γ => by rw [e.apply_symm_apply]; rfl

end FurtherTheory.BanachLoopGroup
