/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ConformalBlock.Propagation.Reindex
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.FurtherProofs.LevelVacua.GenusZero.ThreePoint

/-!
# The conformal blocks at three points of the sphere

## Main results

* `FurtherNotions.FusionRing.finrank_conformalBlocks_fin_three`: the dimension of the conformal blocks
  at three numbered points is the number of the fusion forms.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT LieAlgebra Module LevelVacua FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions.FusionRing

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- **Three numbered points of a sphere.** -/
theorem finrank_conformalBlocks_fin_three (D : LevelData) (hX : Surface.IsOfType X 0 0 0)
    (P : InsertionData X (Fin 3)) (a x y : D.Label) :
    finrank ℂ (conformalBlocks P fun i => D.rep (![a, x, D.dual y] i)) =
      finrank ℂ (AffineDatum.fusionForms (topAction (D.rep a)) x y) := by
  have hX0 : RiemannSurface.holomorphicOneForms X = ⊥ :=
    Submodule.finrank_eq_zero.1 (FloerAnalysis.Diag.finrank_holomorphicOneForms_of_isOfType hX)
  let f : Option (Option Unit) → Fin 3 := fun i => i.elim 0 fun i => i.elim 2 fun _ => 1
  have hf : Function.Bijective f := by decide
  let E : Option (Option Unit) ≃ Fin 3 := Equiv.ofBijective f hf
  obtain ⟨E', -⟩ := exists_conformalBlocks_equiv_reindex
    (fun i => D.rep (![a, x, D.dual y] i)) E P
  rw [← E'.finrank_eq, ← finrank_conformalBlocks_three D hX0 (P.reindex E)]
  refine congrArg (fun lab : Option (Option Unit) → D.Label =>
    finrank ℂ (conformalBlocks (P.reindex E) fun k => D.rep (lab k))) (funext fun k => ?_)
  rcases k with _ | _ | _ <;> rfl

end FurtherNotions.FusionRing
