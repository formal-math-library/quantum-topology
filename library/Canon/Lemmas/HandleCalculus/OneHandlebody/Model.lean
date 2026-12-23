/-
The model 1-handlebody as a smooth manifold with boundary.
-/
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.RegularSublevelChart

/-!
# The model 1-handlebody as a manifold with boundary

`Trisection.model k` is a regular sublevel set, hence a smooth manifold with boundary whose
inclusion in `ℝ⁴` is a smooth embedding.

## Main results

* `HandleCalculus.OneHandlebody.chartedSpace`, `HandleCalculus.OneHandlebody.isManifold`: the
  smooth structure.
* `HandleCalculus.OneHandlebody.isSmoothEmbedding_val`: the inclusion is a smooth embedding.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.OneHandlebody

open Manifold

/-- Each point of the model has a parametrisation by the half-space. -/
theorem exists_domainChart (k : ℕ) (x : Trisection.model k) :
    ∃ c : DomainChart (𝓡∂ 4) (Trisection.model k),
      (x : EuclideanSpace ℝ (Fin 4)) ∈ c.source := by
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  rcases (Model.mem_model_iff.1 x.2).lt_or_eq with h | h
  · refine DomainChart.exists_of_mem_interior hV ?_
    rw [Model.interior_model]
    exact h
  · refine DomainChart.exists_of_regular hV isOpen_univ (mem_univ _)
      (Model.contDiff_height k).neg.contDiffOn ?_ fun y _ => ?_
    · rw [fderiv_fun_neg]
      exact neg_ne_zero.2 (Model.fderiv_height_ne_zero h)
    · rw [Model.mem_model_iff]
      exact neg_nonneg.symm

/-- The atlas of the model. -/
@[reducible]
def chartedSpace (k : ℕ) : ChartedSpace (EuclideanHalfSpace 4) (Trisection.model k) :=
  DomainChart.chartedSpace (exists_domainChart k)

attribute [local instance] chartedSpace

/-- The model is a smooth manifold with boundary. -/
theorem isManifold (k : ℕ) : IsManifold (𝓡∂ 4) ∞ (Trisection.model k) :=
  DomainChart.isManifold (exists_domainChart k)

/-- The inclusion of the model in `ℝ⁴` is a smooth embedding. -/
theorem isSmoothEmbedding_val (k : ℕ) :
    IsSmoothEmbedding (𝓡∂ 4) (𝓡 4) ∞
      (Subtype.val : Trisection.model k → EuclideanSpace ℝ (Fin 4)) := by
  have := isManifold k
  have : CompactSpace (Trisection.model k) := isCompact_iff_compactSpace.1 (Model.isCompact_model k)
  exact Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (DomainChart.contMDiff_val (exists_domainChart k)) Subtype.val_injective
    (DomainChart.injective_mfderiv_val (exists_domainChart k))

end HandleCalculus.OneHandlebody
