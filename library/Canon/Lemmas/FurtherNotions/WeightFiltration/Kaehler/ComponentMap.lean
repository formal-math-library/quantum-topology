/-
Regular maps between the components of smooth projective varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Component
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure

/-!
# Regular maps between components

The changes of charts of a component of a smooth projective variety are holomorphic.  A regular map
is smooth on each component, with complex linear derivatives.

## Main results

* `FurtherNotions.WeightFiltration.commutesWithCharts_complexStructure`.
* `FurtherNotions.WeightFiltration.contMDiff_component`,
  `FurtherNotions.WeightFiltration.mfderiv_complexStructure`: regular maps are holomorphic.
-/

open Module Module.Grassmannian Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

attribute [local irreducible] realCoordinates

variable {X Y : SmoothProjectiveVariety} {c : ConnectedComponents X.points}
  {c' : ConnectedComponents Y.points}

/-- The changes of charts of a component are holomorphic. -/
theorem commutesWithCharts_complexStructure :
    CommutesWithCharts (complexStructure (componentDim X c)) (Component X c) := by
  intro x y z hx hy v
  rw [extChartAt_source] at hx hy
  have hzy : (id : Component X c → Component X c) ((realChart x).symm (realChart x z)) ∈
      (realChart y).source := by
    rw [(realChart x).left_inv hx]
    exact hy
  have h := (contDiffAt_realChart hasHolomorphicRows_id continuous_id (f := id) (fun _ => rfl) x y
    ((realChart x).map_source hx) hzy).2 v
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact h

section Map

variable {F : X.points → Y.points} {f : Component X c → Component Y c'}

/-- A map of components is continuous if it is the restriction of a continuous map of the varieties.
-/
theorem continuous_component (hF : Continuous F) (hf : ∀ x, (f x).toPoint = F x.toPoint) :
    Continuous f := by
  rw [Component.isOpenEmbedding_toPoint.continuous_iff]
  exact (hF.comp Component.isOpenEmbedding_toPoint.continuous).congr fun x => (hf x).symm

/-- A regular map is smooth on the components. -/
theorem contMDiff_component (hF : IsRegularPairMap _ _ F) (hf : ∀ x, (f x).toPoint = F x.toPoint) :
    ContMDiff (𝓡 (2 * componentDim X c)) (𝓡 (2 * componentDim Y c')) ∞ f := by
  have hFc := FurtherTheory.continuous_of_isRegularPairMap hF
  intro x
  refine contMDiffAt_iff.2 ⟨(continuous_component hFc hf).continuousAt, ?_⟩
  refine ((contDiffAt_realChart (hasHolomorphicRows_of_isRegularPairMap hF) hFc hf x (f x)
    ((realChart x).map_source (mem_chart_source _ x)) ?_).1).contDiffWithinAt
  rw [(realChart x).left_inv (mem_chart_source _ x)]
  exact mem_chart_source _ (f x)

/-- The derivatives of a regular map are complex linear. -/
theorem mfderiv_complexStructure (hF : IsRegularPairMap _ _ F)
    (hf : ∀ x, (f x).toPoint = F x.toPoint) (x : Component X c)
    (v : EuclideanSpace ℝ (Fin (2 * componentDim X c))) :
    mfderiv (𝓡 (2 * componentDim X c)) (𝓡 (2 * componentDim Y c')) f x (complexStructure _ v) =
      (complexStructure _ (mfderiv (𝓡 (2 * componentDim X c)) (𝓡 (2 * componentDim Y c')) f x v) :
        EuclideanSpace ℝ (Fin (2 * componentDim Y c'))) := by
  have hFc := FurtherTheory.continuous_of_isRegularPairMap hF
  have h := (contDiffAt_realChart (hasHolomorphicRows_of_isRegularPairMap hF) hFc hf x (f x)
    ((realChart x).map_source (mem_chart_source _ x)) (by
      rw [(realChart x).left_inv (mem_chart_source _ x)]
      exact mem_chart_source _ (f x))).2 v
  have hm : MDifferentiableAt (𝓡 (2 * componentDim X c)) (𝓡 (2 * componentDim Y c')) f x :=
    (contMDiff_component hF hf).mdifferentiable (by simp) x
  rw [hm.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact h

end Map

end FurtherNotions.WeightFiltration
