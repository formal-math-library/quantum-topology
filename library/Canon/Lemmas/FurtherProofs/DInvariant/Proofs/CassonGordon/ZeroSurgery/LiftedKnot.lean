import Canon.Lemmas.Knot.TubeProduct
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The lift of a knot to a smooth cyclic branched cover

Over each point of the branch knot lies exactly one point of the cover, so the knot lifts to a
knot, which is smooth as it is the axis of the branching charts.  A tube of a knot, read on the
product of the circle and the plane, is an open embedding whose core is the knot.

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.circleTubeMap`: a tube on `S¹ × ℂ`.
-/

open scoped Manifold ContDiff Topology

open Metric Set Filter Topology

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Tube

open _root_.Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1}

/-- The parametrisation of a tube of a knot on the product of the circle and the plane. -/
def circleTubeMap (T : Tube L) : C(Circle × ℂ, M) :=
  ⟨fun q => T.circleMap 0 ((AddCircle.homeomorphCircle').symm q.1, q.2),
    (T.continuous_circleMap 0).comp
      (((AddCircle.homeomorphCircle').symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩

/-- The tube at an angle and a disc coordinate. -/
theorem circleTubeMap_exp (T : Tube L) (t : ℝ) (w : ℂ) :
    T.circleTubeMap (Circle.exp t, w) = T 0 (t, w) := by
  have h : (AddCircle.homeomorphCircle').symm (Circle.exp t) = (t : AddCircle (2 * Real.pi)) :=
    (AddCircle.homeomorphCircle').symm_apply_eq.2 (Real.Angle.toCircle_coe t).symm
  change T.circleMap 0 ((AddCircle.homeomorphCircle').symm (Circle.exp t), w) = _
  rw [h, circleMap_coe]

/-- The tube is an open embedding. -/
theorem isOpenEmbedding_circleTubeMap (T : Tube L) : IsOpenEmbedding T.circleTubeMap :=
  (T.isOpenEmbedding_circleMap 0).comp
    ((AddCircle.homeomorphCircle').symm.prodCongr (Homeomorph.refl ℂ)).isOpenEmbedding

/-- The tube meets the knot in its core. -/
theorem circleTubeMap_notMem_carrier_iff (T : Tube L) (q : Circle × ℂ) :
    T.circleTubeMap q ∈ L.carrierᶜ ↔ q.2 ≠ 0 := by
  obtain ⟨u, w⟩ := q
  rw [← Circle.exp_arg u, circleTubeMap_exp]
  constructor
  · rintro h rfl
    exact h (mem_iUnion.2 ⟨0, _, (T.core 0 _).symm⟩)
  · intro hw h
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    exact hw (T.injective (((T.core i s).trans hs).symm)).2.1

/-- The knot lies in the tube. -/
theorem carrier_subset_range_circleTubeMap (T : Tube L) : L.carrier ⊆ range T.circleTubeMap := by
  intro x hx
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
  exact ⟨(Circle.exp s, 0), by rw [circleTubeMap_exp, T.core, Subsingleton.elim i 0]⟩

end Tube

end FurtherProofs.DInvariant.Knot
