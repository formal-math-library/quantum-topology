/-
The solid torus and its core circle.
-/
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The solid torus and its core

The solid torus is the product `Circle × D` of the circle and the closed unit disc `D` of the
complex plane, a compact 3-manifold with boundary a torus.  Its fundamental group is infinite
cyclic, by the winding number of the circle coordinate, and its core circle `z ↦ (z, 0)` is an
embedded circle of winding number one.

* `CircleDisc.core`: the core circle.
* `CircleDisc.isEmbedding_core`: the core is an embedded circle.
* `CircleDisc.groupEquiv x₀`: the fundamental group is infinite cyclic.
* `CircleDisc.groupEquiv_of_representsLoop_core`: an element representing the core has winding
  number one.
-/

open FundamentalGroup

namespace CircleDisc

/-- The closed unit disc of the complex plane is simply connected. -/
instance simplyConnectedSpace_disc : SimplyConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  SimplyConnectedSpace.ofContractible _

/-- The core circle `z ↦ (z, 0)` of the solid torus. -/
noncomputable def core : C(Circle, Circle × Metric.closedBall (0 : ℂ) 1) :=
  ⟨fun z => (z, ⟨0, by simp⟩), by fun_prop⟩

/-- The core is an embedded circle in the solid torus. -/
theorem isEmbedding_core : Topology.IsEmbedding core :=
  (core.continuous.isClosedEmbedding fun _ _ h => congrArg Prod.fst h).isEmbedding

/-- The fundamental group of the solid torus is infinite cyclic: a class goes to the winding
number of its circle coordinate. -/
noncomputable def groupEquiv (x₀ : Circle × Metric.closedBall (0 : ℂ) 1) :
    FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ ≃* Multiplicative ℤ :=
  homeoCircleProdEquiv (Homeomorph.refl _) x₀

/-- An element of the fundamental group of the solid torus that represents the core circle has
winding number one. -/
theorem groupEquiv_of_representsLoop_core {x₀ : Circle × Metric.closedBall (0 : ℂ) 1}
    {g : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀}
    (h : RepresentsLoop g core) : groupEquiv x₀ g = Multiplicative.ofAdd 1 := by
  have h1 := h.homeoCircleProdEquiv_eq (Homeomorph.refl _)
  have e : (ContinuousMap.fst.comp
      ((Homeomorph.refl (Circle × Metric.closedBall (0 : ℂ) 1) :
        C(Circle × Metric.closedBall (0 : ℂ) 1, Circle × Metric.closedBall (0 : ℂ) 1)))).comp
      core = ContinuousMap.id Circle := by
    ext z
    rfl
  rw [e, Circle.degree_id] at h1
  exact h1

end CircleDisc
