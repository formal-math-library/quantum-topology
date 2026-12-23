/-
The loop run several times is represented by the power.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop

/-!
# Powers of free loops

## Main results

* `FundamentalGroup.representsLoop_zpow`: a power represents the loop run that many times.
-/

open Topology

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A power represents the loop run that many times. -/
theorem representsLoop_zpow {x : X} {a : FundamentalGroup X x} {γ : C(Circle, X)}
    (ha : RepresentsLoop a γ) (n : ℤ) :
    RepresentsLoop (a ^ n) (γ.comp ⟨fun u : Circle => u ^ n, continuous_zpow n⟩) := by
  let cc : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hn : RepresentsLoop (cc ^ n) (⟨fun u : Circle => u ^ n, continuous_zpow n⟩ :
      C(Circle, Circle)) := by
    rw [Circle.representsLoop_iff, Circle.degree_zpow, map_zpow]
    refine (congrArg (· ^ n) Circle.fundamentalGroupEquiv_circleClass_id).trans ?_
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  obtain ⟨q, hq⟩ := ha
  rw [← representsLoop_mulEquivOfPath_iff q, map_zpow, hq]
  have h := hn.map γ
  rw [map_zpow] at h
  exact h

end FundamentalGroup
