/-
The number of solutions satisfies the law of existence.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Solutions
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ZeroIndex

/-!
# The law of existence for the number of solutions

## Main definition

* `FurtherProofs.PropertyP.chargeShift X`: the difference between the charge of the solutions
  which are counted and the number of the insertions.

## Main result

* `FurtherProofs.PropertyP.countsSolutions_number`
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold Function MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The difference between the charge of the connections with index `2 n` and the number `n`. -/
def chargeShift (X : TwistedSpace) : ℝ :=
  -((deformationOperator X.isTwist (isConnection_zero _)
    (memLp_deformationPotential_zero X)).toLinearMap.index : ℝ) / 2

/-- **The law of existence** for the number of solutions. -/
theorem countsSolutions_number : CountsSolutions number chargeShift where
  part {X Y f} _ hf hs := by
    rintro ⟨K, hK, hfK⟩
    rw [chargeShift, chargeShift, hf.index_zero_eq hs hK hfK]
  exists_solution {X l} hX hl hn P hP r S hS W hW U O hU hO hd κ _ b γ w hw ε hε T := by
    obtain ⟨A, A₀, x, hA, ⟨hn, hA₀, D, hD, hi⟩, hx⟩ :=
      exists_isSolutionUpTo hX hl hn hP hS hW hU hO hd hw hε T
    refine ⟨A, x, hA, ?_, hx⟩
    obtain ⟨c, hc⟩ := TwistedSpace.exists_index_trivial_eq hX.1
    rw [hn.charge_eq X.isExhaustion hA.isConnection hA₀.isConnection hA.integrable
      hA₀.integrable_energyDensity]
    have h0 : charge X.isLocalFrameOn (0 : Fin 4 → X → ℍ[ℝ]) = 0 := by
      simp [charge, chargeDensity, curvature_zero]
    have h1 := hc (isTrivialFarOut_zero X) (isLinearization_deformationOperator X.isTwist
      (isConnection_zero _) (memLp_deformationPotential_zero X))
    have h2 := hc hA₀ hD
    rw [hi] at h2
    rw [h0] at h1
    rw [chargeShift, h1]
    push_cast at h2
    linarith

end FurtherProofs.PropertyP
