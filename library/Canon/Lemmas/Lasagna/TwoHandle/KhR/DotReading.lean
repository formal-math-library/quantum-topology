/-
The dot as an element of the Frobenius algebra of the unknot.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Two

/-!
# The dot in the Frobenius algebra

In `gl₂` Khovanov–Rozansky homology the round unknot has the Frobenius algebra `k[X]/(X²)`, and a
ball with a label on a disc multiplies by its label.  The class of one dot is the element `X`, so a
ball with this label is a dot.

## Main results

* `Lasagna.Theory.IsFrobeniusReading.isDot_iff`: the dot is `X`.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace Lasagna.Theory

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
  {v : KhovanovB.frobeniusAlgebra k ≃ₗ[k] ⨁ p : ℤ × ℤ, A.space roundUnknot p}

/-- **A dot is multiplication by `X`.**  A label of the round unknot is the class of one dot if and
only if it is the element `X` of the Frobenius algebra `k[X]/(X²)` as which `v` reads the homology
of the unknot.  So a ball with this label on a disc multiplies by `X`. -/
theorem IsFrobeniusReading.isDot_iff (hv : IsFrobeniusReading v) (hA : A.IsKhRTwo)
    {x : A.space roundUnknot (0, 1)} :
    A.IsDot x ↔
      v.symm (DirectSum.of (fun p => A.space roundUnknot p) (0, 1) x) = DualNumber.eps := by
  obtain ⟨-, ⟨y, hy⟩, -, hcap⟩ := hv
  have hdots {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink} (hE : E.IsCap) :
      E.HasDots {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} :=
    ⟨fun _ => hE.1, hE.2.trans (congrArg _ (Set.iUnion_const _).symm)⟩
  have hy1 : A.IsDot y := fun E hE Z hZ => by
    refine (hcap _ E Z (hdots hE) hZ (0, 1) y).trans ?_
    rw [hy]
    exact one_smul k _
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hu := unitClass_ne_zero_of_isKhRTwo hA
    obtain ⟨c, rfl⟩ := hA.hasUnlinkValues.exists_smul_eq_of_unknot _ y x (hy1.ne_zero hu)
    have hlab : v.symm (DirectSum.of (fun p => A.space roundUnknot p) (0, 1) (c • y)) =
        c • (DualNumber.eps : DualNumber k) := by
      rw [← DirectSum.lof_eq_of k, map_smul, map_smul, DirectSum.lof_eq_of]
      exact congrArg (c • ·) hy
    obtain ⟨E, hE, -⟩ := CapDiagram.exists_cap
    have hc := (hcap _ E Diagram.noBalls (hdots hE) Diagram.noBalls_carrier (0, 1) (c • y)).symm
      |>.trans (hx E hE Diagram.noBalls Diagram.noBalls_carrier)
    have hc1 : c = 1 := smul_left_injective k hu <|
      (congrArg (· • A.unitClass) (mul_one c).symm).trans <|
        (congrArg (fun z => Coalgebra.counit (R := k) z • A.unitClass) hlab).symm.trans
          (hc.trans (one_smul k _).symm)
    rw [hlab, hc1, one_smul]
  · rwa [DirectSum.of_injective (β := fun p => A.space roundUnknot p) _
      (v.symm.injective (hx.trans hy.symm))]

end Lasagna.Theory

end
