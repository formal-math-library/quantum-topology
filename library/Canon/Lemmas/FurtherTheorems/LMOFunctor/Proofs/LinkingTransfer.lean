/-
Loops in space with linking number one or minus one link as cores of leaves.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LinkedCores
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedFamily

/-!
# Linked loops from linking numbers

The two loops which a cut edge leaves in a copy of space link with a sign as soon as the integral of
Gauss of the one and the other is `4π` times that sign.

## Main results

* `FurtherTheorems.LMOFunctor.linksWith_of_linkingIntegral`: `LinksWith` from the integral of Gauss.
-/

open FiniteTypeFoundations

namespace FurtherTheorems.LMOFunctor

/-- Two loops in space whose linking number is the sign `ε` link with the sign `-ε` as the cores of
leaves, since the meridian of a leaf runs backwards round its core. -/
theorem linksWith_of_linkingIntegral {k : Bool → Circle → Space} {ε : ℤˣ}
    (hk : ∀ b, ContDiff ℝ 1 fun t : ℝ => k b (Circle.exp t))
    (hne : ∀ z z', k true z ≠ k false z')
    (h : Knot.linkingIntegral (fun t => k true (Circle.exp t)) (fun t => k false (Circle.exp t)) =
      4 * Real.pi * (ε : ℤ)) : LinksWith k (-ε) := by
  intro g f n M P J hJ s₀ s φ β hφ hinj hor hcore γ γ₀ hγ hγ₀
  have h' : Knot.linkingIntegral (fun t => k (!β) (Circle.exp t)) (fun t => k β (Circle.exp t)) =
      4 * Real.pi * (ε : ℤ) := by
    cases β
    · exact h
    · exact (Knot.linkingIntegral_symm (hk false) (hk true) fun _ _ e => hne _ _ e.symm).trans h
  rw [circleClass_core_eq_smul hJ hφ.contMDiff hinj hor (fun z => (hcore z).1)
    (fun z => (hcore z).2) hγ hγ₀, Knot.lk, Knot.integral_det_eq_linkingIntegral, h',
    mul_div_cancel_left₀ _ (by positivity), round_intCast, Units.val_neg]

end FurtherTheorems.LMOFunctor
