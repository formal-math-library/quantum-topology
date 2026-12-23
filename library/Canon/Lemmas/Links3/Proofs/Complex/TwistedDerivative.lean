import Canon.Lemmas.Links3.Proofs.Manifold.KahlerHodgeStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerField
import Canon.Published3.Complex.ConjugateDifferential

/-!
# The twisted exterior derivative

The proof of the Kähler identities conjugates the exterior derivative of fields of forms on `ℂ^d` by
the complex structure.  This is the official operator `d^c`.

## Main result

* `Published3.Links.TwistedDerivative.alternating_twistD`: the two operators agree in every degree.
-/

open HodgeRiemann HodgeRiemann.Form

namespace Published3.Links.TwistedDerivative

open CoordinateForms KahlerHodgeStar

/-- **The twisted exterior derivative is `d^c`**: for a field `f` of forms that is differentiable at
`z`, the alternating forms of the twisted derivative are the values of `d^c` on those of `f`. -/
theorem alternating_twistD {d : ℕ} {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ f z) (q : ℕ) :
    alternating (q + 1) (twistD f z) = dc (fun z => alternating q (f z)) z := by
  have hJ : (fun y => alternating q (J d (f y))) =
      scaleArguments Complex.I fun y => alternating q (f y) :=
    funext fun y => ContinuousAlternatingMap.ext fun v => alternating_pullback _ (f y) v
  have h := alternating_extD (fun (_ : Unit) y => J d (f y)) () z
    ((J d).toLinearMap.toContinuousLinearMap.differentiableAt.comp z hf) q
  rw [hJ] at h
  refine ContinuousAlternatingMap.ext fun v => (alternating_pullback _ _ v).trans ?_
  exact congrArg (fun η : (Fin d → ℂ) [⋀^Fin (q + 1)]→L[ℝ] ℝ => η (-Complex.I • v)) h

end Published3.Links.TwistedDerivative
