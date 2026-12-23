/-
Resolving some crossings of a link diagram.
-/
import Canon.Lemmas.Diagram.PartialResolution
import Canon.Published2.PartialResolution

/-!
# Partial resolutions

The relation `Diagram.PD.IsResolution`, in which the proofs smooth some crossings of a link diagram
one after the other, is the official `Published2.PartialResolution.IsResolvent`, for all diagrams
and all choices of smoothings.
-/

namespace Published2.Links.Diagram

open _root_.Diagram

/-- **Partial resolutions.**  Smoothing the crossings of `E` at which `s` prescribes a smoothing
leads to `R` in the sense of the proofs exactly when `R` is the official resolvent of `E` for `s`.
-/
theorem isResolution_iff {E R : PD} {s : E.Crossing → Option Bool} :
    PD.IsResolution E s R ↔ PartialResolution.IsResolvent E s R := by
  constructor <;> intro h
  · induction h with
    | done E => exact .refl fun _ => rfl
    | step c b hc _ ih => exact .resolve c b hc ih
  · induction h with
    | refl h => exact (funext h : _ = fun _ => none) ▸ .done _
    | resolve c b hc _ ih => exact .step c b hc ih

end Published2.Links.Diagram
