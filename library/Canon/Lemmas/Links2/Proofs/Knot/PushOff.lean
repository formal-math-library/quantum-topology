import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Published2.PushOff

/-!
# Push-offs of one component

The proofs push one component of a link off itself along a tube, `Knot.Tube.pushOff`; the official
notion pushes off all components together.

## Main result

* `pushOff_eq_component`: the first is a component of the second.
-/

open scoped Manifold

namespace Published2.Links.PushOff

/-- **The push-off of the `i`-th component is the `i`-th component of the official push-off**, for
every tube and all points to which the components are pushed. -/
theorem pushOff_eq_component {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    (w : Fin n → ℂ) (i : Fin n) :
    T.pushOff i (w i) = (Published2.PushOff.pushOff T w).component i :=
  rfl

end Published2.Links.PushOff
