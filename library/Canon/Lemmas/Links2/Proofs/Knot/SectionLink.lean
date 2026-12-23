/-
The link of the sections of a tube is the official push-off of a link.
-/
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Published2.PushOff

/-!
# Push-offs of a link

For a tubular neighbourhood `T` of a link the slides of handles use the link `T.sectionLink w` of
the curves `t ↦ T k (t, w k)`.  It is the official push-off of the link along `T` to the points
`w k`.

## Main results

* `Published2.Links.PushOff.sectionLink_eq_pushOff`
-/

open scoped Manifold

namespace Published2.Links.PushOff

/-- **The link of the sections of a tube is the push-off**, for every tubular neighbourhood of a
link in a 3-manifold and all points of its discs. -/
theorem sectionLink_eq_pushOff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) (w : Fin n → ℂ) : T.sectionLink w = Published2.PushOff.pushOff T w :=
  rfl

end Published2.Links.PushOff
