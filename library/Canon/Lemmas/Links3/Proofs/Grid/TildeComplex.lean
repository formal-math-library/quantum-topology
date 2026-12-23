import Canon.Lemmas.GridConcordance.Mirror.TildeFiltered
import Canon.Published3.Grid.TildeComplex

/-!
# The tilde complex of a grid diagram: two versions that agree

The rectangles that `GridConcordance.tildeComplex` counts, those with `GridConcordance.TildeCond`,
are the empty rectangles in which every `O` has the official multiplicity zero, and the complex is
the official filtered complex.

## Main results

* `Published3.Links.Grid.tildeCond_iff_oMultiplicity`
* `Published3.Links.Grid.tildeComplex_eq`
-/

namespace Published3.Links.Grid

variable {n : ℕ} (G : _root_.Grid.Diagram n)

/-- **Rectangles without `O`.** An empty rectangle is counted by the tilde complex exactly when
every `O` has multiplicity zero in its chain. -/
theorem tildeCond_iff_oMultiplicity (r : _root_.Grid.EmptyRectB n) :
    GridConcordance.TildeCond G r ↔ ∀ i, Published3.Grid.oMultiplicity G r.rect.chain i = 0 :=
  Iff.rfl

/-- **The tilde complex.** The two filtered complexes are equal: they have the same generators,
gradings, levels and differential. -/
theorem tildeComplex_eq : GridConcordance.tildeComplex G = Published3.Grid.tildeComplex G :=
  rfl

end Published3.Links.Grid
