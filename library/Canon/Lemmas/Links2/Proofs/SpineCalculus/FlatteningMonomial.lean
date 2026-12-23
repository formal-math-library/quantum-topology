import Canon.Lemmas.SpineCalculus.OneLoop.FlatteningMonomial
import Canon.Published2.FlatteningMonomial

/-!
# The flattening monomial

## Main statements

* `Published2.Links.SpineCalculus.flatteningMonomial_eq`: the monomial that the proofs on the
  one-loop invariant attach to a flattening is the official one.
-/

namespace Published2.Links.SpineCalculus

/-- **The flattening monomial.** For a triangulation with the shapes `z`, the monomial that the
proofs compute from a flattening is the official flattening monomial. -/
theorem flatteningMonomial_eq {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M)
    (z : T.Tet → ℂ) (f : T.Tet → Fin 3 → ℤ) :
    _root_.SpineCalculus.OneLoop.flatteningMonomial T z f = Published2.flatteningMonomial z f := by
  simp only [_root_.SpineCalculus.OneLoop.flatteningMonomial, Published2.flatteningMonomial,
    one_div]

end Published2.Links.SpineCalculus
