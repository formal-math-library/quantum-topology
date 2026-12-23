/-
The functors of formal suspension and the official shift of the Spanier–Whitehead category.
-/
import Canon.Lemmas.Topology.FormalSuspensionCategory
import Canon.Published2.SpanierWhitehead

/-!
# The functors of formal suspension

The functors `Topology.FormalSuspension.suspendFunctor m`, for all pointed spaces, and
`Topology.FiniteSpectrum.suspendFunctor m`, for finite CW complexes, are the official shifts
`(X, n) ↦ (X, n + m)`.  The isomorphism `Topology.FormalSuspension.iteratedSuspensionIso` is the
official isomorphism `(Σ^k X, n) ≅ (X, n + k)`.

## Main results

* `Published2.Links.SpanierWhitehead.suspendFunctor_eq_shift`
* `Published2.Links.SpanierWhitehead.suspendFunctor_eq_finiteShift`
* `Published2.Links.SpanierWhitehead.iteratedSuspensionIso_eq`
-/

universe u

namespace Published2.Links.SpanierWhitehead

open Published2.SpanierWhitehead

/-- The functor of formal suspension is the official shift functor on the formal suspensions of all
pointed spaces. -/
theorem suspendFunctor_eq_shift (m : ℤ) :
    Topology.FormalSuspension.suspendFunctor.{u} m = shift m :=
  rfl

/-- The functor of formal suspension of finite spectra is the official shift functor on them. -/
theorem suspendFunctor_eq_finiteShift (m : ℤ) :
    Topology.FiniteSpectrum.suspendFunctor.{u} m = finiteShift m :=
  rfl

/-- The isomorphism `(Σ^k X, n) ≅ (X, n + k)` is the official one. -/
theorem iteratedSuspensionIso_eq (X : PointedTopCat.{u}) (k : ℕ) (n : ℤ) :
    Topology.FormalSuspension.iteratedSuspensionIso X k n = iteratedSuspensionIso X k n :=
  rfl

end Published2.Links.SpanierWhitehead
