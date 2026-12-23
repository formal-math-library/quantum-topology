import Canon.Lemmas.Gauge.VectorSpace
import Canon.Published2.GaugeTheory.OneForm

/-!
# Connections on a normed space given by one-forms

`Gauge.Connection.ofContDiff` makes a connection on the trivial bundle over a normed space from a
smooth one-form with values in the Lie algebra.  It is `Published2.GaugeTheory.ofOneForm`, for all
one-forms and all groups of matrices.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory

/-- The two connections of a one-form are equal. -/
theorem ofContDiff_eq_ofOneForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝔸 : Type*}
    [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} (a : E → E →L[ℝ] 𝔸) (ha : ContDiff ℝ ∞ a)
    (hG : ∀ x v, a x v ∈ lieAlgebra G) : Connection.ofContDiff a ha hG = ofOneForm a ha hG :=
  rfl

end Published2.Links.Gauge
