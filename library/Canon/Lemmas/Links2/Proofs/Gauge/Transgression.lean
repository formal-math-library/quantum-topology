import Canon.Lemmas.Gauge.KirkKlassen.Variation
import Canon.Published2.ChernSimonsVariation

/-!
# The two-form of a path of connections

The first variation of the Chern–Simons density of a family of one-forms `a (t, z)` on a part of a
vector space contains the two-form `τ (a ∧ ȧ)`, `Gauge.transgression`.  It is the two-form
`Published2.ChernSimonsVariation.pathForm` of the path `t ↦ a (t, ·)`, for the bilinear form
`τ (X Y)`, at every inner time at which the family is differentiable.
-/

open scoped Manifold Topology

namespace Published2.Links.Gauge

open _root_.Gauge ChernSimonsVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The transgression of a family of one-forms is the two-form of the path of its members. -/
theorem transgression_eq_pathForm (τ : 𝔸 →L[ℝ] F) {a : ℝ × E → E [⋀^Fin 1]→L[ℝ] 𝔸} {T : Set ℝ}
    {s : Set E} {t : ℝ} {z : E} (hT : T ∈ 𝓝 t) (hz : z ∈ s)
    (ha : DifferentiableWithinAt ℝ a (T ×ˢ s) (t, z)) :
    transgression τ a T s (t, z) =
      pathForm (I := 𝓘(ℝ, E)) (mulForm τ) (fun r y => a (r, y)) t z := by
  have h := ((hasDerivWithinAt_family ha hz).hasDerivAt hT).deriv
  unfold transgression
  rw [← h]
  rfl

end Published2.Links.Gauge
