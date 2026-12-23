/-
Turns round the axis along the boundary of discs of the quadric.
-/
import Canon.KnotContact.PuncturedDisc

/-!
# Turns round the axis

Along a disc of the quadric `u = w 0 + w 1 i` and `v = w 0 - w 1 i` are holomorphic.  Over a thin knot the
argument of their quotient is twice the angle round the axis, up to a small error that vanishes at the
slices, where `u` and `v` have the same absolute value.

## Main definition

* `KnotContact.IsTurnLift u v m t Ψ a b`: along the boundary, cut at `t`, the argument of `u / v` is `2 Ψ`.
-/

open Filter Topology

noncomputable section

namespace KnotContact

/-- The functions `u` and `v` on the half plane are holomorphic and continuous up to the boundary and at
infinity, and they have no zeros there.  On the boundary, cut at the points `t i`, the argument of `u / v`
is twice the function `Ψ`, which runs on the arc `i` from `a i` to `b i`.  These ends are multiples of
`π / (2 m)`, and where `Ψ` is one of these, `u` and `v` have the same absolute value. -/
structure IsTurnLift (u v : ℂ → ℂ) (m : ℕ) {k : ℕ} (t : Fin k → ℝ) (Ψ : ℝ → ℝ)
    (a b : Fin (k + 1) → ℝ) : Prop where
  strictMono : StrictMono t
  continuousOn : ContinuousOn u upperHalf ∧ ContinuousOn v upperHalf
  differentiableOn : DifferentiableOn ℂ u {z | 0 < z.im} ∧ DifferentiableOn ℂ v {z | 0 < z.im}
  exists_tendsto : ∃ p q : ℂ, p ≠ 0 ∧ ‖p‖ = ‖q‖ ∧ Tendsto u (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 p) ∧
    Tendsto v (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 q)
  ne_zero : ∀ s : ℝ, u s ≠ 0 ∧ v s ≠ 0
  eq : ∀ s : ℝ, (∀ i, s ≠ t i) →
    u s = (‖u s‖ / ‖v s‖ : ℝ) * v s * Complex.exp (2 * Ψ s * Complex.I)
  norm_eq : ∀ s : ℝ, (∀ i, s ≠ t i) → Real.sin (2 * m * Ψ s) = 0 → ‖u s‖ = ‖v s‖
  norm_eq_cut : ∀ i, ‖u (t i)‖ = ‖v (t i)‖
  continuousAt : ∀ s, (∀ i, s ≠ t i) → ContinuousAt Ψ s
  tendsto_atBot : Tendsto Ψ atBot (𝓝 (a 0))
  tendsto_atTop : Tendsto Ψ atTop (𝓝 (b (Fin.last k)))
  tendsto_left : ∀ i, Tendsto Ψ (𝓝[<] t i) (𝓝 (b i.castSucc))
  tendsto_right : ∀ i, Tendsto Ψ (𝓝[>] t i) (𝓝 (a i.succ))
  sin_eq_zero : ∀ i, Real.sin (2 * m * a i) = 0 ∧ Real.sin (2 * m * b i) = 0

end KnotContact

end
