/-
Boundary paths of functions on the half plane as sines.
-/
import Canon.KnotContact.PuncturedDisc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Boundary paths as sines

Along a disc of the quadric the third coordinate `Z` is holomorphic, and along its boundary it is the
sine of the angle of the covector, up to an imaginary part that says on which strand the point lies.
At a long chord this angle changes from `θ` to `π - θ`, so the path is cut at the punctures.

## Main definition

* `KnotContact.IsSineLift Z t θ a b`: along the boundary, cut at `t`, `Z` is the sine of `θ`.
-/

open Filter Topology

noncomputable section

namespace KnotContact

/-- The function `Z` on the half plane is holomorphic and continuous up to the boundary and at
infinity.  On the boundary, cut at the points `t i`, it is the sine of the path `θ`, which runs on the
arc `i` from `a i` to `b i`; the arcs are numbered from the left to the right. -/
structure IsSineLift (Z : ℂ → ℂ) {k : ℕ} (t : Fin k → ℝ) (θ : ℝ → ℂ) (a b : Fin (k + 1) → ℂ) :
    Prop where
  strictMono : StrictMono t
  continuousOn : ContinuousOn Z upperHalf
  differentiableOn : DifferentiableOn ℂ Z {z | 0 < z.im}
  tendsto : Tendsto Z (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (Complex.sin (a 0)))
  continuousAt : ∀ s, (∀ i, s ≠ t i) → ContinuousAt θ s
  sin_eq : ∀ s : ℝ, (∀ i, s ≠ t i) → Complex.sin (θ s) = Z s
  tendsto_atBot : Tendsto θ atBot (𝓝 (a 0))
  tendsto_atTop : Tendsto θ atTop (𝓝 (b (Fin.last k)))
  tendsto_left : ∀ i, Tendsto θ (𝓝[<] t i) (𝓝 (b i.castSucc))
  tendsto_right : ∀ i, Tendsto θ (𝓝[>] t i) (𝓝 (a i.succ))

end KnotContact

end
