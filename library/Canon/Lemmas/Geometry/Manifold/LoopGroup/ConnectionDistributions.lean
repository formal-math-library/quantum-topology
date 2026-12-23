/-
Connections of a Sobolev class on the circle are distributions.
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Analysis.SobolevCircle.Distributions

/-!
# Connections on the circle are distributions

A connection of class `H^(s-1)` on the trivial bundle over the circle is given by Fourier
coefficients.  It is a distribution with values in the Lie algebra, and every distribution of that
class arises once.

## Main results

* `LieGroup.exists_linearEquiv_loopConnection`: the isomorphism.
-/

open SobolevCircle

noncomputable section

namespace LieGroup

/-- **The connections of class `H^(s-1)` are the distributions of that class with values in the Lie
algebra.**  A function `a` of a class `H^r` which is continuous goes to the distribution that takes
`f` to the integral of `f a`. -/
theorem exists_linearEquiv_loopConnection (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℝ) :
    ∃ P : LoopConnection E s ≃ₗ[ℝ] sobolevDistributions (1 : ℝ) E (s - 1),
      (∀ f : testFunctions (1 : ℝ), Continuous fun A => (P A).1 f) ∧
      ∀ (r : ℝ) (hr : 1 / 2 < r) (h : s - 1 ≤ r) (a : LoopAlgebra E r) (f : testFunctions (1 : ℝ)),
        (P (Vec.incl h a)).1 f = ∫ t in (0 : ℝ)..1, f.1 t • Vec.vals hr a (t : AddCircle (1 : ℝ)) :=
  ⟨(LinearEquiv.ofInjective _ Vec.pairing_injective).trans (LinearEquiv.ofEq _ _ Vec.range_pairing),
    Vec.continuous_pairing, fun _ hr h a f => Vec.pairing_incl hr h a f⟩

end LieGroup
