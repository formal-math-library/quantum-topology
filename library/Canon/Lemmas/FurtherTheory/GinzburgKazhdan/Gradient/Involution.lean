/-
The involution of a principal triple on the centralisers of the points of the slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Section
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Twist

/-!
# The involution on the centralisers

An involution of a semisimple group whose differential is `-1` on the values of invariant functions
and on the points of a Kostant slice is `-1` on the centralisers of these points, as they consist of
gradients of invariants.

## Main results

* `FurtherTheory.GinzburgKazhdan.lie_eq_neg_of_mem_kostantSlice`: the statement above.
-/

noncomputable section

open ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa HopfAlgebra LieAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg] {θ : GroupInvolution G}

/-- The image of the gradient of a function that an involution carries to its values at the opposite
points. -/
theorem lie_gradient {P : G.LieAlg → ℂ} (hP : P ∈ polynomialFunctions ℂ G.LieAlg)
    (h : ∀ x, P (θ.lie x) = P (-x)) (v : G.LieAlg) :
    θ.lie (gradient P v) = -gradient P (-θ.lie v) := by
  refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate ℂ G.LieAlg).1 _ fun w ↦ ?_)
  obtain ⟨p, hp, hp1⟩ := isDifferential_differential hP v (θ.lie w)
  obtain ⟨q, hq, hq1⟩ := isDifferential_differential hP (-θ.lie v) (-w)
  have hpq : p = q := Polynomial.funext fun t ↦ by
    rw [hp, hq, smul_neg, ← neg_add, ← h, map_add, map_smul, θ.lie_lie]
  rw [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, ← killingForm_lie,
    killingForm_gradient, killingForm_gradient, ← hp1, hpq, hq1, map_neg, sub_self]

variable [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)

include hehf in
/-- The involution of a principal triple is `-1` on the centralisers of the points of the slice. -/
theorem lie_eq_neg_of_mem_kostantSlice
    (hθ : ∀ F ∈ (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions,
      ∀ x, F (θ.lie x) = F (-x))
    (hS : ∀ s ∈ kostantSlice hehf, ∀ x, s (θ.lie x) = -s x) {s : Dual ℂ G.LieAlg}
    (hs : s ∈ kostantSlice hehf) {y : G.LieAlg} (hy : ∀ z, s ⁅y, z⁆ = 0) : θ.lie y = -y := by
  obtain ⟨v, hv, h⟩ := exists_killingVector_eq hehf hs
  rw [forall_lie_eq_zero_iff, h] at hy
  rw [eq_gradient_of_lie_eq_zero hehf.1 hehf.2 hv hy]
  have hP := sliceInvariant_mem hehf.1 hehf.2 (killingForm ℂ _ y)
  have hv' : θ.lie (e + v) = -(e + v) := by
    rw [← h]
    refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate ℂ G.LieAlg).1 _ fun x ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, ← killingForm_lie, killingForm_killingVector, hS s hs,
      map_neg, LinearMap.neg_apply, killingForm_killingVector, sub_self]
  rw [lie_gradient hP.1 (hθ _ hP), hv', neg_neg]

end FurtherTheory.GinzburgKazhdan
