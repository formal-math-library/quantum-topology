/-
The pairing of 3-manifolds with banded tangles is Hermitian.
-/
import Canon.Lemmas.Bordism.CarriedLagrangian
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.FloerTheory.AbsoluteGrading.MeyerMaslov
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.Pairing
import Canon.Lemmas.FurtherTheorems.IntegralForm.Reversal

/-!
# The pairing of 3-manifolds is Hermitian

Let two 3-manifolds `F` and `G` with tangles have one surface with banded points as boundary.  The
gluing of `F` and `-G`, with the opposite orientation and weight, is the gluing of `G` and `-F`.  So
the pairings of `F` with `G` and of `G` with `F` are complex conjugate.

## Main results

* `FurtherTheorems.IntegralForm.testValue_reversedTest`: the pairing is Hermitian.
-/

open scoped Manifold ContDiff
open BordismB WRT
open WRT.PointFilling (testValue)

noncomputable section

namespace FurtherTheorems.IntegralForm

variable {p : ℕ} {A : ℂˣ}

/-- The gluing of `W₁` and the reverse of `W₂`, reversed, is the gluing of `W₂` and the reverse of
`W₁`. -/
theorem isGluing_reverse {M N P : ExtendedSurface} {W₁ : ExtendedBordismB M N}
    {W₂ : ExtendedBordismB P N} {X : ExtendedBordismB M P}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂.reverse X j₁ j₂) :
    W₂.IsGluing W₁.reverse X.reverse j₂ j₁ := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  refine ⟨?_, β, hβ, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hg.reverse
    exact ⟨h1, h2, h3, fun w hw => ⟨(h4 w hw).1, Manifold.Orientation.neg_neg
      W₂.toBordismB.orientation ▸ (h4 w hw).2⟩, h5⟩
  · have : FiniteDimensional ℝ (AlgebraicTopology.singularCohomologyB ℝ N.surface.carrier ℝ 1) :=
      AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
    obtain ⟨βM, hβM, hM⟩ := M.isLagrangian
    obtain ⟨βP, hβP, hP⟩ := P.isLagrangian
    have h := FloerTheory.AbsoluteGrading.maslovIndexB_reverse hβ.isAlt
      (isLagrangianB_pushLagrangian W₁.toBordismB hβM hβ hM) (N.isLagrangian.of_isCupPairing hβ)
      (isLagrangianB_pushLagrangian W₂.toBordismB hβP hβ hP)
    show -X.weight = W₂.weight + -W₁.weight -
      β.maslovIndexB (W₂.toBordismB.pushLagrangian P.lagrangian) N.lagrangian
        (W₁.toBordismB.pushLagrangian M.lagrangian)
    rw [h, hw]
    show -(W₁.weight + -W₂.weight - β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian)
      N.lagrangian (W₂.toBordismB.pushLagrangian P.lagrangian)) = _
    ring

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- **The pairing of 3-manifolds is Hermitian.** -/
theorem testValue_reversedTest (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (F G : PointFilling P) :
    testValue p A (reversedTest G) F = starRingEnd ℂ (testValue p A (reversedTest F) G) := by
  refine PointFilling.testValue_eq hp hA (t := reversedTest G) ?_
  obtain ⟨X, LX, j₁, j₂, hX, hL, hz⟩ := isGluedValue_testValue hp hA G F
  exact ⟨X.reverse, LX, j₂, j₁, isGluing_reverse hX, hL.trans (Set.union_comm _ _),
    isExtendedValue_reverse hodd hp hA hz⟩

end FurtherTheorems.IntegralForm

end
