/-
The invariants of degree zero of the fibre over all frames of a point.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Grading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameRestriction
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameSection

/-!
# The invariants of degree zero

In the fibre over all frames, an element of degree zero that the reverses of the new arrows take
below the lowest degree is killed by them.  So an invariant of degree zero shows that the ideal of
the point is not everything.

## Main results

* `FurtherProofs.QuiverAzumaya.IsFrameFibre.frameInvariants_zero`: if the ideal of the point is
  everything, then there is no invariant of degree zero.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya

namespace FurtherProofs.QuiverAzumaya

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {v₀ : Q.I₀} [DecidableEq Q.I₀]
  [Fintype Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁] [LinearOrder (Frame d)] {q : ℂˣ} {ℓ : ℕ}
  {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ} {B : Type} [Ring B] [Algebra ℂ B]
  [Algebra (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ) B]
  {𝒜 : (Frame d → ℤ) → Submodule ℂ B}
  {y : FramedCoordinateRing ℂ (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ]
    MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ}
  {j : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀) →ₐ[ℂ] B}
  {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {ξ : Q.I₀ → ℂˣ}

/-- **If the ideal of a point is everything**, then the fibre over all frames of the point has no
invariant of degree zero. -/
theorem IsFrameFibre.frameInvariants_zero [GradedAlgebra 𝒜] (h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j)
    (h1 : 1 ∈ pointIdeal hℓ hℓ1 hq ξ x) : frameInvariants ℓ 𝒜 j ξ 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun w ⟨hw, _, hσ⟩ => by_contra fun h0 => ?_
  let := Module.compHom B j.toRingHom
  have hD : ∀ (a : DetLocalizedQuantumQuiverAlgebra q (frameQuiver d v₀) (frameDim d v₀)) (w : B),
    a • w = j a * w := fun _ _ => rfl
  refine one_notMem_pointIdeal_of_frames (v₀ := v₀) (M := B) (fun a i k b => ?_) h0
    (fun c i k => ?_) (fun v i k => ?_) h1
  · rw [hD, hD, h.isFibre.frobenius, h.old, AlgHom.commutes]
    exact congrArg (· * b) (h.isFibre.algebraMap_algebraMap _)
  · rw [hD]
    refine h.isFibre.gen_mul_eq_zero h.gen_mem h.X_mem ?_ hw i k
    rw [← Nat.cast_mul (frameDim d v₀ _), frameDim_mul_frameDim]
    exact zero_sub _
  · rw [hD, hD, AlgHom.commutes, ← sub_eq_zero, ← sub_mul]
    exact hσ _ ⟨v, i, k, rfl⟩

end FurtherProofs.QuiverAzumaya

end
