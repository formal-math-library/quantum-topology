/-
Crossings are resolved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.CrossingHalves
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.ReversedRing

/-!
# Crossings are resolved

The law for crossings follows from the numbers of some unions of halves of genus two.

## Main definition

* `FurtherProofs.PropertyP.HasRingHalves m`: the halves.

## Main result

* `FurtherProofs.PropertyP.ResolvesCrossings.of_hasRingHalves`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame)

/-- **Halves for the ring**: the half `R` lies in the covering of the ring without the smooth holes,
and the halves `R'` and `R''` give the two other rings.  Two halves on the other side of the neck
have the numbers which are needed for the law for crossings. -/
def HasRingHalves (m : ℕ) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
    (_ : IsManifold (𝓡 3) ∞ N) (_ : MeasurableSpace N) (_ : BorelSpace N) (_ : T2Space N)
    (_ : CompactSpace N) (_ : MulAction (Fin 2 → ℤˣ) N) (o : Manifold.Orientation (𝓡 3) N)
    (f : OrientedFrame o) (d d' : Fin 3 → Fin 2 → ℤˣ) (up low : ℝ × ℂ → N)
    (A : N → Matrix (Fin 4) (Fin 4) ℝ) (c : N → ℍ[ℝ]) (M M' : TwistedHalf f.toFun A c)
    (R R' R'' : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c)
    (τ : R.toPiece → smoothRing.piece m),
    IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low ∧ R.IsRingHalf (smoothRing.base m) τ ∧
      IsRingRefill τ R' crossingRing ∧ IsRingRefill τ R'' foldRing ∧ 0 < R'.card ∧ 0 < R''.card ∧
      0 < M.card ∧ (∃ n ≠ 0, M.HasNumber R' n) ∧ (∃ n ≠ 0, M.HasNumber R'' n) ∧
      (∃ n ≠ 0, M'.HasNumber R n) ∧ (∃ n ≠ 0, M'.HasNumber R' n) ∧ M'.HasNumber R'' 0

/-- **Crossings are resolved** by halves for the ring. -/
theorem ResolvesCrossings.of_hasRingHalves (h : ∀ m, HasRingHalves m) :
    ResolvesCrossings number := by
  refine ResolvesCrossings.of_smooth fun {C κ F G W sF sG sW} hF hG hW hFG hFW {K} hK hi => ?_
  obtain ⟨r, m, hr, hrm⟩ := hG.exists_left
  obtain ⟨N, _, _, _, _, _, _, _, _, o, f, d, d', up, low, A, c, M, M', R, R', R'', τ, hN, hR,
    hR', hR'', hc', hc'', hM, h₁, h₂, h₃, h₄, h₅⟩ := h m
  exact hN.isReplaceable hM h₁ h₂ h₃ h₄ h₅ hc' hc'' hR hR' hR'' hF hG hW hFG hFW hr hrm hK hi

end FurtherProofs.PropertyP
