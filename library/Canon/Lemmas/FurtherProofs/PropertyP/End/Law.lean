/-
Numbers which are not zero have solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreePart
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Slicing
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span

/-!
# Solutions behind the numbers

If the number of a space with insertions is not zero, then for all perturbations and all sums of
transports there are solutions which meet the conditions, up to an error as small as we like.  Their
charge is given by the space and the number of the insertions.

## Main definitions

* `FurtherProofs.PropertyP.IsSolutionUpTo X P ε T A`: solutions up to the error `ε`.
* `FurtherProofs.PropertyP.CountsSolutions n c`: the law for a number.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The connection `A` solves the equation with the perturbation `P` up to the error `ε`, and up to
the time `T` without error. -/
structure IsSolutionUpTo (X : TwistedSpace) (P : Perturbation (I := 𝓡 4) X.frame pairTwist)
    (ε T : ℝ) (A : Fin 4 → X → ℍ[ℝ]) : Prop where
  isConnection : IsConnection (𝓡 4) pairTwist A
  integrable : Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame)
  norm_le (i : Fin 3) (x : X) : ‖selfDualCurvature X.isLocalFrameOn A i x + P.toFun A i x‖ ≤ ε
  eLpNorm_le (i : Fin 3) {p : ℝ≥0∞} : p ∈ ({2, 12 / 5} : Set ℝ≥0∞) →
    eLpNorm (fun x => selfDualCurvature X.isLocalFrameOn A i x + P.toFun A i x) p
      (frameVolume X.frame) ≤ ENNReal.ofReal ε
  eq_zero (i : Fin 3) {x : X} : X.time x ≤ T →
    selfDualCurvature X.isLocalFrameOn A i x + P.toFun A i x = 0

/-- **The law of existence.**  Let the number with the insertions `l` not be zero.  For every
perturbation `P` along the slices of necks which vanishes on a connected part `W` of the space that
contains the surfaces, and all sums of transports along paths in disjoint regions `O i` of `W`,
there are a connection `A` of the charge `c X + l.length` and points as near to the surfaces as we
like which solve the equation and the conditions up to a small error. -/
structure CountsSolutions (n : Counting) (c : TwistedSpace → ℝ) : Prop where
  part {X Y : TwistedSpace} {f : X.toPiece → Y.toPiece} : X.IsConnected → Piece.IsPart f →
    Function.Surjective f → (∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) f x (X.toPiece.frame i x) = Y.toPiece.frame i (f x)) → c Y = c X
  exists_solution {X : TwistedSpace} {l : List (Place X.toPiece)} : X.IsConnected → IsSeparated l →
    n X l ≠ 0 → ∀ P : Perturbation (I := 𝓡 4) X.frame pairTwist, P.HasCompactDomain →
    ∀ {r : ℝ} (S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r), P.IsSlicedBy S →
    ∀ W, IsFreePart X P W → ∀ U O : Fin l.length → Set X,
    (∀ i, IsOpen (U i) ∧ (l.get i).zeros ⊆ U i ∧ U i ⊆ W) →
    (∀ i, IsOpen (O i) ∧ (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O i, g • x ∈ O i) ∧ O i ⊆ W) →
    (Pairwise fun i i' => Disjoint (O i) (O i')) → ∀ {κ : Type} [Fintype κ] (b : Fin l.length → X)
      (γ : ∀ i, κ → PathSystem X.frame (Fin 2 → ℤˣ) (b i)) (w : Fin l.length → κ → X → ℝ),
    (∀ i, IsTransportWeight (γ i) (w i) ∧ ∀ k, HasCompactSupport (w i k) ∧ tsupport (w i k) ⊆ O i ∧
      ∀ x ∈ tsupport (w i k), ∀ s, (γ i k).point (s, x) ∈ O i) →
    ∀ ε > 0, ∀ T, ∃ (A : Fin 4 → X → ℍ[ℝ]) (x : Fin l.length → X), IsSolutionUpTo X P ε T A ∧
      charge X.isLocalFrameOn A = c X + l.length ∧
        ∀ i, x i ∈ U i ∧ ‖transportSum pairTwist (γ i) (w i) A (x i)‖ ≤ ε

end FurtherProofs.PropertyP
