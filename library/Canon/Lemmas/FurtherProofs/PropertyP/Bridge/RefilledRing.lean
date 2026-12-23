/-
The holes in a ring are replaced by other ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill

/-!
# Refilled rings

The covering of the ring without the old holes contains a half, and if another half is put in its
place, the covering of the ring without the new holes embeds in the result.  Near the boundary of
the ring nothing is changed.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsRingHalf`: a half in the covering of the ring.
* `FurtherProofs.PropertyP.IsRingMap`: a piece which is related to the coverings for the old holes
  and for the new ones.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P₀ P W : Piece (Fin 2 → ℤˣ) pairTwist}

/-- The half `R` without torus ends lies in the inner part of a covering `P₀` of the ring with the
projection `b₀`. -/
structure TwistedHalf.IsRingHalf (R : TwistedHalf f A c) (b₀ : P₀ → ℂ × ℂ) (τ : R.toPiece → P₀) :
    Prop where
  card_eq : R.card = 0
  isPart : Piece.IsPart τ
  carriesField : Piece.CarriesField τ R.complexField fun _ => unitI
  ringHeight_le (x : R.toPiece) : ringHeight (b₀ (τ x)) ≤ 4
  isCompact_closure : IsCompact (closure (range τ))
  exists_isUnitHomotopy (u : R.toPiece → ℍ[ℝ]) : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u →
    (∀ x, ‖u x‖ = 1) → (∀ (g : Fin 2 → ℤˣ) x, u (g • x) = u x) → ∃ H, IsUnitHomotopy H u

/-- The open part `O` of the piece `W` is mapped by `μ` to the covering `P₀` of the ring without the
old holes, and the covering `P` of the ring without the new holes is mapped to `W` by `l`.  Near the
boundary of the ring both maps are the identity. -/
structure IsRingMap (b₀ : P₀ → ℂ × ℂ) (b : P → ℂ × ℂ) (w : W → ℍ[ℝ]) (O : Opens W)
    (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) (μ : W → P₀) (l : P → W) : Prop where
  isPartOn : Piece.IsPartOn μ O
  isPart : Piece.IsPart l
  exists_turn_old : ∃ T : SpinTurn (W.restrict O hO), T.IsTurn (Y := P₀) (fun x : O => μ x) ∧
    (∀ x : O, unitI = star (T.left x) * w x * T.left x) ∧
      ∀ x : O, 4 < ringHeight (b₀ (μ x)) → T.IsReflAt x
  exists_turn_new : ∃ T : SpinTurn P, T.IsTurn l ∧
    (∀ x, w (l x) = star (T.left x) * unitI * T.left x) ∧
      ∀ x, 4 < ringHeight (b x) → T.IsReflAt x
  mem (x : P) : 4 < ringHeight (b x) → l x ∈ O
  apply_eq (x : P) : 4 < ringHeight (b x) → b₀ (μ (l x)) = b x

end FurtherProofs.PropertyP
