/-
Odd tori in a neck around a surface which are replaced by a covering of the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckModel
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Sheets
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Necks in which the sheets are separated

A neck around a surface of genus `k + 1` is a covering with `k` sheets of the neck around a surface
of genus two, which turns across a band.  The neighbourhoods of `k` tori in it are replaced by the
product of a torus and a covering of the plane.  Then the sheets are separate at the time zero.

## Main definitions

* `FurtherProofs.PropertyP.BandedSurface.time`: the time on the coverings.
* `FurtherProofs.PropertyP.BandedSurface.IsTrade`: the twisted space with the other covering.
* `FurtherProofs.PropertyP.HasTrades n`: the law for the numbers.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace BandedSurface

variable (B : BandedSurface) {U : ℂ → ℂ} (hU : IsPlaneFun U) (k : ℕ) [NeZero k]

/-- The time on the covering. -/
def time (x : B.piece hU k) : ℝ := planeTime (B.base hU k x).proj.1

variable {k}

/-- The twisted space `Y` is made from `X`: the covering `κ` at the times in `[-4, 4]` is replaced
by the covering `κ'`, which agrees with it at the other times.  The numbers `n` of both spaces are
proportional. -/
structure IsTrade (n : Counting) {X Y : TwistedSpace} (f : B.piece isPlaneFun_one k → B.piece hU k)
    (κ : B.piece isPlaneFun_one k → X.toPiece) (κ' : B.piece hU k → Y.toPiece)
    {V : Opens X.toPiece} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    (ι : X.toPiece.restrict V hV → Y.toPiece) : Prop where
  isPart : Piece.IsPart ι
  isPart_piece : Piece.IsPart κ'
  carriesField : Piece.CarriesField ι (fun x : V => X.complexField x.1) Y.complexField
  coe_eq : (V : Set X.toPiece) = (κ '' {x | |B.time isPlaneFun_one k x| ≤ 4})ᶜ
  range_eq : range ι = (κ' '' {y | |B.time hU k y| ≤ 4})ᶜ
  apply_eq (x : B.piece isPlaneFun_one k) (h : κ x ∈ V) : ι ⟨κ x, h⟩ = κ' (f x)
  exists_matrix : ∃ r, ∀ x : V, r < X.time x.1 → ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
    ∀ i, mfderiv (𝓡 4) (𝓡 4) ι x ((X.toPiece.restrict V hV).frame i x) =
      ∑ j, A i j • Y.toPiece.frame j (ι x)
  exists_number : ∃ c : ℚ, c ≠ 0 ∧ ∀ (l : List (Place (X.toPiece.restrict V hV))) l₁ l₂,
    IsSeparated l →
    List.Forall₂ (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece)) l l₁ →
    List.Forall₂ (Place.IsImage ι) l l₂ → (n Y l₂ : ℚ) = c * n X l₁

end BandedSurface

/-- **The law for necks in which the sheets are separated.**  The new covering, its frame and its
complex structure depend only on those on the neck. -/
def HasTrades (n : Counting) : Prop :=
  ∀ ⦃K : SurfaceNeck⦄ ⦃B : BandedSurface⦄ ⦃k : ℕ⦄ [NeZero k]
    ⦃G : B.piece isPlaneFun_one k → K.piece⦄ ⦃v : K → ℂ⦄ ⦃U : ℂ → ℂ⦄ (hU : IsPlug U)
    ⦃u : K → ℍ[ℝ]⦄, K.IsModel B G v → ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ s, u s * u s = -1) →
    ∃ (f : B.piece isPlaneFun_one k → B.piece hU.isPlaneFun k)
      (F : Fin 4 → (y : B.piece hU.isPlaneFun k) → TangentSpace (𝓡 4) y)
      (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F pairTwist)
      (w : B.piece hU.isPlaneFun k → ℍ[ℝ]),
      (∀ x, 4 < |B.time isPlaneFun_one k x| →
        (B.base hU.isPlaneFun k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
        (B.base hU.isPlaneFun k (f x)).root = (B.base isPlaneFun_one k x).root) ∧
      ∀ ⦃X : TwistedSpace⦄ ⦃κ : K.piece → X.toPiece⦄, X.IsConnected → Piece.IsPart κ →
        Piece.CarriesField κ (fun x => u (K.base x).2) X.complexField →
        ∃ (Y : TwistedSpace) (κ' : B.piece hU.isPlaneFun k → Y.toPiece) (V : Opens X.toPiece)
          (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V) (ι : X.toPiece.restrict V hV → Y.toPiece),
          Y.IsConnected ∧ B.IsTrade hU.isPlaneFun n f (κ ∘ G) κ' ι ∧
          Piece.CarriesField (X := (B.piece hU.isPlaneFun k).reframe hF hFt) κ' w Y.complexField ∧
          ∃ ε > 0, ∀ y, ‖(B.base hU.isPlaneFun k y).root‖ < ε →
            ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
              mfderiv (𝓡 4) (𝓡 4) κ' y (F i y) = ∑ j, A i j • Y.toPiece.frame j (κ' y)

end FurtherProofs.PropertyP
