/-
Twisted spaces which contain two copies of the product of the plane without two points and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartOn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Spectrum
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half

/-!
# Two products of pants and a surface, joined along two ends

A twisted space may contain two copies of the product of the plane without two points and a closed
surface.  They are joined along the ends at the point one and at infinity, and the remaining part of
the space is attached to both of them at the point zero.

## Main definition

* `FurtherProofs.PropertyP.IsJoinedPants hn X ψ Λ`: the space `X` contains the copies `ψ 1` and
  `ψ (-1)`, and their ends are joined by tubes of length `Λ`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **Two copies of the product of the pants and a surface** in the space `X`, up to the time `Λ` on
the ends.  The ends at one of the copies `ψ 1` and `ψ (-1)` are joined, and so are their ends at
infinity.  The rest of the space is connected, and it is attached to the ends at zero. -/
structure IsJoinedPants (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (X : TwistedSpace)
    (ψ : ℤˣ → pantsPiece α hn → X.toPiece) (Λ : ℝ) : Prop where
  one_lt : 1 < Λ
  isPartOn (s : ℤˣ) : Piece.IsPartOn (ψ s) {x | pantsTime (pantsProj x).1 < Λ}
  carriesField (s : ℤˣ) (O : Opens (pantsPiece α hn))
    (hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O) :
    (∀ x ∈ O, pantsTime (pantsProj x).1 < 1) →
      Piece.CarriesField (X := (pantsPiece α hn).restrict O hO) (fun x : O => ψ s x)
        (fun x : O => normalField n (pantsProj x.1).2) X.complexField
  exists_eq {l : Fin 3} {t : ℝ} {v : Circle} {r : R} {x : pantsPiece α hn} : l ≠ 0 → 0 < t →
    t < Λ → pantsProj x = productEnd l (t, v, r) →
      ∃ y, ψ (-1) y = ψ 1 x ∧ pantsProj y = productEnd l (Λ - t, v⁻¹, r)
  exists_proj_eq {x y : pantsPiece α hn} : pantsTime (pantsProj x).1 < Λ →
    pantsTime (pantsProj y).1 < Λ → ψ (-1) y = ψ 1 x → ∃ l t v r, l ≠ 0 ∧ 0 < t ∧ t < Λ ∧
      pantsProj x = productEnd l (t, v, r) ∧ pantsProj y = productEnd l (Λ - t, v⁻¹, r)
  exists_rest : ∃ (Z : Piece (Fin 2 → ℤˣ) pairTwist) (ζ : Z → X.toPiece), Z.IsConnected ∧
    Piece.IsPart ζ ∧ (∀ s x, pantsTime (pantsProj x).1 < Λ →
      (ψ s x ∈ range ζ ↔ ∃ t v r, 0 < t ∧ pantsProj x = productEnd 0 (t, v, r))) ∧
    ∀ p ∉ range ζ, ∃ s x, pantsTime (pantsProj x).1 < Λ ∧ ψ s x = p

end FurtherProofs.PropertyP
