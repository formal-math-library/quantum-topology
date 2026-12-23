/-
The numbers of a space whose necks of genus two are joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Outlets
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckForm
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Rate
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Necks of genus two which are joined in another way

A part of a twisted space is bounded by necks around surfaces of genus two, and another twisted
space is made from it by joining these ends in pairs.  The numbers of both spaces are computed from
the same solutions on the common part and on the necks.

## Main definitions

* `FurtherProofs.PropertyP.Place.IsInRest e p`: the surface of `p` lies in one component off the
  necks `e`.
* `FurtherProofs.PropertyP.HasNetSigns n`: the law for the numbers `n`.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Rest

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X P : Piece G q} {J : Type} {e : J → P → X}
  {p : Place X}

variable (e p) in
/-- The surface of the place `p` lies in one component off the necks `e`, up to the group. -/
def Place.IsInRest : Prop :=
  ∃ D : Set X, IsPreconnected D ∧ (∀ j, Disjoint D (range (e j))) ∧
    ∀ x ∈ p.zeros, ∃ g : G, g • x ∈ D

theorem Place.IsInRest.disjoint (h : p.IsInRest e) (he : ∀ j, Piece.IsPart (e j)) (j : J) :
    Disjoint p.zeros (range (e j)) := by
  obtain ⟨D, -, hD, hp⟩ := h
  refine disjoint_left.2 fun x hx ⟨y, hy⟩ => ?_
  obtain ⟨g, hg⟩ := hp x hx
  exact disjoint_left.1 (hD j) hg ⟨g • y, by rw [(he j).map_smul, hy]⟩

end Rest

open scoped Classical in
/-- **The law for necks of genus two which are joined in another way.**  There is at least one copy
of the surface at every end of the common part, and every part of the first space off the middles of
the necks has an end.  The necks are of several types, and each new neck is joined from two of the
same type.  Necks of the same type have the same frame and the same complex structure, up to a
homotopy.  Four further copies of the surface multiply the numbers by a constant other than zero. -/
def HasNetSigns (n : Counting) : Prop :=
  ∀ ⦃K : SurfaceNeck⦄ ⦃I J Θ : Type⦄ [Fintype I] [Nonempty I] [Fintype J] [Fintype Θ]
    ⦃X Y : TwistedSpace⦄ ⦃e : J → K.piece → X.toPiece⦄ ⦃π : I × Bool → J⦄ ⦃θ : J → Θ⦄
    ⦃c : I → K.piece → Y.toPiece⦄ ⦃V : Opens X.toPiece⦄
    ⦃hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V⦄ ⦃ι : X.toPiece.restrict V hV → Y.toPiece⦄
    (h : Piece.IsJoin (fun x => Real.log ‖K.plane x‖) e π c ι) ⦃l₀ l₁ : List (Place X.toPiece)⦄
    ⦃l : List (Place (X.toPiece.restrict V hV))⦄ ⦃l₂ : List (Place Y.toPiece)⦄,
    K.complexity = 2 → (∃ R ≠ 0, K.HasRate n R) → Surjective π → X.IsConnected → Y.IsConnected →
    (∀ D, Piece.IsSide {x | ∀ j y, Real.log ‖K.plane y‖ = 0 → e j y ≠ x} D → D.Nonempty →
      ∀ t, ∃ x ∈ D, t < X.time x) →
    (∃ C, IsCompact C ∧ ∀ x : V, ι x ∉ C → ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) ι x ((X.toPiece.restrict V hV).frame i x) =
        ∑ j, A i j • Y.toPiece.frame j (ι x)) →
    (∀ i, θ (π (i, false)) = θ (π (i, true))) →
    (∀ t, ∃ (F : Fin 4 → (x : K.piece) → TangentSpace (𝓡 4) x)
      (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F pairTwist)
      (u : K.piece → ℍ[ℝ]), ∀ j, θ j = t →
        Piece.CarriesField (X := K.piece.reframe hF hFt) (e j) u X.complexField) →
    IsSeparated (l₀ ++ l₁) → (∀ p ∈ l₀, Disjoint p.zeros V) →
    (∀ p ∈ l₀ ++ l₁, p.IsInRest e) →
    List.Forall₂ (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece)) l l₁ →
    List.Forall₂ (Place.IsImage ι) l l₂ →
    ∃ (A B C : Type) (_ : Fintype A) (_ : Fintype B) (_ : Fintype C) (S : NetSigns I A B C)
      (p q t : ℚ), p ≠ 0 ∧ q ≠ 0 ∧ t ≠ 0 ∧
      (∀ m : I × Bool → ℕ, (n X (K.allPlaces h.isPart_old (fun j => ∑ k with π k = j, (m k + 1)) ++
        (l₀ ++ l₁)) : ℚ) = p * t ^ (∑ k, m k) * S.number (m + 1)) ∧
      ∀ m : I → ℕ, (n Y (K.allPlaces h.isPart_new (fun i => m i + 1) ++ l₂) : ℚ) =
        q * t ^ (∑ i, m i) * S.loopNumber (m + 1)

end FurtherProofs.PropertyP
