/-
Pieces of nets over given halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.OneSignPiece

/-!
# Pieces of nets over given halves

A piece of a net is a half of a twisted space with data and solutions.  A half may be the disjoint
union of others; then it is also the disjoint union of the pieces over them.

## Main definition

* `FurtherProofs.PropertyP.MixedPiece.HasHalf`: a piece over a half without insertions.

## Main results

* `FurtherProofs.PropertyP.MixedPiece.HasHalf.hasEnds`: the ends of the piece.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_isSum_half`: disjoint unions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

section Half

variable {ϑ K E M : Type} {N : E → Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Nonempty M] [CompactSpace M] [T2Space M]
  {p : MixedPiece ϑ N K} {g : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {B : M → Matrix (Fin 4) (Fin 4) ℝ} {b : M → ℍ[ℝ]} {L : TwistedHalf g B b} {φ : ∀ e, N e → M}

/-- The piece `p` is the half `L` with data and solutions, without insertions.  Its ends are `φ`. -/
def MixedPiece.HasHalf (p : MixedPiece ϑ N K) (L : TwistedHalf g B b) (φ : ∀ e, N e → M) : Prop :=
  ∃ (_ : MeasurableSpace L.toPiece) (_ : BorelSpace L.toPiece)
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ)
    (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length) ϑ ℂ)
    (Z : Type) (_ : Fintype Z) (k : Z → E → K) (z : _) (ξ : _) (w : _),
      p = L.mixedPiece hg φ P C k z ξ w

namespace MixedPiece.HasHalf

theorem places_eq (h : p.HasHalf L φ) : p.places = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

theorem card_eq (h : p.HasHalf L φ) : p.half.card = L.card := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- **The ends of a piece** over a half whose slices are known. -/
theorem hasEnds [∀ e, TopologicalSpace (N e)] [∀ e, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N e)]
    [∀ e, MulAction (Fin 2 → ℤˣ) (N e)] {f : ∀ e, Fin 3 → (y : N e) → TangentSpace (𝓡 3) y}
    {σ : E → ℤˣ} {A : ∀ e, N e → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ e, N e → ℍ[ℝ]}
    (h : p.HasHalf L φ) (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => ((σ e : ℤ) : ℝ) • f e i y) g (φ e))
    (hb : Bijective fun z : Σ e, N e => φ z.1 z.2)
    (hB : ∀ e y, B (φ e y) = ((σ e : ℤ) : ℝ) • A e y) (hc : ∀ e y, b (φ e y) = c e y) :
    p.HasEnds f σ A c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  exact ⟨hφ, hb, hB, hc⟩

end MixedPiece.HasHalf

end Half

variable {ϑ K α β : Type} {S : α → Type} {E : β → Type} {N : ∀ b, E b → Type}
  [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (S a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (S a)] [∀ a, IsManifold (𝓡 3) ∞ (S a)] [∀ a, MeasurableSpace (S a)]
  [∀ a, BorelSpace (S a)] [∀ a, Nonempty (S a)] [∀ a, CompactSpace (S a)] [∀ a, T2Space (S a)]
  {g : ∀ a, Fin 3 → (y : S a) → TangentSpace (𝓡 3) y} {B : ∀ a, S a → Matrix (Fin 4) (Fin 4) ℝ}
  {b : ∀ a, S a → ℍ[ℝ]} {L : ∀ a, TwistedHalf (g a) (B a) (b a)} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M]
  {F : Fin 3 → (y : M) → TangentSpace (𝓡 3) y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {O : TwistedHalf F A c} {φ : ∀ a, S a → M} {j : ∀ a, (L a).toPiece → O.toPiece}
  {p : ∀ b, MixedPiece ϑ (N b) K} {i : β ≃ α} {ψ : ∀ b e, N b e → S (i b)}

/-- **The disjoint union** of some halves is the disjoint union of pieces over them, in any
order. -/
theorem TwistedHalf.IsSum.exists_isSum_half (h : O.IsSum L φ j)
    (hp : ∀ b, (p b).HasHalf (L (i b)) (ψ b)) :
    ∃ (φ' : ∀ b, (p b).slices → M) (j' : ∀ b, (p b).half.toPiece → O.toPiece),
      O.IsSum (fun b => (p b).half) φ' j' ∧
        ∀ b e y, φ' b ((p b).copy e y) = φ (i b) (ψ b e y) := by
  choose i₁ i₂ hg P C Z i₃ k z ξ w hp using hp
  obtain rfl : p = fun b => _ := funext hp
  exact ⟨fun b => φ (i b), fun b => j (i b), ⟨fun b => h.isFrameEmbedding _,
    fun b => h.isEmbedding _,
    h.bijective.comp (i.sigmaCongrLeft (β := fun a => (L a).toPiece)).bijective,
    fun b => h.time_eq _, fun b => h.neckTime_eq _, fun b => h.complexField_eq _,
    fun b => h.neck_eq _⟩, fun _ _ _ => rfl⟩

end FurtherProofs.PropertyP
