/-
Disjoint unions of halves with solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumGroup

/-!
# Disjoint unions of halves with solutions

Finitely many halves of twisted spaces with data and solutions are one half with data and a
solution.

## Main definition

* `FurtherProofs.PropertyP.SolvedHalf.IsSum L M φ j g`: the half `L` with its solution is the
  disjoint union of the halves `M a`.

## Main result

* `FurtherProofs.PropertyP.SolvedHalf.IsSum.exists_group`: groups of the parts.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP.SolvedHalf

variable {ϑ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {α β : Type} [Fintype α] [Fintype β]
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {K' : β → Type} [∀ a, TopologicalSpace (K' a)] [∀ a, ChartedSpace H' (K' a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K' a)] {e' : ∀ a, Fin 3 → (y : K' a) → TangentSpace J y}
  {B' : ∀ a, K' a → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ a, K' a → ℍ[ℝ]}

/-- The half `L` with its data and its solution is the disjoint union of the halves `M a`, and the
slices of `M a` are the part `φ a` of the slices of `L`. -/
structure IsSum (L : SolvedHalf ϑ f A c) (M : ∀ a, SolvedHalf ϑ (e a) (B a) (b a))
    (φ : ∀ a, K a → N) (j : ∀ a, (M a).toPiece → L.toPiece)
    (g : (Σ a, Fin (M a).places.length) ≃ Fin L.places.length) : Prop where
  isSum : L.toTwistedHalf.IsSum (fun a => (M a).toTwistedHalf) φ j
  perturbation : L.perturbation.IsSum (fun a => (M a).perturbation) j
  insertions : L.insertions.IsSum (fun a => (M a).insertions) g j
  form_eq (a : α) (k : Fin 4) (x : (M a).toPiece) : L.form k (j a x) = (M a).form k x
  limit_eq (a : α) (k : Fin 4) (x : (M a).toPiece) : L.limit k (j a x) = (M a).limit k x
  point_eq (a : α) (n : Fin (M a).places.length) : L.point (g ⟨a, n⟩) = j a ((M a).point n)
  gauge_eq (a : α) (y : K a) : L.gauge (φ a y) = (M a).gauge y

variable {L : SolvedHalf ϑ f A c} {P : ∀ a, SolvedHalf ϑ (e a) (B a) (b a)}
  {M : ∀ a, SolvedHalf ϑ (e' a) (B' a) (b' a)} {γ : β → Type} [∀ b, Fintype (γ b)]
  {θ : ∀ b, γ b → α} {φ : ∀ a, K a → N} {φ' : ∀ b c, K (θ b c) → K' b} {ψ : ∀ b, K' b → N}
  {j : ∀ a, (P a).toPiece → L.toPiece} {i : ∀ b c, (P (θ b c)).toPiece → (M b).toPiece}
  {g : (Σ a, Fin (P a).places.length) ≃ Fin L.places.length}
  {g' : ∀ b, (Σ c, Fin (P (θ b c)).places.length) ≃ Fin (M b).places.length}

/-- **Groups of halves with solutions.** -/
theorem IsSum.exists_group (hθ : Bijective fun p : Σ b, γ b => θ p.1 p.2) (h : L.IsSum P φ j g)
    (h' : ∀ b, (M b).IsSum (fun c => P (θ b c)) (φ' b) (i b) (g' b))
    (hψ : ∀ b, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e' b) f (ψ b))
    (hφ : ∀ b c y, ψ b (φ' b c y) = φ (θ b c) y) :
    ∃ (l : ∀ b, (M b).toPiece → L.toPiece)
      (k : (Σ b, Fin (M b).places.length) ≃ Fin L.places.length), L.IsSum M ψ l k := by
  obtain ⟨l, hl, h1⟩ := h.isSum.exists_group hθ (fun b => (h' b).isSum) hψ hφ
  have hb := fun b => (h' b).isSum.bijective
  obtain ⟨k, hk, h2⟩ := Insertions.IsSum.exists_group hl hθ (fun b => (h1.isEmbedding b).injective)
    h.insertions fun b => (h' b).insertions
  refine ⟨l, k, h1, .group hl hθ hb h.perturbation fun b => (h' b).perturbation, h2,
    fun b k y => ?_, fun b k y => ?_, fun b n => ?_, fun b y => ?_⟩
  · obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (hb b) y
    rw [hl, h.form_eq, (h' b).form_eq]
  · obtain ⟨c, x, rfl⟩ := Piece.exists_eq_of_sigma (hb b) y
    rw [hl, h.limit_eq, (h' b).limit_eq]
  · obtain ⟨⟨c, n⟩, rfl⟩ := (g' b).surjective n
    rw [hk, h.point_eq, (h' b).point_eq, hl]
  · obtain ⟨⟨c, z⟩, rfl⟩ := (h' b).isSum.bijective_slices.2 y
    dsimp only
    rw [hφ, h.gauge_eq, (h' b).gauge_eq]

end FurtherProofs.PropertyP.SolvedHalf
