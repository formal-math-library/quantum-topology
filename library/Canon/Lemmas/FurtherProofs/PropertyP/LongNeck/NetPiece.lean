/-
Nets of halves of twisted spaces whose slices are copies of one three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MixedPiece

/-!
# Nets of solutions

The slices of finitely many halves of twisted spaces are copies of a three-manifold `N`, and the
halves are joined by tubes.  The number of solutions on the union is the sum of signs over all
families of solutions on the halves which have the same limits at the ends of every tube.

## Main definitions

* `FurtherProofs.PropertyP.NetPiece`: a half with copies of `N` as ends and with solutions.
* `FurtherProofs.PropertyP.NetPiece.IsRegular`: the solutions are those of data in general
  position.

## Main results

* `FurtherProofs.PropertyP.NetPiece.exists_forall_number_eq`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- A half of a twisted space whose slices are the copies `copy e` of `N`, with data and finitely
many solutions.  At the end `e` the solution `s` tends to the critical point `point s e`. -/
abbrev NetPiece (ϑ N E K : Type) : Type 1 :=
  MixedPiece ϑ (fun _ : E => N) K

variable {ϑ N K : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}

/-- The solutions are those of data in general position on the half with a later start of the neck.
The term on the neck is `T e` at the end `e`, where the frame has the sign `σ e`. -/
abbrev NetPiece.IsRegular {E : Type} [Fintype ϑ] [Fintype E] (p : NetPiece ϑ N E K) (r : ℝ≥0)
    (σ : E → ℤˣ) (T : E → NeckTerm hf K) (V : Set N) (u : ℝ) : Prop :=
  MixedPiece.IsRegular p r σ T (fun _ => V) u

section Net

variable [Fintype ϑ] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {E : α → Type} [∀ a, Fintype (E a)] [∀ a, DecidableEq (E a)] [Fintype K]
  {p : ∀ a, NetPiece ϑ N (E a) K} {q : β → NetPiece ϑ N ℤˣ K}
  {σ : ∀ a, E a → ℤˣ} {T : β → NeckTerm hf K} {V : Set N} {μ : (Σ a, E a) ≃ β × ℤˣ}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] [IsManifold (𝓡 3) ∞ S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [CompactSpace S] [Nonempty S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {A : S → Matrix (Fin 4) (Fin 4) ℝ} {c : S → ℍ[ℝ]} {L : TwistedHalf F A c}
  {R : TwistedHalf (fun i y => -F i y) (fun y => -A y) c} {φ : ∀ a, (p a).slices → S}
  {j : ∀ a, (p a).half.toPiece → L.toPiece} {φ' : ∀ r, (q r).slices → S}
  {j' : ∀ r, (q r).half.toPiece → R.toPiece} {r r' : ℝ≥0} {u : α → ℝ} {u' : β → ℝ}
  {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k₀ : OpenPartialHomeomorph R.toPiece X} {t : ℝ}

open scoped Classical in
/-- **The number of solutions on a net**: the end `e` of the half `p a` is the end `μ ⟨a, e⟩` of a
tube. -/
theorem NetPiece.exists_forall_number_eq (hL : L.IsSum (fun a => (p a).half) φ j)
    (hR : R.IsSum (fun r => (q r).half) φ' j')
    (hq : ∀ b, Bijective fun z : ℤˣ × N => (q b).copy z.1 z.2)
    (hφ : ∀ a e y, φ a ((p a).copy e y) = φ' (μ ⟨a, e⟩).1 ((q _).copy (μ ⟨a, e⟩).2 y))
    (hμ : ∀ a e, (μ ⟨a, e⟩).2 = σ a e) (hpr : ∀ a, (p a).IsRegular r (σ a)
      (fun e => T (μ ⟨a, e⟩).1) V (u a))
    (hqr : ∀ b, (q b).IsRegular r' (fun s => -s) (fun _ => T b) V (u' b))
    (hS : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ) (hF : IsTwist F pairTwist)
    (h : L.IsUnion R X i k₀ t) (hX : X.IsConnected)
    (hi : (L.later r).HasUnionIndex (R.later r') (∑ a, u a) (∑ b, u' b))
    (hl : ∀ a, ∀ l ∈ (p a).places, l.region ⊆ {x | (p a).half.neckTime x < 1})
    (hl' : ∀ b, ∀ l ∈ (q b).places, l.region ⊆ {x | (q b).half.neckTime x < 1}) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (s : (∀ a, (p a).solutions) → (∀ b, (q b).solutions) → ℤ) (d : ℕ),
      (∀ v v', (∀ a e, (p a).point (v a) e = (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2) →
        (s v v' = 1 ∨ s v v' = -1) ∧
        ∃ (L' : SolvedHalf ϑ F A c) (R' : SolvedHalf ϑ (fun i y => -F i y) (fun y => -A y) c)
          (j : _) (g : _) (j' : _) (g' : _), L'.IsSum (fun a => (p a).solved r (v a)) φ j g ∧
          R'.IsSum (fun b => (q b).solved r' (v' b)) φ' j' g' ∧
          (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
            (Q : SliceTerm hF pairTwist) (V : Set S), L'.IsRegular Q V) ∧
          (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ)
            (Q : SliceTerm hF pairTwist) (V : Set S), R'.IsRegular Q V) ∧ L'.Glues R' ∧
          SolvedHalf.HasSign U L' R' (s v v')) ∧
      (∀ v v', (∃ a e, (p a).point (v a) e ≠ (q _).point (v' (μ ⟨a, e⟩).1) (μ ⟨a, e⟩).2) →
        s v v' = 0) ∧
      d * (∏ a, Nat.card (signFunctions (p a).half.toPiece)) *
        (∏ b, Nat.card (signFunctions (q b).half.toPiece)) = 2 * Nat.card (signFunctions S) ∧
      ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
        (k₀ : OpenPartialHomeomorph R.toPiece X) (t : ℝ), L.IsUnion R X i k₀ t →
        ∀ (n : ∀ _ : α, List (Place X.toPiece)) (n' : ∀ _ : β, List (Place X.toPiece))
          (n₀ : List (Place X.toPiece)),
          (∀ a, List.Forall₂ (Place.IsImage fun x => i (j a x)) (p a).places (n a)) →
          (∀ b, List.Forall₂ (Place.IsImage fun x => k₀ (j' b x)) (q b).places (n' b)) →
          (n₀ : Multiset (Place X.toPiece)) = ∑ a, (n a : Multiset (Place X.toPiece)) +
            ∑ b, (n' b : Multiset (Place X.toPiece)) → IsSeparated n₀ → number X n₀ =
            d * ∑ v with ∀ a, HasTrivialEnds (p a).half.toPiece.frame pairTwist (p a).half.time
                ((p a).value (v a)).1,
              ∑ v' with ∀ b, HasTrivialEnds (q b).half.toPiece.frame pairTwist (q b).half.time
                ((q b).value (v' b)).1, s v v' := by
  exact MixedPiece.exists_forall_number_eq (N := fun _ => N) (V := fun _ => V) hL hR hq hφ hμ hpr
    hqr hS hF h hX hi hl hl' hU

end Net

end FurtherProofs.PropertyP
