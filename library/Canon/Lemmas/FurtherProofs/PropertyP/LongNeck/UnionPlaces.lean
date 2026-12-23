/-
Places for insertions in unions of two halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangedHole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement

/-!
# Places in unions

Places for insertions in both halves, in front of the neck, are such places in every union of the
halves.

## Main results

* `FurtherProofs.PropertyP.IsSeparated.of_injOn`
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_places`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Images of disjoint surfaces are disjoint, if the map is injective near the surfaces. -/
theorem IsSeparated.of_injOn {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    {U : Set X} (hf : InjOn f U) {l : List (Place X)} {l' : List (Place Y)}
    (hl : ∀ p ∈ l, p.zeros ⊆ U) (h : List.Forall₂ (Place.IsImage f) l l') :
    IsSeparated l ↔ IsSeparated l' := by
  induction h with
  | nil => simp [IsSeparated]
  | @cons p p' l l' hp h ih =>
    obtain ⟨hpU, hl⟩ := List.forall_mem_cons.1 hl
    rw [IsSeparated, IsSeparated, List.pairwise_cons, List.pairwise_cons]
    refine and_congr ?_ (ih hl)
    have h1 := Place.forall_zeros_iff h (P := (· ∉ p'.zeros))
    simp only [disjoint_right]
    refine Iff.symm (h1.trans (forall₂_congr fun r hr => forall₂_congr fun x hx => ?_))
    rw [hp.zeros_eq, hf.mem_image_iff hpU (hl r hr hx)]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

namespace TwistedHalf

/-- Surfaces in front of the neck are disjoint in the union if and only if they are so in the
halves. -/
theorem IsUnion.isSeparated_append_iff (h : L.IsUnion R X i k T) {l : List (Place L.toPiece)}
    {m : List (Place R.toPiece)} {l' m' : List (Place X.toPiece)}
    (hl : ∀ p ∈ l, p.zeros ⊆ {x | L.neckTime x < 1})
    (hm : ∀ p ∈ m, p.zeros ⊆ {x | R.neckTime x < 1})
    (hl' : List.Forall₂ (Place.IsImage i) l l') (hm' : List.Forall₂ (Place.IsImage k) m m') :
    IsSeparated (l' ++ m') ↔ IsSeparated l ∧ IsSeparated m := by
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hi : {x | L.neckTime x < 1} ⊆ i.source := fun x (hx : L.neckTime x < 1) => by
    rw [hσ.left.source_eq]
    exact hx.trans_le (by linarith)
  have hk : {x | R.neckTime x < 1} ⊆ k.source := fun x (hx : R.neckTime x < 1) => by
    rw [hσ.right.source_eq]
    exact hx.trans_le (by linarith)
  have h1 := (Place.forall_zeros_iff hl' (P := fun y => σ y < 1 - T)).2 fun p hp x hx => by
    have h2 : L.neckTime x < 1 := hl p hp hx
    linarith [hσ.left.apply_eq x (by linarith)]
  have h2 := (Place.forall_zeros_iff hm' (P := fun y => -σ y < 1 - T)).2 fun p hp x hx => by
    have h2 : R.neckTime x < 1 := hm p hp hx
    linarith [hσ.right.apply_eq x (by linarith)]
  rw [IsSeparated.of_injOn (i.injOn.mono hi) hl hl', IsSeparated.of_injOn (k.injOn.mono hk) hm hm']
  refine List.pairwise_append.trans (and_congr_right fun _ => and_iff_left fun p hp r hr => ?_)
  exact disjoint_left.2 fun y hy hy' => by linarith [h1 p hp y hy, h2 r hr y hy']

/-- **Places in front of the neck** are places in every union. -/
theorem IsUnion.exists_places (h : L.IsUnion R X i k T) {l : List (Place L.toPiece)}
    {m : List (Place R.toPiece)} (hl : ∀ p ∈ l, p.region ⊆ {x | L.neckTime x < 1})
    (hm : ∀ p ∈ m, p.region ⊆ {x | R.neckTime x < 1}) :
    ∃ l' m' : List (Place X.toPiece), List.Forall₂ (Place.IsImage i) l l' ∧
      List.Forall₂ (Place.IsImage k) m m' := by
  have hT := h.one_le
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have key {Y : Piece (Fin 2 → ℤˣ) pairTwist} {j : Y → X} {U : Set Y}
      (hj : Piece.IsPartOn (X := Y) (Y := X.toPiece) j U) {l : List (Place Y)}
      (hl : ∀ p ∈ l, p.region ⊆ U) :
      ∃ l' : List (Place X.toPiece), List.Forall₂ (Place.IsImage j) l l' := by
    induction l with
    | nil => exact ⟨[], .nil⟩
    | cons p l ih =>
      obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
      obtain ⟨p', hp'⟩ := Place.exists_isImage hj hp
      obtain ⟨l', hl'⟩ := ih hl
      exact ⟨p' :: l', .cons hp' hl'⟩
  have h1 : 1 ≤ 2 * T - 0 := by linarith
  obtain ⟨l', hl'⟩ := key (IsLongNeck.isPartOn (L := L.toPiece) (X := X.toPiece) hσ le_rfl)
    fun p hp x hx => (hl p hp hx).trans_le h1
  obtain ⟨m', hm'⟩ := key (IsLongNeck.isPartOn (L := R.toPiece) (X := X.toPiece) hσ.symm le_rfl)
    fun p hp x hx => (hm p hp hx).trans_le h1
  exact ⟨l', m', hl', hm'⟩

end TwistedHalf

end FurtherProofs.PropertyP
