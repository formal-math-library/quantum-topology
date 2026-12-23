/-
Unions of the same halves are connected if one of them is.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StretchMap

/-!
# Connected unions

A twisted space which is connected has an end, so it is not compact.  Hence it only depends on the
underlying space whether a twisted space is connected.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.isConnected_iff`: spaces which are mapped onto each other.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.isConnected`: unions of the same halves.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedSpace

/-- A twisted space has an end if and only if it is not compact. -/
theorem card_pos_iff (X : TwistedSpace) : 0 < X.card ↔ ¬ CompactSpace X := by
  refine ⟨fun h hX => not_isCompact_univ h isCompact_univ, fun h => ?_⟩
  by_contra! h0
  refine h ⟨(X.isEndSystem.isCompact_le 0).of_isClosed_subset isClosed_univ fun x _ => ?_⟩
  by_contra! h1
  obtain ⟨k, -⟩ := X.isEndSystem.exists_eq x (not_le.1 h1)
  exact (Fin.cast (Nat.le_zero.1 h0) k).elim0

/-- Only the underlying space matters. -/
theorem isConnected_iff {X Y : TwistedSpace} (f : X ≃ₜ Y)
    (hf : ∀ (g : Fin 2 → ℤˣ) x, f (g • x) = g • f x) : X.IsConnected ↔ Y.IsConnected := by
  have key {X Y : TwistedSpace} (f : X ≃ₜ Y) (hf : ∀ (g : Fin 2 → ℤˣ) x, f (g • x) = g • f x)
      (hX : X.IsConnected) : Y.IsConnected := by
    refine ⟨Y.card_pos_iff.2 fun h => X.card_pos_iff.1 hX.1 f.symm.compactSpace,
      fun U hU hUg hne => eq_univ_of_forall fun y => ?_⟩
    have h1 := hX.2 (f ⁻¹' U) (hU.preimage f.continuous)
      (fun g x hx => (congrArg (· ∈ U) (hf g x)).mpr (hUg g _ hx)) (hne.preimage f.surjective)
    obtain ⟨x, rfl⟩ := f.surjective y
    exact h1.superset (mem_univ x)
  exact ⟨key f hf, key f.symm fun g y => f.injective (by
    rw [hf, f.apply_symm_apply, f.apply_symm_apply])⟩

end TwistedSpace

/-- A part which is the whole space is connected if and only if the space is. -/
theorem Piece.IsPart.isConnected_iff {X Y : TwistedSpace} {f : X.toPiece → Y.toPiece}
    (hf : Piece.IsPart f) (hs : Function.Surjective f) : X.IsConnected ↔ Y.IsConnected :=
  TwistedSpace.isConnected_iff (hf.isOpenEmbedding.toHomeomorphOfSurjective hs) hf.map_smul

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **If one union of two halves is connected, then all are.** -/
theorem TwistedHalf.IsUnion.isConnected {L : TwistedHalf f A c} {R : TwistedHalf f' A' c}
    {X X' : TwistedSpace} {i k i' k'} {T T' : ℝ} (h : L.IsUnion R X i k T)
    (h' : L.IsUnion R X' i' k' T') (hX : X.IsConnected) : X'.IsConnected := by
  obtain ⟨φ, e', K, ⟨hφ, -⟩, -⟩ := h.exists_isFrameDiffeo h' zero_lt_one
  exact (TwistedSpace.isConnected_iff φ.toHomeomorph hφ.map_smul).1 hX

end FurtherProofs.PropertyP
