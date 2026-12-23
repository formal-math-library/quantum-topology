/-
Labelled pieces with types are finitely many, and their values generate their stabilisers.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.FinitePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.TamePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Kinds

/-!
# Pieces with a natural property

If a group has finitely many pieces of one kind up to conjugation, then it has finitely many of them
with a natural property, and these have the same stabilisers.  So what is known of the labelled
pieces of each kind holds for those with a given type.

## Main definitions

* `UniversalPairing.TypedKind.generators`: the elements whose values generate the stabilisers.

## Main results

* `UniversalPairing.TypedKind.isFiniteAt`, `UniversalPairing.TypedKind.isGenerated`: all kinds.
-/

namespace UniversalPairing

section Restrict

variable {C O Q : Type} {W : GroupPoints C} {L : GroupPieces W O Q}
  {P : ∀ {Γ : Type} [Group Γ], L.Pt Γ → Prop}
  {hP : ∀ {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (a : L.Pt Γ), P a → P (L.map e a)}

/-- Finitely many pieces with a natural property, up to conjugation. -/
theorem GroupPieces.isFiniteAt_restrict {Γ : Type} [Group Γ] (h : L.IsFiniteAt Γ) :
    (L.restrict P hP).IsFiniteAt Γ := by
  obtain ⟨F, hF, h⟩ := h
  exact ⟨Subtype.val ⁻¹' F, hF.preimage Subtype.val_injective.injOn, fun w => h w.1⟩

/-- The stabilisers of the pieces with a natural property. -/
theorem GroupPieces.IsGenerated.restrict {T : Set Q} (h : L.IsGenerated T) :
    (L.restrict P hP).IsGenerated T where
  map_conj_val p q hq := Subtype.ext (h.map_conj_val p.1 q hq)
  mem_closure p _ e := h.mem_closure p.1 (congrArg Subtype.val e)

end Restrict

namespace TypedKind

/-- The elements whose values generate the stabiliser of a piece. -/
def generators : ∀ k : TypedKind, Set k.Index
  | all k => k.generators
  | ofType k _ _ => k.generators

/-- **Finitely many pieces of each kind** up to conjugation. -/
theorem isFiniteAt {Γ : Type} [Group Γ] (h : ∀ k : PieceKind, k.pieces.IsFiniteAt Γ) :
    ∀ k : TypedKind, k.pieces.IsFiniteAt Γ
  | all k => h k
  | ofType k _ _ => GroupPieces.isFiniteAt_restrict (hP := fun e _ h => h.map e) (h k)

/-- **The values of a piece generate its stabiliser.** -/
theorem isGenerated : ∀ k : TypedKind, k.pieces.IsGenerated k.generators
  | all k => k.isGenerated
  | ofType k _ _ => k.isGenerated.restrict (hP := fun e _ h => h.map e)

end TypedKind

end UniversalPairing
