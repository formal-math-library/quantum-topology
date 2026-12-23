/-
Labelled pieces with the type of a fibre class.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Types

/-!
# Labelled pieces with types

The pieces of one kind are divided by a natural property.  If a piece carries two elements, and the
first one is a fibre of one of its marks, then the property is the type of this fibre class, seen
from the two elements.

## Main definitions

* `UniversalPairing.GroupPieces.restrict`: the pieces with a natural property.
* `UniversalPairing.SeifertType`: the types of fibre classes.
* `UniversalPairing.GroupPieces.ofType`: the pieces with a given type.
* `UniversalPairing.TypedKind`: the kinds of pieces, also with a type.
-/

open LowDimensionalTopology.SeifertBordered

noncomputable section

namespace UniversalPairing

/-- The pieces with a natural property. -/
def GroupPieces.restrict {C O Q : Type} {W : GroupPoints C} (L : GroupPieces W O Q)
    (P : ∀ {Γ : Type} [Group Γ], L.Pt Γ → Prop)
    (hP : ∀ {Γ Γ' : Type} [Group Γ] [Group Γ'] (e : Γ ≃* Γ') (a : L.Pt Γ), P a → P (L.map e a)) :
    GroupPieces W O Q where
  Pt Γ := {a : L.Pt Γ // P a}
  map e a := ⟨L.map e a.1, hP e a.1 a.2⟩
  map_refl a := Subtype.ext (L.map_refl a.1)
  map_trans e e' a := Subtype.ext (L.map_trans e e' a.1)
  op o := fun a => L.op o a.1
  val q := fun a => L.val q a.1
  op_map o := fun e a => L.op_map o e a.1
  val_map q := fun e a => L.val_map q e a.1

/-- **The types of fibre classes**, seen from two of the elements `Q`, the first of which is a fibre
of the mark `mark`. -/
structure SeifertType (Q : Type) where
  /-- The place of the mark. -/
  mark : Bool
  /-- The fibre. -/
  fibre : Q
  /-- The circle. -/
  circle : Q
  /-- The base is orientable. -/
  orientable : Bool
  /-- The genus of the base. -/
  genus : ℕ
  /-- The number of the exceptional fibres. -/
  card : ℕ
  /-- The orders of the exceptional fibres. -/
  order : Fin card → ℕ
  /-- The slopes of the exceptional fibres. -/
  slope : Fin card → ℤ

/-- A piece has a type. -/
def SeifertType.Holds {Q : Type} (T : SeifertType Q) (L : GroupPieces marks Bool Q) {Γ : Type}
    [Group Γ] (a : L.Pt Γ) : Prop :=
  Mark.IsFibre (L.val T.fibre a) (L.op T.mark a) ∧
    HasSeifertType T.orientable T.genus T.order T.slope (L.val T.fibre a) (L.val T.circle a)

/-- Isomorphisms keep the types of pieces. -/
theorem SeifertType.Holds.map {Q : Type} {T : SeifertType Q} {L : GroupPieces marks Bool Q}
    {Γ Γ' : Type} [Group Γ] [Group Γ'] {a : L.Pt Γ} (h : T.Holds L a) (e : Γ ≃* Γ') :
    T.Holds L (L.map e a) := by
  rw [Holds, L.val_map, L.val_map, L.op_map]
  exact ⟨h.1.map e, h.2.map e⟩

/-- The pieces with a given type. -/
def GroupPieces.ofType {Q : Type} (L : GroupPieces marks Bool Q) (T : SeifertType Q) :
    GroupPieces marks Bool Q :=
  L.restrict (T.Holds L) fun e _ h => h.map e

/-- **The kinds of labelled pieces**, also with a type.  Exceptional fibres come without types. -/
inductive TypedKind : Type 1
  /-- All pieces of a kind. -/
  | all (k : PieceKind) : TypedKind
  /-- Those with a given type. -/
  | ofType (k : PieceKind) (hk : k ≠ .fibre) (T : SeifertType k.Index) : TypedKind

/-- The elements that the pieces of a kind carry. -/
def TypedKind.Index : TypedKind → Type
  | all k => k.Index
  | ofType k _ _ => k.Index

/-- The pieces of a kind. -/
def TypedKind.pieces : ∀ k : TypedKind, GroupPieces marks Bool k.Index
  | all k => k.pieces
  | ofType k _ T => k.pieces.ofType T

end UniversalPairing
