import Canon.Lemmas.Diagram.RationalReflect
import Canon.Published2.ConwayTangle.QuarterTurn
import Canon.Published2.ConwayTangle.Reflection
import Canon.Published2.TangleDiagram.Mirror

/-!
# Reflected tangle diagrams

For two tangle diagrams with four ends, `Diagram.IsReflection T T'` says that `T'` is `T` seen from
behind and reflected in the diagonal from SW to NE. Officially `T` is reflected in the diagonal from
NW to SE, turned by 90 degrees, and its crossings are reversed.

## Main results

* `Published2.Links.ConwayTangle.isReflection_iff`: the reflection is composed of the official
  operations.
-/

open Diagram Published2.ConwayTangle

namespace Published2.Links.ConwayTangle

/-- The tangle diagrams `D` and `D'` differ only in the numbers of their crossings and of the ends
of strands there: the four ends at each crossing are counted from opposite ones. -/
def IsRenumbered (D D' : TangleB.PD 2 2) : Prop :=
  D.loops = D'.loops ∧ ∃ f : Fin D.numCrossings ≃ Fin D'.numCrossings,
    (∀ d, D'.edge (Sum.map (Prod.map f (2 + ·)) id d) =
      Sum.map (Prod.map f (2 + ·)) id (D.edge d)) ∧
      ∀ c, D'.oddOver (f c) = D.oddOver c

/-- The reflection in the diagonal from SW to NE exchanges the corners NW and SE, and runs through
the ends of strands at a crossing in the opposite order. -/
def diagonal {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
  Sum.map (Prod.map id Neg.neg) reflectEnd d

/-- Reflecting twice changes nothing. -/
theorem diagonal_diagonal {n : ℕ} (d : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    diagonal (diagonal d) = d := by
  rcases d with ⟨c, i⟩ | p <;> simp [diagonal, reflectEnd]

/-- The official reflection and a half turn make up the reflection in the other diagonal. -/
theorem edge_quarterTurn_quarterTurn_reflect (T : TangleB.PD 2 2) (d : T.Dart) :
    (quarterTurn (quarterTurn (reflect T))).edge d = diagonal (T.edge (diagonal d)) := by
  let next : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 := Sum.elim ![endSE, endNE] ![endSW, endNW]
  let prev : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 := Sum.elim ![endNW, endSW] ![endNE, endSE]
  let flip : T.Dart → T.Dart := Sum.map (Prod.map id Neg.neg) (Equiv.swap endNE endSW)
  have h₁ : ∀ p, next (next (Equiv.swap endNE endSW p)) = reflectEnd p := by decide
  have h₂ : ∀ p, Equiv.swap endNE endSW (prev (prev p)) = reflectEnd p := by decide
  have h₁' : ∀ d : T.Dart, Sum.map id next (Sum.map id next (flip d)) = diagonal d := by
    rintro (x | p)
    · rfl
    · exact congrArg Sum.inr (h₁ p)
  have h₂' : ∀ d : T.Dart, flip (Sum.map id prev (Sum.map id prev d)) = diagonal d := by
    rintro (x | p)
    · rfl
    · exact congrArg Sum.inr (h₂ p)
  exact (h₁' _).trans (congrArg (fun x => diagonal (T.edge x)) (h₂' d))

private theorem semiconj_iff {α β : Type*} {φ : α → α} (hφ : ∀ d, φ (φ d) = d) {N R : α → β}
    (h : ∀ d, N (φ d) = R d) (e : α → α) (e' : β → β) :
    (∀ x, e' (R x) = R (e x)) ↔ ∀ d, e' (N d) = N (φ (e (φ d))) := by
  refine ⟨fun H d => ?_, fun H x => ?_⟩
  · rw [h, ← H, ← h, hφ]
  · rw [← h, H, hφ, h]

/-- **The reflected diagrams agree.** The proofs call `T'` the reflection of `T` exactly if `T'` is,
up to the numbers of the crossings and of the ends there, the official reflection of `T`, turned
twice by 90 degrees and with all crossings reversed. -/
theorem isReflection_iff (T T' : TangleB.PD 2 2) : IsReflection T T' ↔
    IsRenumbered (Published2.TangleDiagram.mirror (quarterTurn (quarterTurn (reflect T)))) T' := by
  refine and_congr Iff.rfl (exists_congr fun f => and_congr ?_ Iff.rfl)
  refine (semiconj_iff diagonal_diagonal (N := Sum.map (Prod.map f (2 + ·)) id) ?_ _ _).trans
    (forall_congr' fun d => Eq.congr rfl
      (congrArg _ (edge_quarterTurn_quarterTurn_reflect T d).symm))
  rintro (⟨c, i⟩ | p)
  · exact congrArg (fun j => Sum.inl (f c, j)) (sub_eq_add_neg 2 i).symm
  · rfl

end Published2.Links.ConwayTangle
