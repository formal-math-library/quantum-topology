/-
The values of the diagrams of an undotted tangle.
-/
import Canon.Lemmas.CategoryTheory.PROB.Universal
import Canon.Lemmas.FurtherNotions.KirbyHandles.Undotted
import Canon.Lemmas.StatementNotions.RelativeCobordism.DiagramValue

/-!
# Values of undotted tangles

Let a strand without a direction be its own dual in the category of families of arrows between
words, with the same curls on both sides.  Then all diagrams of an undotted tangle have the same
value in this category.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.value_diagram_eq`
-/

universe v u

open CategoryTheory MonoidalCategory
open CategoryTheory.PROB (Word Congr tpow tpowAdd)
open CategoryTheory.WordCategory CategoryTheory.WordCategory.Ends

namespace FurtherNotions.KirbyHandles.Undotted

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [WordCategory C]

/-- Powers of the strand side by side are a power. -/
instance isIdentity_tpowAdd (a b : ℕ) : IsIdentity (tpowAdd (Ends.mk 1 : Ends C) a b).hom := by
  induction b with
  | zero => exact inferInstanceAs (IsIdentity (ρ_ (tpow (Ends.mk 1 : Ends C) a)).hom)
  | succ b ih =>
    exact inferInstanceAs (IsIdentity ((α_ (tpow (Ends.mk 1 : Ends C) a) (tpow (Ends.mk 1) b)
      (Ends.mk 1)).inv ≫ (tpowAdd (Ends.mk 1) a b).hom ▷ Ends.mk 1))

/-- The powers of the strand are the rows of ends. -/
theorem tpow_eq (a : ℕ) : tpow (Ends.mk 1 : Ends C) a = Ends.mk a := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (· ⊗ Ends.mk 1) ih

variable [BraidedCategory C] [ExactPairing (Ends.mk 1 : Ends C) (Ends.mk 1 : Ends C)]

variable (C) in
/-- The turning points of a strand as families of arrows. -/
def turnValue : (a b : ℕ) → Turn a b → (tpow (Ends.mk 1 : Ends C) a ⟶ tpow (Ends.mk 1) b)
  | _, _, .cup => η_ (Ends.mk 1) (Ends.mk 1) ≫ (λ_ (Ends.mk 1)).inv ▷ Ends.mk 1
  | _, _, .cap => (λ_ (Ends.mk 1)).hom ▷ Ends.mk 1 ≫ ε_ (Ends.mk 1) (Ends.mk 1)

/-- The value of the diagram of a word is the interpretation of the word. -/
theorem val_interp {a b : ℕ} (f : Word Turn a b) :
    val (Word.interp (Ends.mk 1) (turnValue C) f) = val (value C (diagram f)) := by
  induction f with
  | op g =>
    cases g
    · exact val_comp_identity _ _
    · exact val_identity_comp _ _
  | id a => exact (val_id _).trans (congrArg (fun A => ids C (number A)) (tpow_eq a))
  | comp f g hf hg => exact congrArg₂ stack hf hg
  | tensor f g hf hg =>
    rw [Word.interp_tensor, val_identity_comp, val_comp_identity, val_tensor, hf, hg]
    rfl
  | braid a b =>
    simp only [Word.interp]
    rw [val_identity_comp, val_comp_identity, tpow_eq, tpow_eq]
    rfl
  | braidInv a b =>
    simp only [Word.interp]
    rw [val_identity_comp, val_comp_identity, tpow_eq, tpow_eq]
    rfl

/-- All diagrams of an undotted tangle have the same value. -/
theorem value_diagram_eq
    (hX : Curl.curlRight (Ends.mk 1 : Ends C) = Curl.curlLeft (Ends.mk 1 : Ends C)) {a b : ℕ}
    {f g : Word Turn a b} (h : Congr TurnRelation f g) :
    value C (diagram f) = value C (diagram g) := by
  refine hom_ext ?_
  rw [← val_interp, ← val_interp]
  refine congrArg val (Word.interp_congr _ _ (fun {a b f g} h => hom_ext ?_) h)
  rw [val_interp, val_interp]
  refine congrArg val ?_
  cases h with
  | zigzag_left =>
    have h := congrArg val (ExactPairing.evaluation_coevaluation (Ends.mk 1 : Ends C) (Ends.mk 1))
    simp only [↓val_identity_comp, val_comp, val_whiskerLeft, val_whiskerRight] at h
    exact hom_ext h
  | zigzag_right =>
    have h := congrArg val (ExactPairing.coevaluation_evaluation (Ends.mk 1 : Ends C) (Ends.mk 1))
    simp only [↓val_identity_comp, val_comp, val_whiskerLeft, val_whiskerRight] at h
    exact hom_ext h
  | kink_side =>
    refine Eq.trans (hom_ext ?_) (hX.trans value_kinkLeft.symm)
    rw [Curl.curlRight, val_curl]
    rfl

end FurtherNotions.KirbyHandles.Undotted
