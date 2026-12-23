/-
The full turn of a bundle of strands is the twist of the category of framed tangles.
-/
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.HalfTurn

/-!
# Full turns of bundles of strands

The proofs draw the full turn of a bundle of strands as a layered word,
`Canon.Skein.RibbonLevel.fullTurnWord`: two half turns with one curl on each strand between them.
A layered word is read in a ribbon category by sending its crossings to braidings and its extrema to
the morphisms of duality.  In every ribbon category the positive full turn becomes the twist and the
negative one its inverse.  In the category of framed tangles, with a colour standing for the upward
strand, a word becomes the framed tangle that it draws, so the full turn is the official twist.

## Main results

* `Published2.Links.FullTurn.eval_fullTurnWord_true`, `eval_fullTurnWord_false`: the two full turns
  in any ribbon category.
* `Published2.Links.FullTurn.framedTangle_fullTurnWord`: the positive full turn is
  `TangleB.FT.twist`, for every bundle of strands.
-/

open CategoryTheory MonoidalCategory Canon Canon.SlicedTangle Canon.Skein.RibbonLevel

namespace Published2.Links.FullTurn

universe v u w

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {κ : Type w} (F : κ → C) (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)

/-- **The positive full turn is the twist** of every ribbon category, for every bundle of coloured
strands. -/
theorem eval_fullTurnWord_true (s : List (TangleEnd κ)) :
    let _ := TensorCat.toOtherRibbonCategory θ hθ
    evalPath F (noCouponMap F) (fullTurnWord true s) (isPath_fullTurnWord true s) =
      θ.hom.app (endsObject F s) := by
  intro _
  have h := DiagramCategory.evaluation_map_twist (respectsCouponMoves_noCoupon F) ⟨s⟩
  refine Eq.trans ?_ h
  obtain ⟨p, p', e⟩ := wordIsotopic_fullTurnWord_true (Coupon := NoCoupon κ) s
  exact eval_eq_of_equivalent (respectsCouponMoves_noCoupon F) e

/-- **The negative full turn is the inverse of the twist**. -/
theorem eval_fullTurnWord_false (s : List (TangleEnd κ)) :
    let _ := TensorCat.toOtherRibbonCategory θ hθ
    evalPath F (noCouponMap F) (fullTurnWord false s) (isPath_fullTurnWord false s) =
      θ.inv.app (endsObject F s) := by
  intro _
  have ht := eval_fullTurnWord_true F θ hθ s
  obtain ⟨p, p', e⟩ := wordIsotopic_fullTurnWord_cancel (Coupon := NoCoupon κ) true s
  have h := eval_eq_of_equivalent (respectsCouponMoves_noCoupon F) e
  have h' := (evalPath_append F (noCouponMap F) (isPath_fullTurnWord true s)
    (isPath_fullTurnWord false s) p).symm.trans h
  rw [← cancel_epi (θ.hom.app (endsObject F s)), ← ht]
  refine h'.trans ?_
  rw [ht]
  exact (θ.hom_inv_id_app (endsObject F s)).symm

end Ribbon

section Framed

/-- The strands coloured by the upward strand stand for the word of their directions. -/
theorem endsObject_strand : ∀ s : List (TangleEnd Unit),
    endsObject (fun _ ↦ TangleB.FT.of [false]) s = TangleB.FT.of (s.map fun a ↦ !a.2)
  | [] => rfl
  | ((), true) :: s => congrArg (TangleB.FT.of [false] ⊗ ·) (endsObject_strand s)
  | ((), false) :: s => congrArg (TangleB.FT.of [true] ⊗ ·) (endsObject_strand s)

/-- **The positive full turn of a bundle of strands is the twist of the category of framed tangles**
at the word of the directions of the strands. -/
theorem framedTangle_fullTurnWord (s : List (TangleEnd Unit)) :
    let _ := TensorCat.toOtherRibbonCategory TangleB.FT.twist TangleB.FT.isRibbon_twist
    evalPath (fun _ ↦ TangleB.FT.of [false]) (noCouponMap _) (fullTurnWord true s)
        (isPath_fullTurnWord true s) =
      eqToHom (endsObject_strand s) ≫
        TangleB.FT.twist.hom.app (TangleB.FT.of (s.map fun a ↦ !a.2)) ≫
          eqToHom (endsObject_strand s).symm := by
  intro _
  have key : ∀ {X Y : TangleB.FT} (h : X = Y), TangleB.FT.twist.hom.app X =
      eqToHom h ≫ TangleB.FT.twist.hom.app Y ≫ eqToHom h.symm := by
    rintro X _ rfl
    simp
  exact (eval_fullTurnWord_true _ _ TangleB.FT.isRibbon_twist s).trans (key _)

end Framed

end Published2.Links.FullTurn
