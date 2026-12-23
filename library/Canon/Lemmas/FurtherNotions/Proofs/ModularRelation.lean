/-
The relations between the moves of the torus with one hole.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMoves
import Canon.Lemmas.FurtherNotions.TriangleMoves

/-!
# The relations of the torus with one hole

Bakalov and Kirillov impose two relations for the torus with one hole: the square of the S-move `S`
is a braiding, and `(ST)³ = S²`, where `T` is the Dehn twist about the cut.  It follows that `S⁴` is
the inverse of the Dehn twist about the boundary circle.  All three are closed paths of moves.

## Main results

* `FurtherNotions.exists_isSMove_isBraidingMove`: two S-moves lead where a braiding move leads.
* `FurtherNotions.exists_isDehnTwistMove_isSMove`: the relation `(ST)³ = S²`.
* `FurtherNotions.exists_isSMove_isDehnTwistMove`: four S-moves undo the twist about the boundary.
-/

open scoped Manifold ContDiff
open Set Surface Surface.Planar FurtherTheory
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open BordismPresentation.GenusZero AdditionalLemmas.Lego

noncomputable section

namespace FurtherNotions

section

variable {a b g s : homeoGroup eSurface.orientation (∅ : Set Body)}

/-- The twists about the curve and the seam satisfy the **braid relation**. -/
theorem loopAction_braid (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    loopAction a * loopAction b * loopAction a = loopAction b * loopAction a * loopAction b := by
  obtain ⟨a1, a2⟩ := loopAction_curve ha
  obtain ⟨b1, b2⟩ := loopAction_seam hb
  simp only [← map_mul]
  refine loopAction_ext ?_ ?_ <;>
    simp only [map_mul, MulAut.mul_apply, map_inv, a1, a2, b1, b2] <;> group

/-- The twist move about the boundary. -/
theorem isTwistMove_pow_four (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b)) :
    (imageMarking g marking).IsTwistMove (imageMarking (g * (a * b * a) ^ 4) marking) := by
  obtain ⟨t, c, d, hd, hc, ht, -⟩ := exists_boundaryTwist
  rw [imageMarking_mul]
  refine isTwistMove_imageMarking g ⟨c, _, .inr ⟨d, hd, hc⟩, ?_, isImage_imageMarking _ marking⟩
  rwa [← mk_eq_mk_iff_loopAction.2 (loopAction_boundary ha hb hd hc ht)]

/-- The S-move, for any homeomorphism in the class of the product of three twists. -/
theorem isSMove_of_loopAction (ha : IsLeftDehnTwist eSurface.orientation curve (HomeoMod.mk a))
    (hb : IsLeftDehnTwist eSurface.orientation seam (HomeoMod.mk b))
    (hs : loopAction s = loopAction (a * b * a)) :
    (imageMarking g marking).IsSMove (imageMarking (g * s⁻¹) marking) := by
  rw [imageMarking_mul]
  refine isSMove_imageMarking g ⟨curve, rfl, chart, isStandardChart_chart, chart_holes, a, b, s,
    ha, ?_, mk_eq_mk_iff_loopAction.2 hs, ?_⟩
  · rwa [image_longitude isStandardChart_chart chart_holes]
  · have := isImage_imageMarking s (imageMarking s⁻¹ marking)
    rwa [← imageMarking_mul, mul_inv_cancel, imageMarking_one] at this

end

/-- **The markings of the torus with one hole** are indexed by its homeomorphisms.  The Dehn twist
moves multiply these by the twist about the curve or about the boundary, and the S-moves divide them
by the product of three twists.  Some braiding moves divide them by its square. -/
theorem exists_markingMap :
    ∃ (a b : homeoGroup eSurface.orientation (∅ : Set Body))
      (f : homeoGroup eSurface.orientation (∅ : Set Body) →
        FurtherTheory.Marking eSurface IsStraightTriangle),
      loopAction a * loopAction b * loopAction a = loopAction b * loopAction a * loopAction b ∧
      Function.Surjective f ∧ (∀ g, IsDehnTwistMove (f g) (f (g * a))) ∧
      (∀ g, IsDehnTwistMove (f g) (f (g * (a * b * a) ^ 4))) ∧
      (∀ g s, loopAction s = loopAction (a * b * a) → IsSMove (f g) (f (g * s⁻¹))) ∧
      ∃ k, loopAction k = loopAction ((a * b * a) ^ 2) ∧
        ∀ g, IsBraidingMove (f g) (f (g * k⁻¹)) := by
  obtain ⟨a, b, ha, hb, -⟩ := exists_leftTwists
  obtain ⟨k, hk, hka⟩ := exists_sideBraiding (g := 1) ha hb
  have hf (g : homeoGroup eSurface.orientation (∅ : Set Body)) :
      (imageMarking g marking).IsStandard := isStandard_imageMarking g isStandard_marking
  refine ⟨a, b, fun g => Marking.seamTriangleEquiv isOfType_body (by norm_num) ⟨_, hf g⟩,
    loopAction_braid ha hb, fun M => ?_,
    fun g => TriangleMoves.isDehnTwistMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      (isTwistMove ha),
    fun g => TriangleMoves.isDehnTwistMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      (isTwistMove_pow_four ha hb),
    fun g s hs => TriangleMoves.isSMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      (isSMove_of_loopAction ha hb hs),
    k, hka, fun g => TriangleMoves.isBraidingMove ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ?_⟩
  · obtain ⟨⟨A, hA⟩, rfl⟩ := (Marking.seamTriangleEquiv isOfType_body (by norm_num)).surjective M
    obtain ⟨g, rfl⟩ := exists_eq_imageMarking hA
    exact ⟨g, rfl⟩
  · have := isBraidingMove_imageMarking (g * k⁻¹) hk
    rwa [← imageMarking_mul, ← imageMarking_mul, one_mul, mul_one, inv_mul_cancel_right] at this

/-- **Two S-moves** of the torus with one hole lead where a braiding move leads: `S²` is a
braiding. -/
theorem exists_isSMove_isBraidingMove (M : FurtherTheory.Marking eSurface IsStraightTriangle) :
    ∃ N M' : FurtherTheory.Marking eSurface IsStraightTriangle,
      IsSMove M N ∧ IsSMove N M' ∧ IsBraidingMove M M' := by
  obtain ⟨a, b, f, -, hf, -, -, hS, k, hk, hB⟩ := exists_markingMap
  obtain ⟨g, rfl⟩ := hf M
  refine ⟨_, _, hS g _ rfl, ?_, hB g⟩
  convert hS _ (k * (a * b * a)⁻¹) ?_ using 2
  · group
  · rw [map_mul, hk, map_pow, map_inv, sq, mul_inv_cancel_right]

/-- **The relation `(ST)³ = S²`** of the torus with one hole.  Dehn twist moves and S-moves in turn,
three of each, lead from any marking to one where two S-moves lead too. -/
theorem exists_isDehnTwistMove_isSMove (M : FurtherTheory.Marking eSurface IsStraightTriangle) :
    ∃ M₁ M₂ M₃ M₄ M₅ M₆ N : FurtherTheory.Marking eSurface IsStraightTriangle,
      IsDehnTwistMove M M₁ ∧ IsSMove M₁ M₂ ∧ IsDehnTwistMove M₂ M₃ ∧ IsSMove M₃ M₄ ∧
        IsDehnTwistMove M₄ M₅ ∧ IsSMove M₅ M₆ ∧ IsSMove M N ∧ IsSMove N M₆ := by
  obtain ⟨a, b, f, h, hf, hT, -, hS, -⟩ := exists_markingMap
  obtain ⟨g, rfl⟩ := hf M
  refine ⟨_, _, _, _, _, _, _, hT g, hS _ _ rfl, hT _, hS _ _ rfl, hT _, hS _ _ rfl, hS g _ rfl, ?_⟩
  convert hS _ (a * b * a * b * a * b * (a * b * a)⁻¹) ?_ using 2
  · group
  · simp only [map_mul, map_inv]
    rw [mul_inv_eq_iff_eq_mul]
    nth_rw 3 [h]
    group

/-- **Four S-moves** of the torus with one hole undo the Dehn twist move about the boundary. -/
theorem exists_isSMove_isDehnTwistMove (M : FurtherTheory.Marking eSurface IsStraightTriangle) :
    ∃ M₁ M₂ M₃ M₄ : FurtherTheory.Marking eSurface IsStraightTriangle,
      IsSMove M M₁ ∧ IsSMove M₁ M₂ ∧ IsSMove M₂ M₃ ∧ IsSMove M₃ M₄ ∧ IsDehnTwistMove M₄ M := by
  obtain ⟨a, b, f, -, hf, -, hT, hS, -⟩ := exists_markingMap
  obtain ⟨g, rfl⟩ := hf M
  refine ⟨_, _, _, _, hS g _ rfl, hS _ _ rfl, hS _ _ rfl, hS _ _ rfl, ?_⟩
  convert hT _ using 2
  simp [pow_succ, mul_assoc]

end FurtherNotions
