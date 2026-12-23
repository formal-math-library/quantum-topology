/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkTrace
import Canon.Lemmas.FurtherTheory.GraphHQFT.KinkedLoopPresentation

/-!
# The coloured loop with a kink

The loop with a kink, over a loop in the target, is coloured by an object of the degree of this loop
and a morphism that undoes the action of the degree.

## Main definitions

* `FurtherTheory.GraphHQFT.kinkedLoop.coloured`: the coloured loop.

## Main results

* `FurtherTheory.GraphHQFT.kinkedLoop.endScalar_graphValue`: its value is the trace of the twist
  followed by the morphism.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open PivotalCategoryB (scalarTrace)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.kinkedLoop

open MappedGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} (p : Path x x) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  (S : BraidedGCrossed k G C) {V : C} (hV : S.grading.component (φ (.mk p)) V)
  (j : (S.action.F (φ (.mk p))).obj V ⟶ V)

/-- The colour of the coupon along its track: above the coupon, the strand is moved by the inverse
of its degree. -/
abbrev couponColour : (S.action.F 1).obj V ⟶ (S.action.F (φ (.mk p))⁻¹).obj V :=
  (S.action.splitIso (inv_mul_cancel _) V).hom ≫ (S.action.F _).map j

/-- The loop with a kink over the loop `p`, coloured by an object of its degree and a morphism. -/
def coloured : ColouredXGraph S φ where
  toXGraph := (xGraph true p).toGGraph
  colouring := (isLoop true p φ).colouring S (fun r => degree_track true p φ r ▸ hV)
    (couponColour p φ S j)

variable [PivotalCategoryB C] [IsSpherical C]

/-- **The value of the loop with a kink** is the trace of the twist and the colour of the coupon. -/
theorem endScalar_graphValue (U : Fin (plainPresentation true p φ).components → C) (hS hU) :
    endScalar k ((plainPresentation true p φ).toSurgeryPresentation.graphValue
      (P := coloured p φ S hV j) (plainPresentation true p φ).drawing U hS hU) =
        scalarTrace k (S.crossedTwist _ V hV ≫ j) := by
  have hl := isLoop true p φ
  have hV' := fun r => degree_track true p φ r ▸ hV
  let Q := plainPresentation true p φ
  have hd : strandDegree Q.degree ((φ (.mk p))⁻¹, .inl (0 : Fin 1)) = φ (.mk p) := by
    simp [strandDegree, Q, plainPresentation]
  have hd₁ : strandDegree Q.degree ((φ (.mk p))⁻¹, .inl (0 : Fin 1)) * (φ (.mk p))⁻¹ = 1 := by
    rw [hd, mul_inv_cancel]
  refine (Q.endScalar_graphValue (P := coloured p φ S hV j) hS hU).trans ?_
  refine (scalarTrace_couponBraidHom (h := Q.row_eq) (h' := Q.wordRow_eq) ..).symm.trans ?_
  refine (scalarTrace_couponBraidHom_kink _ (c := (0 : Fin 1))
    (ColouredXGraph.plainHom (P := coloured p φ S hV j) Q.isUpright Q.tracks U) hd₁
      (labels_eq true p φ false (0 : Fin 1)) (labels_eq true p φ true (0 : Fin 1))
        (hl.hom_drawn S hV' (couponColour p φ S j) U (0 : Fin 1) (0 : Fin 1)) _ Q.row_eq
          Q.wordRow_eq).trans ?_
  exact S.scalarTrace_crossedTwist_iso hd hd₁ (inv_mul_cancel _) hV
    ((congrArg (S.grading.component · _) (degree_track true p φ (0 : Fin 1))).mp
      ((coloured p φ S hV j).colouring.colour_mem (track true p (.inl (0 : Fin 1))))) _
    (hl.colourIso S hV' (couponColour p φ S j) (0 : Fin 1)) j

end FurtherTheory.GraphHQFT.kinkedLoop
