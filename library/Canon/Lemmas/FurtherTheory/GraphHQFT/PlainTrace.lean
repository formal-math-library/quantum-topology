/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertCoupons
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightValue

/-!
# The value of a presentation without coupons on the link

* `FurtherTheory.GraphHQFT.PlainPresentation.endScalar_graphValue`: the value of the coloured graph
  is the invariant of the closed braid with the coupons of the graph.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w w' v' v u

namespace FurtherTheory.GraphHQFT.PlainPresentation

open FieldTheoryResults.SurgeryHQFT (layerTop layerBottom couponBraidTrace)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

/-- The braid word leads from the outputs of the coupons back to their inputs. -/
theorem wordRow_layer {P : GGraph X x} (Q : PlainPresentation φ P) : wordRow Q.degree Q.word
    (layerBottom (fun c => GGraph.plainLabels φ Q.tracks true (.inl c)) (fun _ => 1) Q.page) =
      layerTop (fun c => GGraph.plainLabels φ Q.tracks false (.inl c)) (fun _ => 1) Q.page :=
  (congrArg (wordRow _ _) (layerBottom_one _)).trans
    (Q.wordRow_eq.trans ((layerTop_one _).trans Q.row_eq).symm)

variable {P : ColouredXGraph S φ} (Q : PlainPresentation φ P.toXGraph) {V : Fin Q.components → C}

include Q in
/-- The colours in the drawing have the degrees of their strands. -/
theorem plainColour_mem
    (hV : ∀ i, S.grading.component (Q.toSurgeryPresentation.linkDegree φ Q.linkTrack i) (V i)) :
    ∀ a, S.grading.component (Q.degree a) (P.plainColour Q.tracks V a) :=
  Sum.rec (fun r => Q.degree_arc r ▸ P.colouring.colour_mem (Q.tracks (.inl r)).2)
    fun i => Q.linkDegree_eq i ▸ hV i

variable [PivotalCategoryB C]

/-- **The value of the coloured graph** is the invariant of the closed braid with the coupons of the
graph. -/
theorem endScalar_graphValue (hS : S.IsGRibbon) (hV) :
    endScalar k (Q.toSurgeryPresentation.graphValue (P := P) Q.drawing V hS hV) =
      couponBraidTrace S (P.plainColour Q.tracks V)
        (fun c => GGraph.plainLabels φ Q.tracks false (.inl c))
        (fun c => GGraph.plainLabels φ Q.tracks true (.inl c)) (fun _ => 1)
        (ColouredXGraph.plainHom Q.isUpright Q.tracks V) Q.degree (Q.plainColour_mem hV) Q.word
        Q.page Q.wordRow_layer := by
  have key : ∀ {d page} (_ : Q.toSurgeryPresentation.degree φ Q.tracks Q.linkTrack = d)
      (_ : Q.couponPage.map (passLink fun i => (1, .inr i)) = page)
      (hd : ∀ a, S.grading.component (d a) (P.plainColour Q.tracks V a)) (h),
      endScalar k (Q.toSurgeryPresentation.graphValue (P := P) Q.drawing V hS hV) =
        couponBraidTrace S (P.plainColour Q.tracks V)
          (fun c => GGraph.plainLabels φ Q.tracks false (.inl c))
          (fun c => GGraph.plainLabels φ Q.tracks true (.inl c)) (fun _ => 1)
          (ColouredXGraph.plainHom Q.isUpright Q.tracks V) d hd Q.word page h := by
    rintro _ _ rfl rfl hd h
    exact SurgeryPresentation.endScalar_graphValue (P := P) Q.isUpright Q.drawing V hS hV rfl hd h
  exact key Q.degree_eq Q.map_couponPage _ _

end FurtherTheory.GraphHQFT.PlainPresentation
