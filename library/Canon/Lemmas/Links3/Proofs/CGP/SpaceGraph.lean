/-
Closed ribbon graphs in space read the official ribbon graphs of Euclidean space.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Insert
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DiffeomorphId
import Canon.Published3.RibbonGraph.Admissible

/-!
# Closed ribbon graphs in space

A closed ribbon graph in space, as the proofs have it (`Canon.SpaceRibbonGraph`), consists of
numbered circles, arcs and squares with colours.  It reads an official ribbon graph of Euclidean
space (`RibbonGraphB.InManifold`) when a drawing of the latter has the same strands and coupons,
with the colours translated.  Every graph on either side has a partner on the other, and the
official graph determines the other one up to isotopy.

## Main definitions

* `Published3.Links.SpaceGraph.IsReading`

## Main results

* `Published3.Links.SpaceGraph.exists_isReading_left`
* `Published3.Links.SpaceGraph.exists_isReading_right`
* `Published3.Links.SpaceGraph.IsReading.isIsotopic`
* `Published3.Links.SpaceGraph.hasProjectiveStrand_iff`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open QuantumGroup UnrolledSl2
open RibbonSkein.OtherBridge (exists_isPictureOf exists_lift_graph_eq exists_upright_chart)
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph SpaceRibbonGraph)

noncomputable section

namespace Published3.Links.SpaceGraph

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The graph `G` in space reads the ribbon graph `T` of Euclidean space: the graph of some drawing
of `T`, with its colours translated, has the same strands and coupons as `G`. -/
def IsReading (G : SpaceRibbonGraph r)
    (T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3)) : Prop :=
  ∃ (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) (Manifold.Orientation.euclidean 3))
    (R : P.diagram.Realisation), P.graph = T ∧
      EmbeddedRibbonGraph.IsCarriedBy id G.1
        (R.embedded (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
          P.diagram.not_isFree_empty).1

/-- **Every ribbon graph of Euclidean space is read by a graph in space.** -/
theorem exists_isReading_left
    (T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3)) :
    ∃ G : SpaceRibbonGraph r, IsReading G T := by
  obtain ⟨P, rfl⟩ := T.exists_graph_eq
  obtain ⟨R⟩ := P.diagram.exists_realisation
  exact ⟨R.embedded (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty, P, R, rfl, EmbeddedRibbonGraph.isCarriedBy_id _⟩

/-- **Every graph in space reads a ribbon graph of Euclidean space.** -/
theorem exists_isReading_right (G : SpaceRibbonGraph r) : ∃ T, IsReading G T := by
  obtain ⟨f, g, h₁, h₂, h₃, h₄⟩ := Canon.exists_inverse_mapColours
    (f := (CGP.Bridge.toOtherModule r).obj) (g := (CGP.Bridge.transfer r).translateCoupon)
    (CGP.Bridge.moduleEquiv r).bijective fun s t =>
      ⟨(CGP.Bridge.transfer r).translateCoupon_injective,
        (CGP.Bridge.transfer r).translateCoupon_surjective⟩
  let S : ClosedEmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) := G.substitute f g
  have hS : EmbeddedRibbonGraph.IsCarriedBy id G.1
      (S.substitute (CGP.Bridge.toOtherModule r).obj
        (CGP.Bridge.transfer r).translateCoupon).1 := by
    refine EmbeddedRibbonGraph.isCarriedBy_id_of_strandsAlong_eq ?_ ?_
    · rw [CGP.ModelBox.strandsAlong_substitute, CGP.ModelBox.strandsAlong_substitute, image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₂ q.1) rfl
    · rw [CGP.ModelBox.couponsAlong_substitute, CGP.ModelBox.couponsAlong_substitute, image_image]
      refine Eq.symm ((image_congr (g := id) ?_).trans (image_id _))
      exact fun q _ => Prod.ext (h₃ q.1) rfl
  obtain ⟨χ, hχ⟩ := exists_upright_chart
    (o := Manifold.Orientation.euclidean 3) S isOpen_univ (subset_univ _) contMDiffOn_id
    (injOn_id _) fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact Canon.isOrientationPreserving_id _ x
  obtain ⟨T, hT⟩ := exists_isPictureOf hχ
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hχ hT
  obtain ⟨R⟩ := (L.drawing hχ).diagram.exists_realisation
  refine ⟨T, L.drawing hχ, R, hL, ?_⟩
  have hLc := L.isCarriedBy_embedded hχ R (CGP.Bridge.toOtherModule r).obj
    (CGP.Bridge.transfer r).translateCoupon (CGP.weightLabelling (L.diagram hχ).colouring)
    (fun _ => rfl) ((CGP.Bridge.transfer r).labelling_colouringOf S)
  exact hS.trans contMDiff_id contMDiff_id
    (fun y => by rw [Canon.differential, mfderiv_id]; exact fun _ _ h => h)
    (EmbeddedRibbonGraph.IsCarriedBy.symm
      (φ := Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞) hLc)

variable {G G' : SpaceRibbonGraph r}
  {T : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3)}

/-- **Graphs in space that read one ribbon graph are isotopic.** -/
theorem IsReading.isIsotopic (h : IsReading G T) (h' : IsReading G' T) : G.IsIsotopic G' := by
  obtain ⟨P, R, hP, hc⟩ := h
  obtain ⟨P', R', hP', hc'⟩ := h'
  have hE := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq
    (D' := P.diagram) (D := P'.diagram) (Λ' := CGP.weightLabelling P.diagram.colouring)
    (Λ := CGP.weightLabelling P'.diagram.colouring) CGP.Bridge.toOtherObj (fun _ => rfl)
    (fun _ => rfl) (fun c c' he ha => (CGP.Bridge.transfer r).labelling_lab_eq _ _ he ha) R R'
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty P.preservesAt_chart
    P'.isEmbeddingOn P'.support_subset_nhd P'.diagram.not_isFree_empty P'.preservesAt_chart
    (by rw [← P.figure_graph, ← P'.figure_graph, hP, hP'])
  exact .trans _ _ _ (SpaceRibbonGraph.isIsotopic_of_isCarriedBy_id hc)
    (.trans _ _ _ (SpaceRibbonGraph.isIsotopic_of_isCarriedBy_id hE)
      (.symm _ _ (SpaceRibbonGraph.isIsotopic_of_isCarriedBy_id hc')))

/-- **Graphs with a projective strand.**  A graph in space has a strand of projective colour exactly
when the ribbon graph that it reads is admissible for the projective objects. -/
theorem hasProjectiveStrand_iff (h : IsReading G T) :
    G.HasProjectiveStrand ↔ RibbonGraph.IsAdmissible (isProjective (WeightModuleB r)) T := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨P, R, rfl, hc⟩ := h
    obtain ⟨e', -, -, -, -, hcol, -⟩ := hc.exists_strand e
    refine ⟨_, _, ⟨P, R.strandRibbon (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn
      P.support_subset_nhd P.diagram.not_isFree_empty e', rfl, rfl, rfl⟩, ?_⟩
    refine (CGP.Bridge.projective_toOtherObj_iff _).1 ?_
    rw [← hcol, R.strandColour_embedded] at he
    exact he
  · rintro ⟨_, _, ⟨P, ρ, hP, rfl, rfl⟩, hp⟩
    obtain ⟨R⟩ := P.diagram.exists_realisation
    refine (SpaceRibbonGraph.hasProjectiveStrand_iff_of_isIsotopic
      (h.isIsotopic ⟨P, R, hP, EmbeddedRibbonGraph.isCarriedBy_id _⟩)).2 ?_
    obtain ⟨e, -, -, rfl, -⟩ := R.exists_strand_embedded (CGP.weightLabelling P.diagram.colouring)
      P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty ρ
      (left_mem_Icc.2 zero_le_one)
    refine ⟨e, ?_⟩
    rw [R.strandColour_embedded]
    exact (CGP.Bridge.projective_toOtherObj_iff _).2 hp

end Published3.Links.SpaceGraph

end
