import Canon.Bridge.Proofs.CGP.DrawingEmbedding
import Canon.Bridge.Proofs.CGP.Graph.Figure
import Canon.Bridge.Proofs.CGP.Picture.LiftGraph
import Canon.Bridge.Proofs.CGP.Picture.ShownLabel
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy

/-!
# Graphs with one picture are isotopic

A closed ribbon graph given by framed curves and squares is, up to isotopy, determined by its
picture: the graph is isotopic to the normal form of every drawing of the picture.

## Main results

* `Published2.Links.RibbonGraph.isIsotopic_embedded`: a graph and the drawings of its picture.
* `Published2.Links.RibbonGraph.isIsotopic_of_isPictureOf`: two graphs with one picture.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph CouponColour CouponLabel TangleEnd)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The label of a coupon is determined by its lines of ends and its colour as an arrow. -/
theorem label_ext : ∀ {l l' : CouponLabel V (CouponColour V)}, l.bottom = l'.bottom →
    l.top = l'.top → labelArrow l = labelArrow l' → l = l' := by
  rintro ⟨s, t, f⟩ ⟨s', t', f'⟩ h1 h2 h
  obtain rfl : s = s' := h1
  obtain rfl : t = t' := h2
  have h' := (Arrow.mk_inj _ _).1 h
  simp only [labelColour, Iso.cancel_iso_hom_left] at h'
  obtain rfl : f = f' := (cancel_mono _).1 h'
  rfl

open RibbonGraphB in
/-- Coupons of two diagrams with the same ends and the same colour have the same label. -/
theorem colourLabelling_lab_eq {A B A' B' : Boundary V} (D : Diagram A B) (D' : Diagram A' B')
    (c : Fin D.graph.coupons) (c' : Fin D'.graph.coupons) (h : ∀ top, D.ends c top = D'.ends c' top)
    (hc : Arrow.mk (D.colouring.coupon c) = Arrow.mk (D'.colouring.coupon c')) :
    D.colourLabelling.lab c = D'.colourLabelling.lab c' :=
  label_ext (h false) (h true) ((D.labelArrow_colourLabelling c).trans
    (hc.trans (D'.labelArrow_colourLabelling c').symm))

/-- Taking the colours and the morphisms of the coupons as they are. -/
def sameCoupon {s t : List (TangleEnd V)} (f : CouponColour V s t) :
    CouponColour V (s.map (Prod.map id id)) (t.map (Prod.map id id)) :=
  cast (by simp) f

/-- Taking colours and morphisms as they are keeps a label. -/
theorem mapColours_sameCoupon : ∀ l : CouponLabel V (CouponColour V),
    l.mapColours id sameCoupon = l := by
  have key : ∀ (s t s' t' : List (TangleEnd V)) (f : CouponColour V s t) (hs : s' = s)
      (ht : t' = t) (h : CouponColour V s t = CouponColour V s' t'),
      (⟨s', t', cast h f⟩ : CouponLabel V (CouponColour V)) = ⟨s, t, f⟩ := by
    rintro s t _ _ f rfl rfl h
    rfl
  rintro ⟨s, t, f⟩
  exact key _ _ _ _ f (by simp) (by simp) _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {S S' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A : RibbonGraphB.InManifold V o}

/-- The labels of a graph read in space are the labels of the graph. -/
theorem colourLabelling_diagram (L : Lift φ S) (hφ : IsUprightIn φ S) (c : Fin S.1.numCoupons) :
    (L.diagram hφ).colourLabelling.lab c = S.1.label c :=
  label_ext (baseEnds_colouringOf S c false) (baseEnds_colouringOf S c true)
    (((L.diagram hφ).labelArrow_colourLabelling c).trans (arrow_colouringOf S c))

/-- The normal form of a drawing of a ribbon graph in the manifold. -/
abbrev normalForm (P : RibbonGraphB.InManifold.Drawing V o) (R : P.diagram.Realisation) :
    ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M :=
  R.embedded P.diagram.colourLabelling P.isEmbeddingOn P.support_subset_nhd
    P.diagram.not_isFree_empty

variable [T2Space M]

/-- **Drawings of one ribbon graph have isotopic normal forms.** -/
theorem isIsotopic_normalForm {P P' : RibbonGraphB.InManifold.Drawing V o}
    (h : P.graph = P'.graph) (R : P.diagram.Realisation) (R' : P'.diagram.Realisation) :
    (normalForm P R).IsIsotopic (normalForm P' R') :=
  (RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq (D := P'.diagram) (D' := P.diagram)
    id (fun _ => rfl) (fun _ => rfl)
    (fun c c' he ha => colourLabelling_lab_eq P'.diagram P.diagram c c' he ha) R R'
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty P.preservesAt_chart
    P'.isEmbeddingOn P'.support_subset_nhd P'.diagram.not_isFree_empty P'.preservesAt_chart
    (P.figure_graph.symm.trans ((congrArg _ h).trans P'.figure_graph))).isIsotopic

/-- **A graph is isotopic to the normal form of every drawing of its picture.** -/
theorem isIsotopic_embedded (hφ : IsUprightIn φ S) {P : RibbonGraphB.InManifold.Drawing V o}
    (hP : IsPictureOf S P.graph) (R : P.diagram.Realisation) :
    S.IsIsotopic (normalForm P R) := by
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hφ hP
  obtain ⟨R'⟩ := (L.drawing hφ).diagram.exists_realisation
  have h := L.isCarriedBy_embedded hφ R' id sameCoupon (L.diagram hφ).colourLabelling
    (fun _ => rfl) fun c => (colourLabelling_diagram L hφ c).trans (mapColours_sameCoupon _).symm
  have h' : EmbeddedRibbonGraph.IsCarriedBy id (normalForm (L.drawing hφ) R').1 S.1 := by
    obtain ⟨eL, eE, eC, hL, hE, hC, hρ, hl, he⟩ := h
    exact ⟨eL, eE, eC, hL, hE, fun c => (mapColours_sameCoupon _).symm.trans (hC c), hρ, hl, he⟩
  exact (Relation.EqvGen.symm _ _ h'.isIsotopic).trans _ _ _ (isIsotopic_normalForm hL R' R)

/-- **Two graphs with one picture are isotopic.** -/
theorem isIsotopic_of_isPictureOf (hφ : IsUprightIn φ S) {φ' : SpaceChart o}
    (hφ' : IsUprightIn φ' S') (hA : IsPictureOf S A) (hA' : IsPictureOf S' A) :
    S.IsIsotopic S' := by
  obtain ⟨L, rfl⟩ := exists_lift_graph_eq hφ hA
  obtain ⟨R⟩ := (L.drawing hφ).diagram.exists_realisation
  exact (isIsotopic_embedded hφ hA R).trans _ _ _
    (Relation.EqvGen.symm _ _ (isIsotopic_embedded hφ' hA' R))

end Published2.Links.RibbonGraph

end
