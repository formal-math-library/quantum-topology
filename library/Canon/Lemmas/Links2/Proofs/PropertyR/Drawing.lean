/-
The intersection graphs of a surgery sphere and a good level are an official drawn pair.
-/
import Canon.Lemmas.Links2.Proofs.LabelledGraph.Basic
import Canon.Lemmas.Links2.Proofs.Surface.SphereGraph
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.Drawing
import Canon.Published2.IntersectionGraphs

/-!
# The intersection graphs of a surgery sphere and a good level

A surgery sphere and a good level of the knot meet in arcs, which the proof of Property R draws on
both spheres as graphs whose vertices are discs.  If the discs are shrunk to their centres, these
are the official intersection graphs of two punctured spheres.

## Main definitions

* `Published2.Links.PropertyR.drawnPair D`: the official pair of intersection graphs of a drawing.

## Main results

* `Published2.Links.PropertyR.first_drawnPair`, `Published2.Links.PropertyR.second_drawnPair`: its
  labelled graphs are those of the proofs.
* `Published2.Links.PropertyR.firstDrawing_drawnPair`,
  `Published2.Links.PropertyR.secondDrawing_drawnPair`: it is drawn in the same way.
-/

open Canon.PropertyR Published2.Links.LabelledGraph Metric

noncomputable section

namespace Published2.Links.PropertyR

/-- A graph in the sphere draws a labelled graph if the rotation follows the labels. -/
private theorem isDrawing {V : Type*} {m : ℕ} (Γ : Canon.LabelledGraph V m)
    {G : Surface.EmbeddedSphereGraph V (V × ZMod m)} (hb : ∀ d, G.base d = d.1)
    (hf : ∀ d, G.flip d = Γ.edge d)
    (hr : ∀ d, G.rotation d = (d.1, if Γ.sign d.1 then d.2 + 1 else d.2 - 1)) :
    IntersectionGraphs.IsDrawing (graphEquiv V m Γ) G :=
  ⟨hb, hf, fun d => (hr d).trans (Prod.ext rfl (if_congr signOf_eq_one_iff.symm rfl rfl))⟩

variable {K : Canon.Knot} {S : SurgerySphere K} {L : S.GoodLevel} (D : L.Drawing)

/-- The labelled graphs on the surgery sphere and on the level have the same edges and label each
other. -/
def pairing : (graphEquiv _ _ D.markMap).Pairing (graphEquiv _ _ D.pointMap) where
  endpoint := Equiv.prodComm _ _
  endpoint_partner d := (D.flip_swap d.swap).symm
  label := id
  fst_endpoint _ := rfl
  vertexSign_label _ := rfl
  shift := 0
  periodic_label _ := congrArg id (add_zero _)
  exists_nsmul_of_label_eq i j h := ⟨0, by simpa using h.symm⟩
  label' := id
  fst_endpoint_symm _ := rfl
  vertexSign_label' _ := rfl
  shift' := 0
  periodic_label' _ := congrArg id (add_zero _)
  exists_nsmul_of_label'_eq i j h := ⟨0, by simpa using h.symm⟩

/-- **The official intersection graphs** of a surgery sphere and a good level, for every drawing of
the arcs in which they meet: the vertices of the first graph are the marks of the surgery sphere,
those of the second the points of the knot on the level. -/
def drawnPair : IntersectionGraphs.DrawnPair (ZMod S.marks.card) (ZMod L.points.card)
    L.points.card S.marks.card where
  first := graphEquiv _ _ D.markMap
  second := graphEquiv _ _ D.pointMap
  pairing := pairing D
  firstDrawing := (SphereGraph.exists_embeddedSphereGraph D.markDraw).choose
  secondDrawing := (SphereGraph.exists_embeddedSphereGraph D.pointDraw).choose
  isDrawing_first := by
    obtain ⟨-, hb, -, hf, hr, -⟩ :=
      (SphereGraph.exists_embeddedSphereGraph D.markDraw).choose_spec
    exact isDrawing _ (fun d => (congrFun hb d).trans (D.base_markDraw d))
      (DFunLike.congr_fun hf) fun d => (DFunLike.congr_fun hr d).trans (D.rotation_markDraw d)
  isDrawing_second := by
    obtain ⟨-, hb, -, hf, hr, -⟩ :=
      (SphereGraph.exists_embeddedSphereGraph D.pointDraw).choose_spec
    exact isDrawing _ (fun d => (congrFun hb d).trans (D.base_pointDraw d))
      (DFunLike.congr_fun hf) fun d => (DFunLike.congr_fun hr d).trans (D.rotation_pointDraw d)

/-- **The labelled graph on the surgery sphere** of the proofs is the first official one. -/
theorem first_drawnPair : (drawnPair D).first = graphEquiv _ _ D.markMap :=
  rfl

/-- **The labelled graph on the level** of the proofs is the second official one. -/
theorem second_drawnPair : (drawnPair D).second = graphEquiv _ _ D.pointMap :=
  rfl

/-- The end of an arc at a mark and a point of the knot is the same end in both official graphs. -/
theorem endpoint_drawnPair (d : ZMod S.marks.card × ZMod L.points.card) :
    (drawnPair D).pairing.endpoint d = d.swap :=
  rfl

/-- The first official graph is drawn on the surgery sphere as in the proofs: the coordinate discs
about the vertices are the same, the edges leave in the same directions, and with the closed discs
added both drawings cover the same points. -/
theorem firstDrawing_drawnPair : (drawnPair D).firstDrawing.chart = D.markDraw.chart ∧
    (∀ d, ((drawnPair D).firstDrawing.direction d : ℂ) = D.markDraw.point d) ∧
      (⋃ v, D.markDraw.chart v '' closedBall 0 1) ∪ (drawnPair D).firstDrawing.carrier =
        D.markDraw.carrier :=
  have ⟨hc, _, hd, _, _, h, _⟩ := (SphereGraph.exists_embeddedSphereGraph D.markDraw).choose_spec
  ⟨hc, hd, h⟩

/-- The second official graph is drawn on the level as in the proofs: the coordinate discs about the
vertices are the same, the edges leave in the same directions, and with the closed discs added both
drawings cover the same points. -/
theorem secondDrawing_drawnPair : (drawnPair D).secondDrawing.chart = D.pointDraw.chart ∧
    (∀ d, ((drawnPair D).secondDrawing.direction d : ℂ) = D.pointDraw.point d) ∧
      (⋃ v, D.pointDraw.chart v '' closedBall 0 1) ∪ (drawnPair D).secondDrawing.carrier =
        D.pointDraw.carrier :=
  have ⟨hc, _, hd, _, _, h, _⟩ := (SphereGraph.exists_embeddedSphereGraph D.pointDraw).choose_spec
  ⟨hc, hd, h⟩

end Published2.Links.PropertyR
