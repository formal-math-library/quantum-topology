/-
Fundamental shadow links are the links that surgery drawings present.
-/
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Drawing
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Exists
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace
import Canon.Topology.Knot.FundamentalShadowLink.Basic.Witnesses.SurgeryDrawing

/-!
# Fundamental shadow links by surgery

Costantino gives a fundamental shadow link by a surgery drawing: a connected 4-valent graph in the
3-sphere with six strands at each vertex, a 3-braid along each edge, and a circle with the framing
`0` around each braid off a maximal subtree.  The library glues the same link from blocks.

* `FurtherNotions.SurgeryDrawing.exists_presents`: every link glued from blocks has such a drawing.
* `FurtherNotions.SurgeryDrawing.presents_exists`: every such drawing presents a link glued from blocks.
-/

noncomputable section

namespace FurtherNotions.SurgeryDrawing

variable {g : ℕ}

/-- The surgery drawing presents the link `D`: surgery on its circles gives the space of `D`, with
the same link in it. -/
def Presents (P : SurgeryDrawing g) (D : FundamentalShadowLink g) : Prop :=
  ∃ F : P.Surgery ≃ₜ D.Space, F '' P.surgeryLink = D.link

/-- A drawing with the graph and the permutations of `D` presents `D`. -/
theorem Draws.presents {P : SurgeryDrawing g} {D : FundamentalShadowLink g} (h : P.Draws D) :
    P.Presents D := by
  have : T2Space D.Space := by
    obtain ⟨a, hirr, -, ⟨B⟩⟩ := D.exists_irrational_blockModel one_pos
    have hc : (Hyperbolic.deformedLinkVolume.cusps D.link a)ᶜ = Set.univ :=
      Set.compl_univ_iff.2 (Set.eq_empty_of_forall_notMem fun x ⟨_, h0⟩ => (hirr _).ne_zero h0)
    exact (((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hc.symm)).trans
      B.toSpace).symm.t2Space
  obtain ⟨partner, gluing, h1, h2, h3, h4, h5, h6⟩ := D
  obtain ⟨rfl, h7⟩ := h
  exact ShadowDrawing.exists_homeomorph_surgery (D := ⟨_, gluing, h1, h2, h3, h4, h5, h6⟩)
    (tube := P.tube) (braid := P.braid) P.partner_mem P.ncard_tree P.connected P.injective_ball
    P.injective_tube P.image_tube_zero P.image_tube_one P.eq_of_tube_eq_ball P.isSubmanifold_tree
    P.injective_braid P.norm_braid_le P.tube_braid_mem h7 P.injective_circle fun e w ζ =>
      ⟨⟨_, mem_closedBall w ζ⟩, ⟨_, mem_Icc ζ⟩, rfl, rfl, rfl⟩

/-- Every fundamental shadow link has a drawing with its graph and its permutations, which presents
it. -/
theorem exists_draws_and_presents (D : FundamentalShadowLink g) :
    ∃ P : SurgeryDrawing g, P.Draws D ∧ P.Presents D := by
  obtain ⟨G, hG, hG'⟩ := ShadowDrawing.exists_graph_isSubmanifold_range D
  obtain ⟨braid, h1, h2, h3, h4⟩ := ShadowDrawing.exists_braid G
  let P : SurgeryDrawing g := {
    partner := D.partner
    partner_partner := D.partner_partner
    partner_ne := D.partner_ne
    tree := G.tree
    partner_mem := G.partner_mem
    ncard_tree := G.ncard_tree
    connected := G.connected
    ball := G.ball
    injective_ball := G.injective_ball
    tube := G.tube
    injective_tube := G.injective_tube
    image_tube_zero := ShadowDrawing.image_tube_zero G
    image_tube_one := ShadowDrawing.image_tube_one G
    eq_of_tube_eq_ball := G.eq_of_tube_eq_ball
    isSubmanifold_tree := hG
    isSubmanifold := hG'
    braid := braid
    injective_braid := h1
    norm_braid_le := h2
    tube_braid_mem := h3 }
  have h : P.Draws D := ⟨rfl, h4⟩
  exact ⟨P, h, h.presents⟩

/-- **Every fundamental shadow link is given by surgery**, on a drawing as in the source. -/
theorem exists_presents (D : FundamentalShadowLink g) : ∃ P : SurgeryDrawing g, P.Presents D :=
  (exists_draws_and_presents D).imp fun _ h => h.2

/-- **Every surgery drawing presents a fundamental shadow link.** -/
theorem presents_exists (P : SurgeryDrawing g) : ∃ D : FundamentalShadowLink g, P.Presents D :=
  P.existsUnique_draws.exists.imp fun _ h => h.presents

end FurtherNotions.SurgeryDrawing
