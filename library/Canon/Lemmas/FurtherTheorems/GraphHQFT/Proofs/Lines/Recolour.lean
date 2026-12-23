/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.IsoId
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refl

/-!
# Graphs with isomorphic colourings

A graph between coloured surfaces may be given other tracks and colours, up to isomorphisms, if the
cut strands keep their tracks.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.recolour`: the graph with an isomorphic colouring.
* `FurtherTheorems.GraphHQFT.CutBordism.recolourRefinement`: it refines the graph.
-/

open Set Function CategoryTheory TensorCat FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutBordism

open UprightGraph.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  (B : CutBordism M N) (u : B.graph.Colouring S φ B.map)
  (E : (UprightGraph.Refinement.refl B.graph.toUpright).ColouringIso agree_refl u.toUpright
    B.colouring.toUpright)
  (h : ∀ r, r.1.1 ∈ B.graph.cut → (u.strandTrack r).Homotopic (B.colouring.strandTrack r))

include h in
variable {B u} in
theorem arcElem_refl_eq_one (r : B.graph.Strand) (hr : r.1.1 ∈ B.graph.cut) :
    (UprightGraph.Refinement.refl B.graph.toUpright).arcElem agree_refl φ (r' := r) rfl
      (u.toUpright.track r) (B.colouring.toUpright.track r) = 1 := by
  have h₁ := (congrArg (Path.Homotopic.Quotient.trans (.mk (u.strandTrack r)))
    (arcClass_refl (g := B.graph.uprightMap B.map) r)).trans
      ((Path.Homotopic.Quotient.trans_refl _).trans (Path.Homotopic.Quotient.eq.2 (h r hr)))
  exact (congrArg (fun p => quot φ p (.mk (B.colouring.strandTrack r))) h₁).trans (quot_self φ _)

/-- **The graph with an isomorphic colouring** with the same tracks of the cut strands. -/
def recolour : CutBordism M N :=
  { B with
    colouring := u
    colourIso := fun r hr =>
      (E.iso r ≪≫ (S.action.isoId (arcElem_refl_eq_one h r hr)).app _) ≪≫ B.colourIso r hr
    track_eq := fun r hr => by
      obtain ⟨p, hp, hp'⟩ := B.track_eq r hr
      exact ⟨p, hp, hp'.trans (Path.Homotopic.Quotient.eq.2 (h r hr)).symm⟩ }

/-- **It refines the graph.** -/
def recolourRefinement : (B.recolour u E h).upright.Refinement B.upright where
  toDiffeomorph := .refl _ _ _
  isPreserving := HQFT.ManifoldOrientation.isPreserving_id _
  place_eq _ := rfl
  refines := UprightGraph.Refinement.refl B.graph.toUpright
  agree := agree_refl (g := B.graph.uprightMap B.map)
  colouringIso := E
  compIso_colourIso i := S.action.compIso_symm_isoId ((B.recolour u E h).between_tileClass i)
    (arcElem_refl_eq_one h (B.strandAt i) (B.strandAt_mem i)) (B.between_tileClass i) _ _ _ _

end FurtherTheorems.GraphHQFT.CutBordism

end
