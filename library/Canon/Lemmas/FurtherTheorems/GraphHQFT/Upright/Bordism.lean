/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# Coloured upright graphs between coloured surfaces

The boundary of the manifold of an upright graph is identified with two coloured surfaces, and the
free ends of its arcs with the marked points.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightCobordism`: upright graphs between marked surfaces.
* `FurtherTheorems.GraphHQFT.UprightBordism`: coloured upright graphs between coloured surfaces.
* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement`: refinements that keep the surfaces.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} (M N : LabelledSurface S φ)

/-- **An upright graph between marked surfaces**, with a map to `X` off the graph that extends those
of the surfaces. -/
structure UprightCobordism where
  /-- The manifold. -/
  space : HQFT.Cobordism.{0} 2
  /-- The graph. -/
  graph : UprightGraph space
  /-- The map off the graph. -/
  map : C(↥graph.supportᶜ, X)
  /-- The surfaces in the manifold. -/
  place : C(M.M ⊕ N.M, space.W)
  injective_place : Injective place
  range_place : range place = (𝓡∂ (2 + 1)).boundary space.W
  /-- The arc at a marked point. -/
  arcAt : Marks M N → graph.Arc
  tile_eq : ∀ i, ∀ q ∈ unitTile,
    place (markTile i q) = graph.arc (arcAt i) (q.1, level (markEnd i), q.2)
  /-- All free ends of arcs are at marked points. -/
  exists_arcAt : ∀ r e, r ∉ range (graph.leg !e) → ∃ i, arcAt i = r ∧ markEnd i = e
  map_inl : ∀ (m : M.Off) h, map ⟨place (.inl m.1), h⟩ = M.charMap.1 m
  map_inr : ∀ (m : N.Off) h, map ⟨place (.inr m.1), h⟩ = N.charMap.1 m

namespace UprightCobordism

variable {M N} (P : UprightCobordism M N)

/-- The pushed marked points have the images of the points of the parallel copies. -/
theorem map_front (i : Marks M N) :
    P.map (P.graph.front (P.arcAt i) (unitLevel (markEnd i))) = markPoint i := by
  have h := P.tile_eq i (1 / 2, 1) ⟨by norm_num, by norm_num⟩
  have hm : P.place (markTile i (1 / 2, 1)) ∈ P.graph.supportᶜ :=
    h ▸ (P.graph.front (P.arcAt i) (unitLevel (markEnd i))).2
  refine (congrArg P.map (Subtype.ext h.symm : _ = ⟨_, hm⟩)).trans ?_
  rcases i with a | a
  exacts [P.map_inl (M.pushed a) hm, P.map_inr (N.pushed a) hm]

/-- The class of paths, along the parallel copy of the arc at a marked point, to its start. -/
def tileClass (i : Marks M N) :
    Path.Homotopic.Quotient (markPoint i) (P.map (P.graph.front (P.arcAt i) 1)) :=
  along (P.map.comp (P.graph.front (P.arcAt i))) (s := unitLevel (markEnd i)) (t := 1)
    (P.map_front i) rfl

section Refinement

variable {P} {P' : UprightCobordism M N} {j : P.space.W → P'.space.W}
  (F : P'.graph.Refinement P.graph j) (hj : ∀ m, j (P.place m) = P'.place m)

include hj

theorem exists_arc_eq (i : Marks M N) {q : ℝ × ℝ} (hq : q ∈ unitTile) :
    F.arc (P'.arcAt i) = P.arcAt i ∧ ∀ t ∈ Icc (0 : ℝ) 1, P'.graph.arc (P'.arcAt i)
      (q.1, level (markEnd i), q.2) = j (P.graph.arc (F.arc (P'.arcAt i)) (q.1, t, q.2)) →
        t = level (markEnd i) := by
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, (q.1, t, q.2) ∈ FieldTheoryResults.SurgeryHQFT.box :=
    fun t ht => ⟨hq.1, ht, hq.2⟩
  have hl := FurtherTheory.GraphHQFT.RibbonGraph.level_mem (markEnd i)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, P'.graph.arc (P'.arcAt i) (q.1, level (markEnd i), q.2) =
      j (P.graph.arc (F.arc (P'.arcAt i)) (q.1, t, q.2)) →
        P.graph.arc (F.arc (P'.arcAt i)) (q.1, t, q.2) =
          P.graph.arc (P.arcAt i) (q.1, level (markEnd i), q.2) := fun t _ h =>
    F.injective (h.symm.trans ((P'.tile_eq i q hq).symm.trans ((hj _).symm.trans
      (congrArg j (P.tile_eq i q hq)))))
  have hi : F.arc (P'.arcAt i) = P.arcAt i := by
    obtain ⟨t, ht, h⟩ := F.arc_eq (P'.arcAt i) _ (hb _ hl)
    by_contra hr
    exact (P.graph.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hb t ht))
      (mem_image_of_mem _ (hb _ hl)) (key t ht h)
  refine ⟨hi, fun t ht h => ?_⟩
  have h' := key t ht h
  rw [hi] at h'
  exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    ((P.graph.isThick_arc _).injOn_box (hb t ht) (hb _ hl) h')

/-- The arc at a marked point runs on the arc there. -/
theorem arc_arcAt (i : Marks M N) : F.arc (P'.arcAt i) = P.arcAt i :=
  (exists_arc_eq F hj i (q := (1 / 2, 1)) ⟨by norm_num, by norm_num⟩).1

theorem height_arcAt (i : Marks M N) :
    F.height (P'.arcAt i) (unitLevel (markEnd i)) = unitLevel (markEnd i) :=
  Subtype.ext ((exists_arc_eq F hj i (q := (1 / 2, 1)) ⟨by norm_num, by norm_num⟩).2 _
    (F.height _ _).2 (F.front_eq (P'.arcAt i) (unitLevel (markEnd i))))

variable (hg : UprightGraph.Refinement.Agree j P'.map P.map)

theorem tileClass_trans (i : Marks M N) :
    (P'.tileClass i).trans (F.arcClass hg (arc_arcAt F hj i)) = P.tileClass i := by
  have h := along_comp (κ := P.map.comp (P.graph.front (P.arcAt i)))
    (κ' := P'.map.comp (P'.graph.front (P'.arcAt i))) (F.height _)
    (fun t => (F.map_front_eq hg (arc_arcAt F hj i) t).symm) (s := unitLevel (markEnd i)) (t := 1)
    (P'.map_front i) rfl
  rw [tileClass, h, UprightGraph.Refinement.arcClass, along_trans,
    along_congr (height_arcAt F hj i) rfl]
  rfl

/-- The elements at a marked point. -/
theorem between_mul_arcElem (i : Marks M N)
    (ρ' : Path.Homotopic.Quotient x (P'.map (P'.graph.front (P'.arcAt i) 1)))
    (ρ : Path.Homotopic.Quotient x (P.map (P.graph.front (P.arcAt i) 1))) :
    between φ (markTrack i) (P'.tileClass i) ρ' * F.arcElem hg φ (arc_arcAt F hj i) ρ' ρ =
      between φ (markTrack i) (P.tileClass i) ρ := by
  rw [UprightGraph.Refinement.arcElem, between_mul, tileClass_trans F hj]

end Refinement

end UprightCobordism

/-- **A coloured upright graph between coloured surfaces.**  The chosen track of a marked point, led
to the start of the arc there, differs by an element of `G` from the track of the arc, and the
colour of the marked point is isomorphic to that of the arc, moved by this element. -/
structure UprightBordism extends UprightCobordism M N where
  /-- The colouring. -/
  colouring : graph.Colouring φ map S
  /-- The colour of a marked point. -/
  colourIso (i) : markColour i ≅ (S.action.F (between φ (markTrack i)
    (toUprightCobordism.tileClass i) (colouring.track (arcAt i)))).obj (colouring.colour (arcAt i))

namespace UprightBordism

variable {M N}

/-- The coloured upright graph `P'` between coloured surfaces **refines** `P`: up to an orientation
preserving diffeomorphism that keeps the surfaces, it is a refinement of `P` with the colouring of
`P`. -/
structure Refinement (P' P : UprightBordism M N) where
  /-- The diffeomorphism of the manifolds. -/
  toDiffeomorph : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P'.space.W
  isPreserving : P.space.orientation.IsPreserving P'.space.orientation toDiffeomorph
  place_eq : ∀ m, toDiffeomorph (P.place m) = P'.place m
  /-- The arcs and coupons. -/
  refines : P'.graph.Refinement P.graph toDiffeomorph
  agree : UprightGraph.Refinement.Agree toDiffeomorph P'.map P.map
  /-- The isomorphisms of the colours. -/
  colouringIso : refines.ColouringIso agree P'.colouring P.colouring
  compIso_colourIso : ∀ i, S.action.compIso
    (UprightCobordism.between_mul_arcElem refines place_eq agree i _ _) (P'.colourIso i)
      (refines.arcIso agree colouringIso.iso (UprightCobordism.arc_arcAt refines place_eq i)) =
        P.colourIso i

end UprightBordism

end FurtherTheorems.GraphHQFT

end
