/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Collapse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Stretch
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Beaded
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.CutColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.EmbeddingIso

/-!
# The cylinder near a surface and the map after the collapse

After the collapse of a collar, the map off a graph is constant along the lines of the cylinder in
the collar, and it does not see the push.  So the tracks of the arcs in the cylinder, in the pushed
graph and in the whole differ by what the chosen tracks of the marked points give.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.agree_cylinder`,
  `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.agree_push`: the maps of both parts.
* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.arcElem_mul`,
  `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.arcClass_push`: the tracks in both parts.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB Manifold
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}

namespace MarkedEnd

section Boundary

variable {L : TiledSurface X x} {o : Bool} (E : Γ.MarkedEnd L o) (c : Γ.Collar E.incl)

theorem map_eq_incl {t : EuclideanHalfSpace 1} {m : L.M}
    (h : c.map (t, m) ∈ (𝓡∂ (2 + 1)).boundary W.W) : c.map (t, m) = E.incl m := by
  obtain rfl : t = halfLineMk 0 := by rw [← (E.map_mem_boundary_iff c).1 h, halfLineMk_coord]
  exact c.map_zero m

/-- The collapse fixes the boundary. -/
theorem collapse_of_mem_boundary (τ : I) {w : W.W} (hw : w ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    E.collapse c (τ, w) = w := by
  by_cases h : w ∈ range c.map
  · obtain ⟨⟨t, m⟩, rfl⟩ := h
    rw [E.map_eq_incl c hw, E.collapse_incl]
  · exact E.collapse_of_notMem c τ h

/-- The push fixes the rest of the boundary. -/
theorem push_of_mem_boundary {w : W.W} (hw : w ∈ (𝓡∂ (2 + 1)).boundary W.W)
    (hw' : w ∉ range E.incl) : E.push c w = w :=
  collarTwist_of_notMem_range (fun ⟨⟨_, m⟩, h⟩ =>
    hw' ⟨m, (E.map_eq_incl c (h ▸ hw)).symm.trans h⟩) _

theorem cylinderMap_level (m : L.M) :
    E.cylinderMap c (L.bare.slice (unitLevel o) m) = E.incl m := by
  rw [cylinderMap_slice, ← c.map_zero]
  refine congrArg (fun t => c.map (halfLineMk t, m)) ((inward_level o o).trans ?_)
  rw [Bool.xor_self]
  rfl

theorem cylinderMap_level_not (m : L.M) :
    E.cylinderMap c (L.bare.slice (unitLevel !o) m) = E.push c (E.incl m) :=
  (E.cylinderMap_eq_push_iff c).2 ⟨m, rfl, rfl⟩

end Boundary

variable {k : Type w} [Field k] {G : Type w'} [Group G] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {S : BraidedGCrossed k G B}
  {φ : FundamentalGroup.Concat X x ≃* G} {L : LabelledSurface S φ} {o : Bool}
  (E : Γ.MarkedEnd L.toTiledSurface o) (c : Γ.Collar E.incl) (g : C(↥Γ.supportᶜ, X))

theorem agree_push : UprightGraph.Refinement.Agree (E.pushEmbedding c).map
    ((E.beads c).map (Γ.uprightMap (E.collapsedMap c g))) (Γ.uprightMap (E.collapsedMap c g)) := by
  rintro ⟨w', h'⟩ ⟨w, h⟩ (rfl : w' = E.push c w)
  exact congrArg g (Subtype.ext (E.collapse_push c w))

variable {E c g} in
theorem arcClass_push (r : Γ.Strand) :
    (E.pushEmbedding c).arcClass (E.agree_push c g) (r := r) rfl =
      (E.beads c).refinement.arcClass ((E.beads c).agree_map _) rfl := by
  obtain ⟨top, a, rfl⟩ := Γ.isTied_toUpright r
  exact UprightGraph.Embedding.arcClass_eq (E.agree_push c g) (fun _ => rfl)
    ((E.pushEmbedding c).height_height_leg (E.beads c).refinement rfl top a)

/-- The heights in the strand at a marked point of the points of the segment over it. -/
def stubLevel (a : Fin L.marks) : C(I, I) where
  toFun t := ⟨E.stubHeight c a t, (E.stubs c).height_mem_Icc a t.2⟩
  continuous_toFun := (((E.stubs c).contDiff_height a).continuous.comp
    continuous_subtype_val).subtype_mk _

theorem stubLevel_tip (a : Fin L.marks) :
    E.stubLevel c a (unitLevel (L.sign a == o)) = unitLevel (L.sign a == o) :=
  Subtype.ext ((E.stubs c).height_tip a)

theorem cylinderMap_front (a : Fin L.marks) (t : I) : E.cylinderMap c (L.uprightPosts.front a t) =
    Γ.toUpright.front (E.strand a) (E.stubLevel c a t) :=
  E.cylinderMap_posts c a ⟨by norm_num, t.2, by norm_num⟩

variable (hg : ∀ (m : L.Off) h, g ⟨E.incl m, h⟩ = L.charMap.1 m)

include hg

theorem map_cylinderMap (v : ↥L.uprightPosts.supportᶜ)
    (h : E.cylinderMap c v ∈ Γ.toUpright.supportᶜ) :
    Γ.uprightMap (E.collapsedMap c g) ⟨E.cylinderMap c v, h⟩ = L.cylinderGraph.map v := by
  obtain ⟨v, h'⟩ := v
  obtain ⟨⟨t, m⟩, rfl⟩ : ∃ q : Icc (0 : ℝ) 1 × L.M, L.bare.slice q.1 q.2 = v :=
      ⟨FurtherTheory.GraphHQFT.pair (M := L.bare) v, rfl⟩
  have h₁ := E.collapse_cylinderMap c t m
  have hm : E.incl m ∈ Γ.supportᶜ := h₁ ▸ E.collapse_notMem c 1 fun h₂ =>
    h (Γ.support_toUpright.superset h₂)
  exact (congrArg g (Subtype.ext h₁ : _ = ⟨_, hm⟩)).trans
    (hg (L.postProj ⟨L.bare.slice t m, h'⟩) hm)

theorem agree_cylinder : UprightGraph.Refinement.Agree (E.cylinderEmbedding c).map
    ((E.beads c).map (Γ.uprightMap (E.collapsedMap c g)))
      ((L.postBeads o).map L.cylinderGraph.map) := by
  rintro ⟨w', h'⟩ ⟨v, h⟩ (rfl : w' = E.cylinderMap c v)
  exact E.map_cylinderMap c g hg ⟨v, fun h₂ => h ((L.postBeads o).support_subset h₂)⟩ _

theorem map_front (a : Fin L.marks) (t : I) : L.cylinderGraph.map (L.uprightPosts.front a t) =
    Γ.uprightMap (E.collapsedMap c g) (Γ.toUpright.front (E.strand a) (E.stubLevel c a t)) := by
  have h := E.cylinderMap_front c a t
  exact (E.map_cylinderMap c g hg _ (h ▸ (Γ.toUpright.front _ _).2)).symm.trans
    (congrArg (Γ.uprightMap _) (Subtype.ext h))

/-- The lines in the cylinder have constant images. -/
theorem along_stub (a : Fin L.marks) (h) :
    along ((Γ.uprightMap (E.collapsedMap c g)).comp (Γ.toUpright.front (E.strand a)))
        (s := E.stubLevel c a 1) (t := 1) (E.map_front c g hg a 1).symm rfl =
      along ((Γ.uprightMap (E.collapsedMap c g)).comp (Γ.toUpright.front (E.strand a)))
        (s := unitLevel (L.sign a == o)) (t := 1) (y := L.charMap.1 (L.pushed a)) h rfl := by
  set κ := (Γ.uprightMap (E.collapsedMap c g)).comp (Γ.toUpright.front (E.strand a))
  have h₁ := (along_comp (κ := κ) (κ' := L.cylinderGraph.map.comp (L.uprightPosts.front a))
    (E.stubLevel c a) (E.map_front c g hg a) (s := 1) (t := unitLevel (L.sign a == o)) rfl
      rfl).symm.trans (L.along_front a _ _)
  have h₂ := along_trans (κ := κ) (E.map_front c g hg a 1).symm
    (E.map_front c g hg a (unitLevel (L.sign a == o))).symm (r := 1) rfl
  refine h₂.symm.trans ((congrArg (fun q => Path.Homotopic.Quotient.trans q _) h₁).trans
    ((Path.Homotopic.Quotient.refl_trans _).trans ?_))
  exact along_congr (E.stubLevel_tip c a) rfl _ _

/-- The elements by which the tracks of an arc in the cylinder, of that in the whole and of the
strand at the marked point differ. -/
theorem arcElem_mul {δ : ∀ a, Path.Homotopic.Quotient (L.charMap.1 (L.pushed a))
      (Γ.uprightMap (E.collapsedMap c g) (Γ.toUpright.front (E.strand a) 1))}
    (hδ : ∀ a, ∃ h, δ a = along ((Γ.uprightMap (E.collapsedMap c g)).comp
      (Γ.toUpright.front (E.strand a))) (s := unitLevel (L.sign a == o)) (t := 1) h rfl)
    (v : Γ.toUpright.Colouring φ (Γ.uprightMap (E.collapsedMap c g)) S)
    (v' : (E.beads c).graph.Colouring φ ((E.beads c).map (Γ.uprightMap (E.collapsedMap c g))) S)
    (u' : (L.postBeads o).graph.Colouring φ ((L.postBeads o).map L.cylinderGraph.map) S)
    (r : (L.postBeads o).Piece) :
    (E.cylinderEmbedding c).arcElem (E.agree_cylinder c g hg) φ rfl (v'.track _) (u'.track r) *
        ((L.postBeads o).refinement.arcElem ((L.postBeads o).agree_map _) φ rfl (u'.track r)
            (L.uprightCylinder.colouring.track _) *
          between φ (TiledSurface.image (L.track ((L.postBeads o).refinement.arc r)).2)
            (δ ((L.postBeads o).refinement.arc r)) (v.track (E.strand _))) =
      (E.beads c).refinement.arcElem ((E.beads c).agree_map _) φ ((E.stubs c).base_piece _ r)
        (v'.track _) (v.track _) := by
  obtain ⟨h₀, h⟩ := hδ ((L.postBeads o).refinement.arc r)
  have h₁ := UprightGraph.Embedding.arcClass_trans_trans (i := id) (j := id)
    (g := L.cylinderGraph.map) (h := Γ.uprightMap (E.collapsedMap c g))
    (Q := (L.postBeads o).refinement) (R := (E.beads c).refinement) (F := E.cylinderEmbedding c)
    (hg := (L.postBeads o).agree_map _) (hh := (E.beads c).agree_map _) (E.agree_cylinder c g hg)
    (β := E.strand) (fun r => (E.stubs c).base_piece _ r) (θ := E.stubLevel c)
    (E.cylinderMap_front c) (E.map_front c g hg) r
  refine (congrArg (_ * ·) (between_mul φ _ _ _ _ _)).trans ((between_mul φ _ _ _ _ _).trans ?_)
  refine congrArg (between φ _ · _) (Eq.trans ?_ h₁)
  exact congrArg (fun q => Path.Homotopic.Quotient.trans _ (Path.Homotopic.Quotient.trans _ q))
    (h.trans (E.along_stub c g hg _ h₀).symm)

end MarkedEnd

end FurtherTheorems.GraphHQFT.CutGraph

end
