/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Exterior
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Sheets

/-!
# The exterior of a glued coloured graph as a region

A coloured graph with cut arcs is glued from two along parts of the boundary.  With triangles on the
sheets over the halves of the arcs of both, its exterior is the region glued from the two exteriors.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Gluing`: a coloured cut graph is glued from two.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Gluing.region`: its exterior with the triangles of both.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Gluing.regionGluing`: this region is glued from two.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT AlgebraicTopology
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A constant path before another one. -/
theorem homotopic_trans_of_const {X : Type*} [TopologicalSpace X] {a b x : X} (c : Path a b)
    (hc : ∀ s, c s = a) (p : Path a x) (p' : Path b x) (hp : ∀ s, p' s = p s) :
    p.Homotopic (c.trans p') := by
  obtain rfl : a = b := by simpa using (hc 1).symm
  obtain rfl : c = Path.refl a := Path.ext (funext hc)
  obtain rfl : p' = p := Path.ext (funext hp)
  exact (Path.Homotopic.refl_trans p').symm

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The exterior of an embedded graph as a part of that of the larger graph, for paths to the base
point that agree. -/
def _root_.FurtherTheorems.GraphHQFT.CutGraph.Embedding.regionPart {Q P : ColouredCutGraph S φ}
    (F : Q.graph.Embedding P.graph) {T T' : Type} {f : T → C(stdSimplex ℝ (Fin 3), Q.space.W)}
    {η : ∀ q, Path (Q.map q) x} {f' : T' → C(stdSimplex ℝ (Fin 3), P.space.W)}
    {face : P.graph.Cell ⊕ T' → C(stdSimplex ℝ (Fin 3), P.space.W)}
    {η' η'' : ∀ q, Path (P.map q) x} (hm : MapsTo F.map Q.graph.exterior P.graph.exterior)
    (hs : ∀ v ∉ Q.graph.support, F.map v ∉ P.graph.support)
    (hF : ∀ (v : ↥Q.graph.supportᶜ) (w : ↥P.graph.supportᶜ), (w : P.space.W) = F.map v →
      P.map w = Q.map v)
    (hi : Q.graph.exterior \ (Q.region f η).rim ⊆ (𝓡∂ (2 + 1)).interior Q.space.W)
    (hη : ∀ (v : ↥Q.graph.supportᶜ) (w : ↥P.graph.supportᶜ) (e : (w : P.space.W) = F.map v),
      (η v).Homotopic ((η'' w).cast (hF v w e).symm rfl)) :
    (Q.region f η).Part ((P.region f' η').withFaces face η'') φ :=
  .ofHomotopy F.map F.map.continuous.continuousOn F.injective_map.injOn hm
    (fun q hq c hc => (congrArg (Manifold.IsLocalCycleAt P.space.orientation.toOrientation · _)
      (singularChainPush_comp 3 F.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Q.graph.exterior, Q.space.W)) c)).mpr (F.isLocalCycleAt q.1 (hi ⟨q.2, hq⟩) _ hc))
    (fun v _ hv => hs v hv)
    ((ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext fun _ => (hF _ _ rfl).symm))
    fun _ _ _ _ => (hη _ _ rfl).trans (homotopic_trans_of_const _ (fun _ => rfl) _ _ fun _ => rfl)

/-- **A coloured graph with cut arcs glued from two** along parts of the boundary, with the maps off
the graphs and the colourings of both. -/
structure Gluing (P₀ P₁ P : ColouredCutGraph S φ) where
  /-- The first graph in the glued one. -/
  left : P₀.graph.Embedding P.graph
  /-- The second graph in the glued one. -/
  right : P₁.graph.Embedding P.graph
  isGlued : left.IsGlued right
  map_left : ∀ (v : ↥P₀.graph.supportᶜ) (w : ↥P.graph.supportᶜ), (w : P.space.W) = left.map v →
    P.map w = P₀.map v
  map_right : ∀ (v : ↥P₁.graph.supportᶜ) (w : ↥P.graph.supportᶜ), (w : P.space.W) = right.map v →
    P.map w = P₁.map v
  /-- The colouring of the first graph. -/
  isoLeft : left.toPart.ColouringIso P₀.colouring P.colouring
  /-- The colouring of the second graph. -/
  isoRight : right.toPart.ColouringIso P₁.colouring P.colouring

namespace Gluing

variable {P₀ P₁ P : ColouredCutGraph S φ} (g : Gluing P₀ P₁ P)

theorem left_notMem {v : P₀.space.W} (hv : v ∉ P₀.graph.support) :
    g.left.map v ∉ P.graph.support :=
  mt g.isGlued.map_mem_support_iff.1 hv

theorem right_notMem {v : P₁.space.W} (hv : v ∉ P₁.graph.support) :
    g.right.map v ∉ P.graph.support :=
  mt g.isGlued.symm.map_mem_support_iff.1 hv

/-- A point off the glued graph is one off the parts. -/
theorem exists_eq (w : ↥P.graph.supportᶜ) :
    (∃ v : ↥P₀.graph.supportᶜ, (w : P.space.W) = g.left.map v) ∨
      ∃ v : ↥P₁.graph.supportᶜ, (w : P.space.W) = g.right.map v := by
  obtain ⟨w, hw⟩ := w
  rcases g.isGlued.range_union.ge (mem_univ w) with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact .inl ⟨⟨v, mt g.isGlued.map_mem_support_iff.2 hw⟩, rfl⟩
  · exact .inr ⟨⟨v, mt g.isGlued.symm.map_mem_support_iff.2 hw⟩, rfl⟩

variable (η₀ : ∀ q, Path (P₀.map q) x) (η₁ : ∀ q, Path (P₁.map q) x)

open scoped Classical in
/-- The paths to the base point of both parts. -/
def path (w : ↥P.graph.supportᶜ) : Path (P.map w) x :=
  if h : ∃ v : ↥P₀.graph.supportᶜ, (w : P.space.W) = g.left.map v then
    (η₀ h.choose).cast (g.map_left _ w h.choose_spec) rfl
  else (η₁ ((g.exists_eq w).resolve_left h).choose).cast
    (g.map_right _ w ((g.exists_eq w).resolve_left h).choose_spec) rfl

variable {η₀ η₁}

theorem path_left {v : ↥P₀.graph.supportᶜ} {w : ↥P.graph.supportᶜ}
    (e : (w : P.space.W) = g.left.map v) (s : I) : g.path η₀ η₁ w s = η₀ v s := by
  have h : ∃ v : ↥P₀.graph.supportᶜ, (w : P.space.W) = g.left.map v := ⟨v, e⟩
  rw [path, dif_pos h]
  exact congrArg (fun v => η₀ v s)
    (Subtype.ext (g.left.injective_map (h.choose_spec.symm.trans e)))

include g in
theorem map_eq {v : ↥P₀.graph.supportᶜ} {v' : ↥P₁.graph.supportᶜ}
    (e : g.left.map v = g.right.map v') : P₁.map v' = P₀.map v :=
  (g.map_right v' ⟨_, g.left_notMem v.2⟩ e).symm.trans (g.map_left v _ rfl)

variable (η₀ η₁) in
/-- The paths to the base point of both parts agree where they meet. -/
def PathsAgree : Prop :=
  ∀ (v : ↥P₀.graph.supportᶜ) (v' : ↥P₁.graph.supportᶜ) (e : g.left.map v = g.right.map v'),
    (η₁ v').Homotopic ((η₀ v).cast (g.map_eq e) rfl)

theorem path_right (hη : g.PathsAgree η₀ η₁) {v : ↥P₁.graph.supportᶜ} {w : ↥P.graph.supportᶜ}
    (e : (w : P.space.W) = g.right.map v) :
    (η₁ v).Homotopic ((g.path η₀ η₁ w).cast (g.map_right v w e).symm rfl) := by
  by_cases h : ∃ v : ↥P₀.graph.supportᶜ, (w : P.space.W) = g.left.map v
  · obtain ⟨v₀, e₀⟩ := h
    refine (hη v₀ v (e₀.symm.trans e)).trans ?_
    rw [show (η₀ v₀).cast (g.map_eq (e₀.symm.trans e)) rfl =
      (g.path η₀ η₁ w).cast (g.map_right v w e).symm rfl from
        Path.ext (funext fun s => (g.path_left e₀ s).symm)]
  · rw [path, dif_neg h]
    have hv : ((g.exists_eq w).resolve_left h).choose = v := Subtype.ext
      (g.right.injective_map (((g.exists_eq w).resolve_left h).choose_spec.symm.trans e))
    rw [show ((η₁ ((g.exists_eq w).resolve_left h).choose).cast
      (g.map_right _ w ((g.exists_eq w).resolve_left h).choose_spec) rfl).cast
        (g.map_right v w e).symm rfl = η₁ v from
          Path.ext (funext fun s => congrArg (fun v => η₁ v s) hv)]

section Region

variable {T₀ T₁ N : Type} (f₀ : T₀ → C(stdSimplex ℝ (Fin 3), P₀.space.W))
  (f₁ : T₁ → C(stdSimplex ℝ (Fin 3), P₁.space.W)) {n₀ : N → C(stdSimplex ℝ (Fin 3), P₀.space.W)}
  {n₁ : N → C(stdSimplex ℝ (Fin 3), P₁.space.W)}

/-- The triangles of both parts on the boundary of the manifold. -/
def outer : T₀ ⊕ T₁ → C(stdSimplex ℝ (Fin 3), P.space.W) :=
  Sum.elim (fun t => g.left.map.comp (f₀ t)) fun t => g.right.map.comp (f₁ t)

variable (η₀ η₁) in
/-- **The exterior of the glued graph** with the triangles of both parts. -/
def region : Region X x :=
  (P.region (g.outer f₀ f₁) (g.path η₀ η₁)).withFaces
    (Sum.elim g.isGlued.halves.cellFace (g.outer f₀ f₁)) (g.path η₀ η₁)

variable {f₀ f₁}

/-- **It is the region glued from the exteriors of both parts.** -/
def regionGluing (h₀ : (P₀.region (Sum.elim f₀ n₀) η₀).IsRegular)
    (h₁ : (P₁.region (Sum.elim n₁ f₁) η₁).IsRegular) (hη : g.PathsAgree η₀ η₁)
    (hn : ∀ i q, g.left.map (n₀ i q) = g.right.map (n₁ i q))
    (hcov : ∀ v ∈ P₀.graph.exterior, ∀ v' ∈ P₁.graph.exterior, g.left.map v = g.right.map v' →
      ∃ i q, n₀ i q = v) : (P₀.region (Sum.elim f₀ n₀) η₀).Gluing
        (P₁.region (Sum.elim n₁ f₁) η₁) (g.region η₀ η₁ f₀ f₁) φ where
  left := g.left.regionPart (image_subset_iff.1 g.isGlued.image_exterior_subset)
    (fun _ => g.left_notMem) g.map_left h₀.inner_subset fun v w e => by
      rw [show (g.path η₀ η₁ w).cast (g.map_left v w e).symm rfl = η₀ v from
        Path.ext (funext fun s => g.path_left e s)]
  right := g.right.regionPart (image_subset_iff.1 g.isGlued.symm.image_exterior_subset)
    (fun _ => g.right_notMem) g.map_right h₁.inner_subset fun _ _ => g.path_right hη
  carrier_subset := g.isGlued.exterior_eq.subset
  Common := N
  first i := .inr (.inr i)
  second i := .inr (.inl i)
  injective_first := Sum.inr_injective.comp Sum.inr_injective
  injective_second := Sum.inr_injective.comp Sum.inl_injective
  face_eq := hn
  exists_of_eq := hcov
  exists_left
    | .inl y, _ => ⟨.inl (g.left.cell y), g.isGlued.isOver.cellFace_cell y⟩
    | .inr (.inl t), _ => ⟨.inr (.inl t), fun _ => rfl⟩
    | .inr (.inr i), h => (h (mem_range_self i)).elim
  exists_right := by
    rintro (y | i | t) h
    · exact ⟨.inl (g.right.cell y), g.isGlued.isOver'.cellFace_cell y⟩
    · exact (h (mem_range_self i)).elim
    · exact ⟨.inr (.inr t), fun _ => rfl⟩
  face_cases := by
    rintro (y | t | t)
    · obtain ⟨y | y, rfl⟩ := (g.left.bijective_cell g.isGlued.bijective_coupon).2 y
      · exact .inl ⟨.inl y, fun ⟨_, h⟩ => Sum.inr_ne_inl h, g.isGlued.isOver.cellFace_cell y⟩
      · exact .inr ⟨.inl y, fun ⟨_, h⟩ => Sum.inr_ne_inl h, g.isGlued.isOver'.cellFace_cell y⟩
    · exact .inl ⟨.inr (.inl t), fun ⟨_, h⟩ => Sum.inr_ne_inl (Sum.inr_injective h), fun _ => rfl⟩
    · exact .inr ⟨.inr (.inr t), fun ⟨_, h⟩ => Sum.inl_ne_inr (Sum.inr_injective h), fun _ => rfl⟩

end Region

end Gluing

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
