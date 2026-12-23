/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exteriors.Split

/-!
# Ends of coloured cobordisms with tiles

If the boxes of arcs end in tiles of a coloured surface, then a coloured graph ends in these tiles.
A composite of coloured cobordisms is split by the surface between its parts.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.isTiled`
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.isSplit`
-/

open Set Filter Topology Manifold RibbonGraphB CategoryTheory TensorCat HQFT
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- An arc meets the boundary in its free ends. -/
theorem arc_mem_boundary_iff (r : Fin Γ.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Γ.arc r p ∈ (𝓡∂ (2 + 1)).boundary W.W ↔
      ∃ e, (∀ c top, (r, e) ∉ Γ.legs c top) ∧ p.2.1 = level e := by
  obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc r
  exact (H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o)

theorem isClosedEmbedding_endIncl (W : HQFT.Cobordism.{0} 2) (o : Bool) :
    IsClosedEmbedding (endIncl W o) := by
  cases o
  exacts [W.isClosedEmbedding₀, W.isClosedEmbedding₁]

theorem injective_toFun : Function.Injective f.toFun :=
  (isClosedEmbedding_endIncl P.space o).injective.comp f.toDiffeomorph.injective

theorem range_toFun : range f.toFun = range (endIncl P.space o) :=
  f.toDiffeomorph.surjective.range_comp (endIncl P.space o)

theorem toFun_mem_boundary (m : M.M) : f.toFun m ∈ (𝓡∂ (2 + 1)).boundary P.space.W := by
  rw [← P.space.range_union]
  cases o
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

/-- A connected set in the boundary that meets an end lies in it. -/
theorem subset_range_toFun {A : Set P.space.W} (hA : IsPreconnected A)
    (hb : A ⊆ (𝓡∂ (2 + 1)).boundary P.space.W) {m : M.M} (hm : f.toFun m ∈ A) :
    A ⊆ range f.toFun := by
  have hd : Disjoint (range (endIncl P.space o)) (range (endIncl P.space !o)) := by
    cases o
    exacts [P.space.disjoint_range, P.space.disjoint_range.symm]
  have hu : (𝓡∂ (2 + 1)).boundary P.space.W = range (endIncl P.space o) ∪
      range (endIncl P.space !o) := by
    rw [← P.space.range_union]
    cases o
    exacts [rfl, union_comm _ _]
  rw [f.range_toFun]
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _
    (isClosedEmbedding_endIncl P.space o).isClosed_range
    (isClosedEmbedding_endIncl P.space !o).isClosed_range (hu ▸ hb)
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact hd.ne_of_mem (mem_range_self _) (h hm) rfl

/-- **The graph ends in the tiles**, if the boxes of arcs do so. -/
theorem isTiled {tile : M.marks → ℝ × ℝ → M.M} (h : ∀ a, ∀ q ∈ unitTile, f.toFun (tile a q) =
      P.graph.arc (f.tip a).1 (q.1, level (f.tip a).2, q.2)) :
    P.graph.IsTiled f.toFun tile f.tip := by
  have hmid : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  refine ⟨fun a c top ha => ?_, fun a b e => ?_, h, fun m hm => ?_⟩
  · have hb := f.toFun_mem_boundary (tile a (1 / 2, 0))
    rw [h a _ hmid, P.graph.arc_mem_boundary_iff _ (RibbonGraph.tip_mem_box (f.tip a) hmid)] at hb
    obtain ⟨e, he, hl⟩ := hb
    rw [← level_injective hl] at he
    exact he c top ha
  · refine Subtype.ext (f.injective_toFun ?_)
    have ha := f.apply_mark a
    rw [e] at ha
    exact ha.trans (f.apply_mark b).symm
  · have hb := f.toFun_mem_boundary m
    obtain ⟨c, p, hp, e⟩ | ⟨r, p, hp, e⟩ := P.graph.mem_body_iff.1 hm
    · obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon c
      obtain ⟨_, h, -⟩ := (H p ⟨hU hp, by simp [within]⟩).2.1.1 (e ▸ hb)
      exact h.elim
    obtain ⟨x, y, z⟩ := p
    rw [← e, P.graph.arc_mem_boundary_iff r hp] at hb
    obtain ⟨l, hl, rfl : y = level l⟩ := hb
    -- the end of the box is in the same end of the manifold
    have hA : ∀ q ∈ unitTile, ((q.1, level l, q.2) : ℝ × ℝ × ℝ) ∈ box := fun q hq =>
      RibbonGraph.tip_mem_box (r, l) hq
    obtain ⟨m₀, hm₀⟩ := f.subset_range_toFun
      (A := (fun q : ℝ × ℝ => P.graph.arc r (q.1, level l, q.2)) '' unitTile)
      (((isPreconnected_Icc.prod isPreconnected_Icc)).image _
        ((P.graph.continuousOn_thick (.inl r)).comp (by fun_prop) hA))
      (by
        rintro _ ⟨q, hq, rfl⟩
        exact (P.graph.arc_mem_boundary_iff r (hA q hq)).2 ⟨l, hl, rfl⟩)
      (m := m) ⟨(x, z), ⟨hp.1, hp.2.2⟩, e⟩ (mem_image_of_mem _ hmid)
    have hs : m₀ ∈ M.marks := (f.mem_marks m₀).1 (by
      show f.toFun m₀ ∈ _
      rw [hm₀]
      exact Or.inr (mem_iUnion.2
        ⟨r, (1 / 2, level l, 0), ⟨rfl, RibbonGraph.level_mem l, rfl⟩, rfl⟩))
    have ht : f.tip ⟨m₀, hs⟩ = (r, l) := by
      have h₁ : P.graph.arc (f.tip ⟨m₀, hs⟩).1 (1 / 2, level (f.tip ⟨m₀, hs⟩).2, 0) =
        P.graph.arc r (1 / 2, level l, 0) := (f.apply_mark ⟨m₀, hs⟩).symm.trans hm₀
      have hb' := RibbonGraph.tip_mem_box (f.tip ⟨m₀, hs⟩) hmid
      have hr : (f.tip ⟨m₀, hs⟩).1 = r := by
        by_contra hr
        exact (P.graph.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ hb')
          (mem_image_of_mem _ (hA _ hmid)) h₁
      rw [hr] at h₁
      have h₂ := P.graph.injOn_thick (.inl r) hb' (hA _ hmid) h₁
      simp only [Prod.mk.injEq] at h₂
      exact Prod.ext hr (level_injective h₂.2.1)
    have hq : (x, z) ∈ unitTile := ⟨hp.1, hp.2.2⟩
    refine ⟨⟨m₀, hs⟩, (x, z), hq, f.injective_toFun ?_⟩
    rw [h _ _ hq, ht]
    exact e

end ColouredSurface.EndIso

/-- **The surface between the parts splits a composite.** -/
theorem ColouredCobordism.Composite.isSplit {L M N : ColouredSurface S φ}
    {P : ColouredCobordism L M} {P' : ColouredCobordism M N} {Q : ColouredCobordism L N}
    (D : P.Composite P' Q) : IsSplit P.target.toFun P'.source.toFun D.j₀ D.j₁ := by
  have hglue : ∀ m, D.j₀ (P.target.toFun m) = D.j₁ (P'.source.toFun m) := fun m => by
    refine (D.glue (P.target.toDiffeomorph m)).trans (congrArg D.j₁ (congrArg P'.space.incl₀ ?_))
    exact congrArg P'.source.toDiffeomorph (P.target.toDiffeomorph.symm_apply_apply m)
  exact {
    isClosedEmbedding := D.isClosedEmbedding₀
    isClosedEmbedding' := D.isClosedEmbedding₁
    contMDiff := D.contMDiff₀
    contMDiff' := D.contMDiff₁
    injective_mfderiv := fun w =>
      (ManifoldOrientation.IsPreserving.bijective_mfderiv D.isPreserving₀ w).1
    injective_mfderiv' := fun w =>
      (ManifoldOrientation.IsPreserving.bijective_mfderiv D.isPreserving₁ w).1
    apply_eq := hglue
    exists_eq := fun w w' e => by
      obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨w, rfl⟩, w', e.symm⟩
      obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
      have hw : P.target.toFun m = w := D.isClosedEmbedding₀.injective hm
      exact ⟨m, hw, D.isClosedEmbedding₁.injective
        ((hglue m).symm.trans ((congrArg D.j₀ hw).trans e))⟩
    range_union := D.range_union }

end FurtherTheory.GraphHQFT

end
