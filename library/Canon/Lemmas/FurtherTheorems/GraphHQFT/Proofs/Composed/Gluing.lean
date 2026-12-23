/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.Cover.Gluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Composed.Embedding
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Composed.Erased
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Gluing

/-!
# Composed upright graphs between marked surfaces are glued once the joins are erased
-/

open Set Function CategoryTheory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)

/-- An embedded graph lies in the larger graph. -/
theorem UprightGraph.Embedding.mapsTo_support {V W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V}
    {Υ : UprightGraph W} (F : Γ.Embedding Υ) : MapsTo F.map Γ.support Υ.support := by
  rintro _ (h | h)
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
    exact .inl (mem_iUnion.2 ⟨F.coupon c, (s, t, 0), ⟨hs, ht, rfl⟩,
      (F.map_coupon c _ ⟨hs, ht, by norm_num⟩).symm⟩)
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨t', ht', e⟩ := F.exists_map_arc r (1 / 2, t, 0) ⟨by norm_num, ht, by norm_num⟩
    exact .inr (mem_iUnion.2 ⟨F.arc r, (1 / 2, t', 0), ⟨rfl, ht', rfl⟩, e.symm⟩)

/-- An arc that reaches the boundary of the larger manifold is the shortened arc there. -/
theorem UprightGraph.Portion.arc_eq_of_mem_boundary {V W : HQFT.Cobordism.{0} 2}
    {Γ : UprightGraph V} {Υ : UprightGraph W} (F : Γ.Portion Υ) {K : Set Υ.Coupon} (hF : F.IsOn K)
    {r : Γ.Arc} {r' : Υ.Arc} {p p' : ℝ × ℝ × ℝ} (hp : p ∈ FieldTheoryResults.SurgeryHQFT.box)
    (hp' : p' ∈ FieldTheoryResults.SurgeryHQFT.box) (h : F.map (Γ.arc r p) = Υ.arc r' p')
    (hb : Υ.arc r' p' ∈ (𝓡∂ (2 + 1)).boundary W.W) : F.arc r = r' := by
  rcases hF r p hp with ⟨t, ht, e⟩ | ⟨c, -, t, ht, e⟩
  · by_contra hr
    have hq : (p.1, t, p.2.2) ∈ FieldTheoryResults.SurgeryHQFT.box := ⟨hp.1, ht, hp.2.2⟩
    exact (Υ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hp')
      (e.symm.trans h)
  · have hq : (FieldTheoryResults.SurgeryHQFT.portPlace 1 0 p.1, t, p.2.2) ∈ FieldTheoryResults.SurgeryHQFT.box :=
      ⟨FurtherTheory.GraphHQFT.RibbonGraph.portPlace_mem (0 : Fin 1) hp.1, ht, hp.2.2⟩
    exact (Υ.coupon_notMem_boundary c hq (by rwa [← e, h])).elim

namespace UprightCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

namespace Composition

variable {P₀ : UprightCobordism M N} {P₁ : UprightCobordism N L} {P : UprightCobordism M L}
  (C : P₀.Composition P₁ P)

include C

/-- The arcs of the first graph end on the boundary or in the second one. -/
theorem meets : C.left.Meets C.right := by
  intro r e hr
  obtain ⟨a | a, rfl, rfl⟩ := P₀.exists_arcAt r e hr
  · refine .inl fun s hs z hz => ?_
    rw [← P₀.tile_eq (.inl a) (s, z) ⟨hs, hz⟩, ← P.range_place]
    exact ⟨_, (C.left_inl _).symm⟩
  · refine .inr ⟨P₁.arcAt (.inl a), ?_, fun s hs z hz => ?_⟩
    · have := P₁.arcAt_notMem_range (.inl a)
      rwa [show (!markEnd (M := N) (N := L) (.inl a)) = N.sign a from Bool.not_not _] at this
    · have h₀ := P₀.tile_eq (.inr a) (s, z) ⟨hs, hz⟩
      have h₁ := P₁.tile_eq (.inl a) (s, z) ⟨hs, hz⟩
      exact (congrArg C.right.map h₁.symm).trans ((C.left_inr _).symm.trans (congrArg _ h₀))

/-- The arcs of the second graph end on the boundary or in the first one. -/
theorem meets_symm : C.right.Meets C.left := by
  intro r e hr
  obtain ⟨a | a, rfl, rfl⟩ := P₁.exists_arcAt r e hr
  · refine .inr ⟨P₀.arcAt (.inr a), P₀.arcAt_notMem_range (.inr a), fun s hs z hz => ?_⟩
    have h₀ := P₀.tile_eq (.inr a) (s, z) ⟨hs, hz⟩
    have h₁ := P₁.tile_eq (.inl a) (s, z) ⟨hs, hz⟩
    refine Eq.trans ?_ ((congrArg C.left.map h₀.symm).trans
      ((C.left_inr _).trans (congrArg _ h₁)))
    exact congrArg (fun e => C.left.map (P₀.graph.arc _ (s, level e, z))) (Bool.not_not (N.sign a))
  · refine .inl fun s hs z hz => ?_
    rw [← P₁.tile_eq (.inr a) (s, z) ⟨hs, hz⟩, ← P.range_place]
    exact ⟨_, (C.right_inr _).symm⟩

/-- The arc at a marked point of the first surface is that of the first graph. -/
theorem arc_inl (a) : C.left.arc (P₀.arcAt (.inl a)) = P.arcAt (.inl a) := by
  have h := P.tile_eq (.inl a) _ mid_mem_unitTile
  have hp : ((1 / 2 : ℝ), level (markEnd (M := M) (N := N) (.inl a)), (0 : ℝ)) ∈
      FieldTheoryResults.SurgeryHQFT.box := ⟨mid_mem_unitTile.1, level_mem _, mid_mem_unitTile.2⟩
  exact C.left.arc_eq_of_mem_boundary C.isComposed.isOn hp hp
    ((congrArg C.left.map (P₀.tile_eq (.inl a) _ mid_mem_unitTile)).symm.trans
      ((C.left_inl _).trans h)) (h ▸ P.range_place ▸ mem_range_self _)

/-- The arc at a marked point of the last surface is that of the second graph. -/
theorem arc_inr (a) : C.right.arc (P₁.arcAt (.inr a)) = P.arcAt (.inr a) := by
  have h := P.tile_eq (.inr a) _ mid_mem_unitTile
  have hp : ((1 / 2 : ℝ), level (markEnd (M := M) (N := L) (.inr a)), (0 : ℝ)) ∈
      FieldTheoryResults.SurgeryHQFT.box := ⟨mid_mem_unitTile.1, level_mem _, mid_mem_unitTile.2⟩
  exact C.right.arc_eq_of_mem_boundary C.isComposed.isOn' hp hp
    ((congrArg C.right.map (P₁.tile_eq (.inr a) _ mid_mem_unitTile)).symm.trans
      ((C.right_inr _).trans h)) (h ▸ P.range_place ▸ mem_range_self _)

/-- The maps off both graphs agree where the manifolds meet. -/
theorem map_eq (v : ↥P₀.graph.supportᶜ) (v' : ↥P₁.graph.supportᶜ)
    (e : C.left.map v = C.right.map v') : P₀.map v = P₁.map v' := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨v', hv'⟩ := v'
  obtain ⟨h₀, h₁, h₂⟩ := C.isComposed.mem_boundary v v' e
  rw [← P₀.range_place] at h₀
  rw [← P₁.range_place] at h₁
  obtain ⟨m | n, rfl⟩ := h₀
  · exact (h₂ (P.range_place ▸ ⟨_, (C.left_inl m).symm⟩)).elim
  obtain ⟨n' | l, rfl⟩ := h₁
  · obtain rfl : n = n' := by
      have := C.right.injective_map ((C.left_inr n).symm.trans e)
      exact Sum.inl_injective (P₁.injective_place this)
    have hn : ∀ a, N.tile a (1 / 2, 0) ≠ n := by
      rintro a rfl
      exact hv (P₀.place_mem_support (.inr a))
    exact (P₀.map_inr ⟨n, hn⟩ hv).trans (P₁.map_inl ⟨n, hn⟩ hv').symm
  · exact (h₂ (e ▸ P.range_place ▸ ⟨_, (C.right_inr l).symm⟩)).elim

variable {A₀ : P₀.graph.Bisection} {A₁ : P₁.graph.Bisection} {b : P.graph.Bisection}
  {T : UprightGraph P.space} (D₀ : A₀.graph.Embedding T) (D₁ : A₁.graph.Embedding T)

/-- **The map off the graph without the joins** is that of both graphs. -/
theorem exists_map (h₀ : ∀ v, D₀.map v = C.left.map v) (h₁ : ∀ v, D₁.map v = C.right.map v) :
    ∃ g : C(↥T.supportᶜ, X), UprightGraph.Refinement.Agree D₀.map g (A₀.map P₀.map) ∧
      UprightGraph.Refinement.Agree D₁.map g (A₁.map P₁.map) ∧
        UprightGraph.Refinement.Agree id (b.map P.map) g := by
  have hs₀ : C.left.map ⁻¹' T.supportᶜ ⊆ P₀.graph.supportᶜ := fun v hv h =>
    hv (h₀ v ▸ D₀.mapsTo_support (A₀.support_subset h))
  have hs₁ : C.right.map ⁻¹' T.supportᶜ ⊆ P₁.graph.supportᶜ := fun v hv h =>
    hv (h₁ v ▸ D₁.mapsTo_support (A₁.support_subset h))
  obtain ⟨g, hg₀, hg₁⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((C.left.map.continuous.isClosedEmbedding C.left.injective_map).restrictPreimage T.supportᶜ)
    ((C.right.map.continuous.isClosedEmbedding C.right.injective_map).restrictPreimage T.supportᶜ)
    (by
      refine eq_univ_of_forall fun w => ?_
      rcases C.isComposed.range_union.superset (mem_univ w.1) with ⟨v, hv⟩ | ⟨v, hv⟩
      exacts [.inl ⟨⟨v, mem_preimage.2 (hv ▸ w.2)⟩, Subtype.ext hv⟩,
        .inr ⟨⟨v, mem_preimage.2 (hv ▸ w.2)⟩, Subtype.ext hv⟩])
    (P₀.map.comp (.inclusion hs₀)) (P₁.map.comp (.inclusion hs₁))
    fun v v' e => C.map_eq _ _ (congrArg Subtype.val e)
  refine ⟨g, fun w v e => ?_, fun w v e => ?_, fun w' w e => ?_⟩
  · have hv : (w : P.space.W) = C.left.map v := e.trans (h₀ v)
    exact (congrArg g (Subtype.ext hv)).trans (hg₀ ⟨v, mem_preimage.2 (hv ▸ w.2)⟩)
  · have hv : (w : P.space.W) = C.right.map v := e.trans (h₁ v)
    exact (congrArg g (Subtype.ext hv)).trans (hg₁ ⟨v, mem_preimage.2 (hv ▸ w.2)⟩)
  · rcases C.isComposed.range_union.superset (mem_univ w.1) with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hw : v ∈ C.left.map ⁻¹' T.supportᶜ := mem_preimage.2 (hv ▸ w.2)
      exact (C.map_left _ ⟨v, hs₀ hw⟩ (e.trans hv.symm)).trans
        ((hg₀ ⟨v, hw⟩).symm.trans (congrArg g (Subtype.ext hv)))
    · have hw : v ∈ C.right.map ⁻¹' T.supportᶜ := mem_preimage.2 (hv ▸ w.2)
      exact (C.map_right _ ⟨v, hs₁ hw⟩ (e.trans hv.symm)).trans
        ((hg₁ ⟨v, hw⟩).symm.trans (congrArg g (Subtype.ext hv)))

end Composition

end UprightCobordism

end FurtherTheorems.GraphHQFT

end
