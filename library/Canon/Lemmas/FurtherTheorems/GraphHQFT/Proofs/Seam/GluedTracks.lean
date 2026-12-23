/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cut
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Gluing

/-!
# Tracks of an upright graph that is glued from two

Tracks of the arcs of two upright graphs between marked surfaces that begin with the chosen tracks
of the marked points give tracks of the arcs of the glued graph.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.IsGlued.injective_arc`,
  `UprightGraph.Embedding.IsGlued.exists_end`: an arc of the glued graph contains at most one arc of
  each part, and if it contains arcs of both, they meet in their ends.
* `FurtherTheorems.GraphHQFT.UprightCobordism.Gluing.exists_tracks`: the tracks.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

namespace UprightGraph.Embedding

variable {V V' W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Γ' : UprightGraph V'}
  {Υ : UprightGraph W} {F : Γ.Embedding Υ} {F' : Γ'.Embedding Υ}

theorem IsGlued.eq_of_leg_eq (h : F.IsGlued F') {top : Bool} {a b : Γ.Slot}
    (e : F.arc (Γ.leg top a) = F.arc (Γ.leg top b)) : a = b := by
  obtain ⟨c, i⟩ := a
  obtain ⟨d, j⟩ := b
  have e := Υ.injective_leg top ((F.leg_eq top c i).trans (e.trans (F.leg_eq top d j).symm))
  obtain rfl : c = d := Sum.inl_injective (h.bijective_coupon.1 (congrArg Sigma.fst e))
  simpa using e

theorem IsGlued.leg_ne (h : F.IsGlued F') (top : Bool) (a : Γ.Slot) (b : Γ'.Slot) :
    F.arc (Γ.leg top a) ≠ F'.arc (Γ'.leg top b) := fun e =>
  Sum.inl_ne_inr (h.bijective_coupon.1 (a₁ := .inl a.1) (a₂ := .inr b.1) (congrArg Sigma.fst
    (Υ.injective_leg top ((F.leg_eq top a.1 a.2).trans (e.trans (F'.leg_eq top b.1 b.2).symm)))))

/-- An arc of the glued graph contains at most one arc of a part. -/
theorem IsGlued.injective_arc (h : F.IsGlued F') (hΓ : Γ.IsTied) (hΓ' : Γ'.IsTied) :
    Injective F.arc := by
  intro b b' e
  obtain ⟨top, a, rfl⟩ := hΓ b
  obtain ⟨top', a', rfl⟩ := hΓ b'
  obtain rfl | ht := eq_or_ne top' top
  · rw [h.eq_of_leg_eq e]
  obtain rfl : top' = !top := Bool.eq_not.2 ht
  by_cases hb : Γ.leg top a ∈ range (Γ.leg !top)
  · obtain ⟨a'', ha''⟩ := hb
    rw [← ha''] at e ⊢
    rw [h.eq_of_leg_eq e]
  · obtain ⟨r, hr, hr', -⟩ := h.goesOn _ top hb (e ▸ ⟨_, F.leg_eq (!top) a'.1 a'.2⟩)
    obtain ⟨top₁, a₁, rfl⟩ := hΓ' r
    obtain rfl : top₁ = !top := Bool.eq_not.2 fun ht => hr (ht ▸ mem_range_self _)
    exact (h.leg_ne _ _ _ (e.symm.trans hr'.symm)).elim

/-- Arcs of both parts in one arc of the glued graph meet in their ends. -/
theorem IsGlued.exists_end (h : F.IsGlued F') (hΓ : Γ.IsTied) (hΓ' : Γ'.IsTied) {b : Γ.Arc}
    {b' : Γ'.Arc} (e : F.arc b = F'.arc b') : ∃ i, b ∉ range (Γ.leg !i) ∧ b' ∉ range (Γ'.leg i) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        F'.map (Γ'.arc b' (s, level !i, z)) = F.map (Γ.arc b (s, level i, z)) := by
  obtain ⟨top, a, rfl⟩ := hΓ b
  obtain ⟨top', a', rfl⟩ := hΓ' b'
  obtain rfl : top' = !top := Bool.eq_not.2 fun ht => by
    subst ht
    exact h.leg_ne _ _ _ e
  have hb : Γ.leg top a ∉ range (Γ.leg !top) := fun ⟨a'', ha''⟩ => h.leg_ne _ a'' a' (ha'' ▸ e)
  obtain ⟨r, hr, hr', H⟩ := h.goesOn _ top hb (e ▸ ⟨_, F'.leg_eq (!top) a'.1 a'.2⟩)
  obtain rfl := h.symm.injective_arc hΓ' hΓ (hr'.trans e)
  exact ⟨top, hb, hr, H⟩

/-- Every arc of the glued graph that meets a coupon contains an arc of a part. -/
theorem IsGlued.exists_arc_eq (h : F.IsGlued F') (hΥ : Υ.IsTied) (b : Υ.Arc) :
    (∃ a, F.arc a = b) ∨ ∃ a, F'.arc a = b := by
  obtain ⟨top, ⟨c, i⟩, rfl⟩ := hΥ b
  obtain ⟨c | c, rfl⟩ := h.bijective_coupon.2 c
  · exact .inl ⟨_, F.arc_leg top c i⟩
  · exact .inr ⟨_, F'.arc_leg top c i⟩

variable {X : Type v'} [TopologicalSpace X] {h : C(↥Υ.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)}
  (hg : Refinement.Agree F.map h g)

/-- Classes of paths along the parallel copy of an arc and along that of the larger arc. -/
theorem along_trans_arcClass {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r') {s t : I}
    (ht : F.height r s = t) {y : X} (hy : h (Υ.front r' t) = y) (hy' : g (Γ.front r s) = y) :
    (along (h.comp (Υ.front r')) (s := t) (t := 1) hy rfl).trans (F.arcClass hg hr) =
      along (g.comp (Γ.front r)) (s := s) (t := 1) hy' rfl := by
  subst ht
  exact (along_trans _ _ _).trans
    (along_comp (F.height r) (fun t => (F.map_front_eq hg hr t).symm) _ _).symm

end UprightGraph.Embedding

/-- Points of the parallel copies of arcs. -/
theorem UprightGraph.eq_of_front_eq {W : HQFT.Cobordism.{0} 2} {Υ : UprightGraph W} {b b' : Υ.Arc}
    {t t' : I} (h : (Υ.front b t : W.W) = Υ.front b' t') : b = b' ∧ t = t' := by
  have hp : ∀ t : I, ((1 / 2 : ℝ), (t : ℝ), (1 : ℝ)) ∈ box := fun t =>
    ⟨by norm_num, t.2, by norm_num⟩
  obtain rfl : b = b' := by_contra fun hb => (Υ.arc_disjoint b b' hb).ne_of_mem
    (mem_image_of_mem _ (hp t)) (mem_image_of_mem _ (hp t')) h
  exact ⟨rfl, Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
    ((Υ.isThick_arc b).injOn_box (hp t) (hp t') h))⟩

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

namespace UprightCobordism

theorem place_pushed (P : UprightCobordism M N) (i : Marks M N) : P.place (markTile i (1 / 2, 1)) =
    P.graph.front (P.arcAt i) (unitLevel (markEnd i)) :=
  P.tile_eq i _ ⟨by norm_num, by norm_num⟩

namespace Gluing

variable {P₀ : UprightCobordism M N} {P₁ : UprightCobordism N L} {P : UprightCobordism M L}
  (g : P₀.Gluing P₁ P)

/-- The arc at a marked point of the incoming surface. -/
theorem left_arcAt (a : Fin M.marks) : g.left.arc (P₀.arcAt (.inl a)) = P.arcAt (.inl a) ∧
    g.left.height (P₀.arcAt (.inl a)) (unitLevel !M.sign a) = unitLevel !M.sign a :=
  UprightGraph.eq_of_front_eq ((g.left.front_eq _ _).symm.trans
    ((congrArg g.left.map (P₀.place_pushed (.inl a))).symm.trans
      ((g.left_inl _).trans (P.place_pushed (.inl a)))))

/-- The arc at a marked point of the outgoing surface. -/
theorem right_arcAt (a : Fin L.marks) : g.right.arc (P₁.arcAt (.inr a)) = P.arcAt (.inr a) ∧
    g.right.height (P₁.arcAt (.inr a)) (unitLevel (L.sign a)) = unitLevel (L.sign a) :=
  UprightGraph.eq_of_front_eq ((g.right.front_eq _ _).symm.trans
    ((congrArg g.right.map (P₁.place_pushed (.inr a))).symm.trans
      ((g.right_inr _).trans (P.place_pushed (.inr a)))))

/-- The arc at a marked point of the surface between. -/
theorem left_arcAt_inr (a : Fin N.marks) :
    g.left.arc (P₀.arcAt (.inr a)) = g.right.arc (P₁.arcAt (.inl a)) ∧
      g.left.height (P₀.arcAt (.inr a)) (unitLevel (N.sign a)) =
        g.right.height (P₁.arcAt (.inl a)) (unitLevel !N.sign a) :=
  UprightGraph.eq_of_front_eq ((g.left.front_eq _ _).symm.trans
    ((congrArg g.left.map (P₀.place_pushed (.inr a))).symm.trans ((g.left_inr _).trans
      ((congrArg g.right.map (P₁.place_pushed (.inl a))).trans (g.right.front_eq _ _)))))

/-- Arcs of both parts in one arc of the glued graph meet in a marked point of the surface
between. -/
theorem exists_seam (h₀ : P₀.graph.IsTied) (h₁ : P₁.graph.IsTied) {b : P₀.graph.Arc}
    {b' : P₁.graph.Arc} (e : g.left.arc b = g.right.arc b') :
    ∃ a, P₀.arcAt (.inr a) = b ∧ P₁.arcAt (.inl a) = b' := by
  obtain ⟨i, hb, hb', H⟩ := g.isGlued.exists_end h₀ h₁ e
  obtain ⟨j, rfl, rfl⟩ := P₀.exists_arcAt b i hb
  obtain ⟨j', rfl, hj'⟩ := P₁.exists_arcAt b' (!markEnd j) (by rwa [Bool.not_not])
  have H' : g.left.map (P₀.place (markTile j (1 / 2, 0))) =
      g.right.map (P₁.place (markTile j' (1 / 2, 0))) := by
    have hq : ((1 / 2 : ℝ), (0 : ℝ)) ∈ unitTile := ⟨by norm_num, by norm_num⟩
    rw [P₀.tile_eq j _ hq, P₁.tile_eq j' _ hq, hj']
    exact (H _ hq.1 _ hq.2).symm
  have hP : ∀ m, P.place m ∈ (𝓡∂ (2 + 1)).boundary P.space.W := fun m =>
    P.range_place ▸ mem_range_self m
  obtain ⟨-, -, hm⟩ := g.isGlued.mem_boundary _ _ H'
  rcases j with a | a
  · exact (hm ((g.left_inl _).symm ▸ hP _)).elim
  rcases j' with a' | a'
  · have h := P₀.injective_place (g.left.injective_map (H'.trans (g.left_inr _).symm))
    obtain rfl : a = a' := Sum.inr_injective (eq_of_markTile_eq (M := M) (N := N) (i := .inr a)
      (j := .inr a') ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h)
    exact ⟨a, rfl, rfl⟩
  · exact (hm (H' ▸ (g.right_inr _).symm ▸ hP _)).elim

/-- **Tracks of both parts** that begin with the chosen tracks of the marked points are led along
tracks of the glued graph. -/
theorem exists_tracks (h₀ : P₀.graph.IsTied) (h₁ : P₁.graph.IsTied) (h : P.graph.IsTied)
    {ρ₀ : ∀ b, Path.Homotopic.Quotient x (P₀.map (P₀.graph.front b 1))}
    (hρ₀ : ∀ i, ρ₀ (P₀.arcAt i) = (markTrack i).trans (P₀.tileClass i))
    {ρ₁ : ∀ b, Path.Homotopic.Quotient x (P₁.map (P₁.graph.front b 1))}
    (hρ₁ : ∀ i, ρ₁ (P₁.arcAt i) = (markTrack i).trans (P₁.tileClass i)) :
    ∃ ρ : ∀ b, Path.Homotopic.Quotient x (P.map (P.graph.front b 1)),
      (∀ b, (ρ (g.left.arc b)).trans (g.left.arcClass g.map_left rfl) = ρ₀ b) ∧
      (∀ b, (ρ (g.right.arc b)).trans (g.right.arcClass g.map_right rfl) = ρ₁ b) ∧
      ∀ i, ρ (P.arcAt i) = (markTrack i).trans (P.tileClass i) := by
  have cancel : ∀ {y z : X} {α β : Path.Homotopic.Quotient x y} {γ : Path.Homotopic.Quotient y z},
      α.trans γ = β.trans γ → α = β := fun {_ _ _ _ γ} e => by
    simpa [Path.Homotopic.Quotient.trans_assoc] using
      congrArg (Path.Homotopic.Quotient.trans · γ.symm) e
  have H : ∀ b, ∃ c : Path.Homotopic.Quotient x (P.map (P.graph.front b 1)),
      (∀ b₀ (e : g.left.arc b₀ = b), c.trans (g.left.arcClass g.map_left e) = ρ₀ b₀) ∧
      ∀ b₁ (e : g.right.arc b₁ = b), c.trans (g.right.arcClass g.map_right e) = ρ₁ b₁ := by
    have key : ∀ {y z : X} (α : Path.Homotopic.Quotient x y) (γ : Path.Homotopic.Quotient z y),
        (α.trans γ.symm).trans γ = α := fun α γ => by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have key' : ∀ {y z w w' : X} (τ : Path.Homotopic.Quotient x y)
        (α : Path.Homotopic.Quotient y z) (β : Path.Homotopic.Quotient z w)
        (γ : Path.Homotopic.Quotient z w'),
          ((τ.trans (α.trans β)).trans β.symm).trans γ = τ.trans (α.trans γ) := fun τ α β γ => by
      simp [Path.Homotopic.Quotient.trans_assoc]
    intro b
    by_cases hb : ∃ b₀, g.left.arc b₀ = b
    · obtain ⟨b₀, rfl⟩ := hb
      refine ⟨(ρ₀ b₀).trans (g.left.arcClass g.map_left rfl).symm, fun b' e => ?_, fun b₁ e => ?_⟩
      · obtain rfl := g.isGlued.injective_arc h₀ h₁ e
        exact key _ _
      · obtain ⟨a, rfl, rfl⟩ := g.exists_seam h₀ h₁ e.symm
        have hy := P₀.map_front (.inr a)
        have hy' := (g.left.map_front_eq g.map_left rfl _).trans hy
        have e₀ : _ = P₀.tileClass (.inr a) :=
          UprightGraph.Embedding.along_trans_arcClass g.map_left rfl rfl hy' hy
        have e₁ : _ = P₁.tileClass (.inl a) := UprightGraph.Embedding.along_trans_arcClass
          g.map_right e (g.left_arcAt_inr a).2.symm hy' (P₁.map_front (.inl a))
        rw [hρ₀, hρ₁, ← e₀, ← e₁]
        exact key' _ _ _ _
    · obtain ⟨b₁, rfl⟩ := (g.isGlued.exists_arc_eq h b).resolve_left hb
      refine ⟨(ρ₁ b₁).trans (g.right.arcClass g.map_right rfl).symm, fun b' e => (hb ⟨b', e⟩).elim,
        fun b' e => ?_⟩
      obtain rfl := g.isGlued.symm.injective_arc h₁ h₀ e
      exact key _ _
  choose ρ hl hr using H
  refine ⟨ρ, fun b => hl _ b rfl, fun b => hr _ b rfl, ?_⟩
  rintro (a | a)
  · obtain ⟨e, ht⟩ := g.left_arcAt a
    refine cancel ((hl _ _ e).trans ((hρ₀ _).trans ?_))
    rw [Path.Homotopic.Quotient.trans_assoc]
    exact congrArg _ (UprightGraph.Embedding.along_trans_arcClass g.map_left e ht _ _).symm
  · obtain ⟨e, ht⟩ := g.right_arcAt a
    refine cancel ((hr _ _ e).trans ((hρ₁ _).trans ?_))
    rw [Path.Homotopic.Quotient.trans_assoc]
    exact congrArg _ (UprightGraph.Embedding.along_trans_arcClass g.map_right e ht _ _).symm

end Gluing

end UprightCobordism

end FurtherTheorems.GraphHQFT

end
