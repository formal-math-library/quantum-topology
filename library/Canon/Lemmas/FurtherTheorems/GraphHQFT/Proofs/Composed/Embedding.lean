/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.OfUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.LabelledColouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.PortionBeads

/-!
# A part of a composed graph after the joins are erased

The arcs of a portion of an upright graph and those of this graph have common beads.  If all coupons
that are not in the portion and on which its arcs run are erased, then the portion is embedded.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.Erased`: the graph without these coupons.
* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.Meets.embedding`: the embedding.
-/

open Set Function RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem level_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V W U : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W}
  {T : UprightGraph U}

namespace Portion

/-- **The beads and coupons that remain**: the graph `T` is refined by the graph `Υ` with beads, and
the coupons of `Υ` that are not in `K` are erased in `T`. -/
structure Erased (F : Γ.Portion Υ) (A : Γ.Bisection) (B : Υ.Bisection) (K : Set Υ.Coupon)
    {j : U.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} (E : B.graph.Refinement T j) : Prop where
  bead_eq : ∀ r, B.bead (F.arc r) = F.map ∘ A.bead r
  isOn : F.IsOn K
  coupon_mem : ∀ c, F.coupon c ∈ K
  range_coupon : range E.coupon = (Sum.inl '' Kᶜ)ᶜ

namespace Erased

variable {F : Γ.Portion Υ} {A : Γ.Bisection} {B : Υ.Bisection} {K : Set Υ.Coupon}
  {j : U.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} {E : B.graph.Refinement T j} (h : F.Erased A B K E)

include h

/-- A piece of an arc and that of the shortened arc have the same points on the bead. -/
theorem piece_level (x : Γ.Piece) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    F.map (A.piece x (s, level !x.2, z)) = B.piece (F.arc x.1, x.2) (s, level !x.2, z) := by
  have h₁ := A.graph.arc_level x.2 ⟨.inr x.1, (0 : Fin 1)⟩ hs hz
  have h₂ := B.graph.arc_level x.2 ⟨.inr (F.arc x.1), (0 : Fin 1)⟩ hs hz
  refine (congrArg F.map h₁).trans (Eq.trans ?_ h₂.symm)
  exact (congrFun (h.bead_eq x.1) _).symm

/-- The points of a piece of an arc are on lines of arcs of the graph `T`. -/
theorem exists_line (x : Γ.Piece) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ r, ∃ t ∈ Icc (0 : ℝ) 1, F.map (A.piece x p) = j (T.arc r (p.1, t, p.2.2)) := by
  rcases h.isOn x.1 _ (A.withHeight_mem x hp) with ⟨t, ht, e⟩ | ⟨c, hc, t, ht, e⟩
  · rcases B.exists_arc_eq (F.arc x.1) (p := (p.1, t, p.2.2)) ⟨hp.1, ht, hp.2.2⟩ with
      ⟨e', u, hu, e₁⟩ | ⟨u, hu, e₁⟩
    · obtain ⟨t', ht', e₂⟩ := E.arc_eq (F.arc x.1, e') (p.1, u, p.2.2) ⟨hp.1, hu, hp.2.2⟩
      exact ⟨_, t', ht', e.trans (e₁.symm.trans e₂)⟩
    · have h₂ : A.piece x p = A.bead x.1 (portPlace 1 0 p.1, u, p.2.2) := F.injective_map
        (e.trans (e₁.symm.trans (congrFun (h.bead_eq x.1) _)))
      have hx : p.2.1 = level !x.2 := by
        obtain ⟨top, i, hx, h₃⟩ := A.piece_coupon x (.inr x.1) hp
          (show (portPlace 1 0 p.1, u, p.2.2) ∈ box from
            ⟨portPlace_mem (0 : Fin 1) hp.1, hu, hp.2.2⟩) h₂
        exact h₃.trans (congrArg (fun x : Γ.Piece => level !x.2) hx)
      obtain ⟨t', ht', e₂⟩ := E.arc_eq (F.arc x.1, x.2) p hp
      refine ⟨_, t', ht', Eq.trans ?_ e₂⟩
      rw [show p = (p.1, level !x.2, p.2.2) from Prod.ext rfl (Prod.ext hx rfl)]
      exact h.piece_level x hp.1 hp.2.2
  · have hc' : Sum.inl c ∉ range E.coupon := h.range_coupon ▸ fun hc' => hc' ⟨c, hc, rfl⟩
    have i : Fin (B.graph.size (.inl c)) := ⟨0, B.graph.size_pos _⟩
    obtain ⟨t', ht', e₂⟩ := E.coupon_inserted _ hc' i p.1 hp.1 t ht p.2.2 hp.2.2
    exact ⟨_, t', ht', e.trans e₂⟩

/-- They are on the arc that contains the shortened arc. -/
theorem exists_map_eq (x : Γ.Piece) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    F.map (A.piece x p) = j (T.arc (E.arc (F.arc x.1, x.2)) (p.1, t, p.2.2)) := by
  set r := E.arc (F.arc x.1, x.2)
  have hc : ∀ ρ, IsClosed (j ∘ T.arc ρ '' box) := fun ρ =>
    (isCompact_box.image_of_continuousOn (E.continuousOn_comp_arc ρ)).isClosed
  have hK : IsPreconnected (F.map ∘ A.piece x '' box) :=
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))).isPreconnected.image _
      (F.map.continuous.comp_continuousOn (A.graph.continuousOn_arc x))
  have hl : ∀ {ρ t} {p : ℝ × ℝ × ℝ} {w}, p ∈ box → t ∈ Icc (0 : ℝ) 1 →
      w = j (T.arc ρ (p.1, t, p.2.2)) → w ∈ j ∘ T.arc ρ '' box := fun {_ t p _} hp ht e =>
    ⟨(p.1, t, p.2.2), ⟨hp.1, ht, hp.2.2⟩, e.symm⟩
  obtain ⟨ρ, t, ht, e⟩ := h.exists_line x hp
  by_cases hr : r = ρ
  · exact ⟨t, ht, hr ▸ e⟩
  have hq : (0, level !x.2, 0) ∈ box := ⟨by simp, level_mem _, by simp⟩
  obtain ⟨t', ht', e'⟩ := E.arc_eq (F.arc x.1, x.2) _ hq
  obtain ⟨_, -, ⟨q, hq, rfl⟩, h₂⟩ := isPreconnected_closed_iff.1 hK _ _ (hc r)
    (isClosed_iUnion_of_finite fun ρ : {ρ // r ≠ ρ} => hc ρ) (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨ρ, t, ht, e⟩ := h.exists_line x hp
      by_cases hr : r = ρ
      · exact .inl (hr ▸ hl hp ht e)
      · exact .inr (mem_iUnion.2 ⟨⟨ρ, hr⟩, hl hp ht e⟩))
    ⟨_, ⟨_, hq, rfl⟩, hl hq ht' ((h.piece_level x hq.1 hq.2.2).trans e')⟩
    ⟨_, ⟨p, hp, rfl⟩, mem_iUnion.2 ⟨⟨ρ, hr⟩, hl hp ht e⟩⟩
  obtain ⟨ρ, q', hq', e'⟩ := mem_iUnion.1 h₂
  exact ((T.arc_disjoint _ _ ρ.2).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hq')
    (E.injective e').symm).elim

theorem exists_coupon (c : A.graph.Coupon) : ∃ d, E.coupon d = Sum.map F.coupon F.arc c := by
  refine h.range_coupon.superset ?_
  rintro ⟨c', hc', e⟩
  rcases c with c | r
  exacts [hc' (Sum.inl_injective e ▸ h.coupon_mem c), Sum.inl_ne_inr e]

/-- What remains of a coupon or of a bead. -/
def coupon (c : A.graph.Coupon) : T.Coupon :=
  (h.exists_coupon c).choose

theorem coupon_eq (c : A.graph.Coupon) : E.coupon (h.coupon c) = Sum.map F.coupon F.arc c :=
  (h.exists_coupon c).choose_spec

theorem size_eq (c : A.graph.Coupon) : A.graph.size c = T.size (h.coupon c) := by
  rw [← E.size_eq, h.coupon_eq]
  rcases c with c | r
  exacts [F.size_eq c, rfl]

theorem leg_eq (top : Bool) (c : A.graph.Coupon) (i : Fin (A.graph.size c)) :
    T.leg top ⟨h.coupon c, i.cast (h.size_eq c)⟩ =
      E.arc (F.arc (A.graph.leg top ⟨c, i⟩).1, (A.graph.leg top ⟨c, i⟩).2) := by
  rcases c with c | r
  · have h₁ := E.arc_leg_of_eq (h.coupon_eq (.inl c)) top (i.cast (F.size_eq c))
    exact h₁.symm.trans (congrArg (fun r => E.arc (r, !top)) (F.leg_eq top c i))
  · exact (E.arc_leg_of_eq (h.coupon_eq (.inr r)) top i).symm

/-- The arc at a bead is attached. -/
theorem arc_mem_range (x : Γ.Piece) : E.arc (F.arc x.1, x.2) ∈ range (T.leg x.2) :=
  ⟨_, h.leg_eq x.2 (.inr x.1) (0 : Fin 1)⟩

end Erased

section Meets

variable {V' : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph V'} (F : Γ.Portion Υ) (F' : Γ'.Portion Υ)

/-- **The free ends** of the arcs of the one portion are on the boundary or are ends of arcs of the
other one. -/
def Meets : Prop :=
  ∀ r e, r ∉ range (Γ.leg !e) →
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      F.map (Γ.arc r (s, level e, z)) ∈ (𝓡∂ (2 + 1)).boundary W.W) ∨
    ∃ r' ∉ range (Γ'.leg e), ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      F'.map (Γ'.arc r' (s, level !e, z)) = F.map (Γ.arc r (s, level e, z))

variable {F F'} {A : Γ.Bisection} {A' : Γ'.Bisection} {B : Υ.Bisection} {K : Set Υ.Coupon}
  {j : U.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W} {E : B.graph.Refinement T j} (hm : F.Meets F')
  (h : F.Erased A B K E) (h' : F'.Erased A' B K E)

include hm h h'

theorem Meets.exists_end {x : Γ.Piece} {e : Bool} (hx : x ∉ range (A.graph.leg !e)) :
    E.arc (F.arc x.1, x.2) ∉ range (T.leg !e) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      F.map (A.piece x (s, level e, z)) = j (T.arc (E.arc (F.arc x.1, x.2)) (s, level e, z))) ∨
    E.arc (F.arc x.1, x.2) ∈ range (T.leg !e) ∧ ∃ x' ∉ range (A'.graph.leg e),
      E.arc (F'.arc x'.1, x'.2) = E.arc (F.arc x.1, x.2) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
          F'.map (A'.piece x' (s, level !e, z)) = F.map (A.piece x (s, level e, z)) := by
  obtain ⟨rfl, hr, he⟩ := A.piece_free hx
  rcases hm _ _ hr with hb | ⟨r', hr', H⟩
  · have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        E.arc (F.arc x.1, x.2) ∉ range (T.leg !x.2) ∧ F.map (A.piece x (s, level x.2, z)) =
          j (T.arc (E.arc (F.arc x.1, x.2)) (s, level x.2, z)) := fun s hs z hz => by
      obtain ⟨t, ht, e⟩ := h.exists_map_eq x (p := (s, level x.2, z)) ⟨hs, level_mem _, hz⟩
      have hb := hb s hs z hz
      rw [← he, e, ← mem_preimage, j.preimage_boundary (by simp),
        T.arc_mem_boundary_iff _ ⟨hs, ht, hz⟩] at hb
      obtain ⟨e', hf, rfl : t = level e'⟩ := hb
      obtain rfl | rfl : e' = x.2 ∨ e' = !x.2 := by cases e' <;> cases x.2 <;> simp
      · exact ⟨hf, e⟩
      · exact (hf (by rw [Bool.not_not]; exact h.arc_mem_range x)).elim
    exact .inl ⟨(key 0 (by simp) 0 (by simp)).1, fun s hs z hz => (key s hs z hz).2⟩
  · have hx' : (r', !x.2) ∉ range (A'.graph.leg x.2) := fun hx' => by
      have := (Bisection.mem_range_leg (Γ := Γ') (e := !x.2)).1
        (show (r', !x.2) ∈ range (Bisection.leg !!x.2) by rwa [Bool.not_not]) rfl
      exact hr' (by rwa [Bool.not_not] at this)
    have H' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
        F'.map (A'.piece (r', !x.2) (s, level !x.2, z)) = F.map (A.piece x (s, level x.2, z)) :=
      fun s hs z hz => by
        rw [he, ← H s hs z hz]
        exact congrArg (fun t => F'.map (Γ'.arc r' (s, t, z))) (A'.heights_level (r', !x.2) s z)
    have ha : E.arc (F'.arc r', !x.2) = E.arc (F.arc x.1, x.2) := by
      obtain ⟨t, ht, e⟩ := h.exists_map_eq x (p := (0, level x.2, 0))
        ⟨by simp, level_mem _, by simp⟩
      obtain ⟨t', ht', e'⟩ := h'.exists_map_eq (r', !x.2) (p := (0, level !x.2, 0))
        ⟨by simp, level_mem _, by simp⟩
      by_contra hne
      exact (T.arc_disjoint _ _ hne).ne_of_mem
        (mem_image_of_mem _ (show (0, t', 0) ∈ box from ⟨by simp, ht', by simp⟩))
        (mem_image_of_mem _ (show (0, t, 0) ∈ box from ⟨by simp, ht, by simp⟩))
        (j.injective (e'.symm.trans ((H' 0 (by simp) 0 (by simp)).trans e)))
    exact .inr ⟨ha ▸ h'.arc_mem_range (r', !x.2), _, hx', ha, H'⟩

/-- **A portion is embedded in the graph without the joins.** -/
def Meets.embedding (hj : U.orientation.IsPreserving W.orientation j) : A.graph.Embedding T where
  map := ⟨j.symm ∘ F.map, j.symm.continuous.comp F.map.continuous⟩
  injective_map := j.symm.injective.comp F.injective_map
  isLocalCycleAt v hv c := by
    have hd : ∀ v, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) F.map v := fun v =>
      (F.contMDiff_map v).mdifferentiableAt (by simp)
    refine isLocalCycleAt_of_preservesAt (f := ⟨j.symm ∘ F.map, _⟩)
      (j.symm.injective.comp F.injective_map) hv ?_ ?_
    · exact (j.symm.mdifferentiable (by simp) _).comp v (hd v)
    · exact (V.orientation.preservesAt_toOrientation_iff U.orientation v).2
        ((hj.symm (by simp)).comp F.isPreserving (j.symm.mdifferentiable (by simp)) hd v)
  coupon := h.coupon
  size_eq := h.size_eq
  arc x := E.arc (F.arc x.1, x.2)
  leg_eq := h.leg_eq
  map_coupon c p hp := by
    refine j.injective ((j.apply_symm_apply _).trans (Eq.trans ?_ (E.coupon_eq _ hp)))
    rw [h.coupon_eq]
    rcases c with c | r
    exacts [F.map_coupon c p hp, (congrFun (h.bead_eq r) p).symm]
  exists_map_arc x p hp := by
    obtain ⟨t, ht, e⟩ := h.exists_map_eq x hp
    exact ⟨t, ht, j.injective ((j.apply_symm_apply _).trans e)⟩
  map_end x e hx s hs z hz := by
    have hx' : x ∉ range (A.graph.leg !e) := by
      rintro ⟨⟨c, i⟩, rfl⟩
      exact hx ⟨_, h.leg_eq _ c i⟩
    rcases hm.exists_end h h' hx' with ⟨-, H⟩ | ⟨hx', -⟩
    exacts [j.injective ((j.apply_symm_apply _).trans (H s hs z hz)), (hx hx').elim]

omit hm h h'

variable (hj : U.orientation.IsPreserving W.orientation j)

theorem Meets.goesOn (hm : F.Meets F') (hm' : F'.Meets F) (h : F.Erased A B K E)
    (h' : F'.Erased A' B K E) : (hm.embedding h h' hj).GoesOn (hm'.embedding h' h hj) := by
  intro x e hx hx'
  rcases hm.exists_end h h' hx with ⟨H, -⟩ | ⟨-, x', hx₁, ha, H⟩
  exacts [(H hx').elim, ⟨x', hx₁, ha, fun s hs z hz => congrArg j.symm (H s hs z hz)⟩]

/-- **The graph without the joins is glued from both portions.** -/
theorem IsComposed.isGlued (hc : F.IsComposed F') (hm : F.Meets F') (hm' : F'.Meets F)
    (h : F.Erased A B (range (Sum.elim F.coupon F'.coupon)) E)
    (h' : F'.Erased A' B (range (Sum.elim F.coupon F'.coupon)) E) :
    (hm.embedding h h' hj).IsGlued (hm'.embedding h' h hj) where
  bijective_coupon := by
    have hE : ∀ c, E.coupon (Sum.elim h.coupon h'.coupon ((Equiv.sumSumSumComm _ _ _ _).symm c)) =
        Sum.map (Sum.elim F.coupon F'.coupon) (Sum.elim F.arc F'.arc) c := by
      rintro ((c | c) | (c | c))
      exacts [h.coupon_eq (.inl c), h'.coupon_eq (.inl c), h.coupon_eq (.inr c),
        h'.coupon_eq (.inr c)]
    refine (Equiv.bijective_comp (Equiv.sumSumSumComm _ _ _ _).symm _).1 ⟨fun c c' e => ?_,
      fun d => ?_⟩
    · exact hc.injective_coupon.sumMap hc.bijective_arc.1
        ((hE c).symm.trans ((congrArg E.coupon e).trans (hE c')))
    · have hd := h.range_coupon.subset (mem_range_self d)
      obtain ⟨c, hc⟩ : E.coupon d ∈
          range (Sum.map (Sum.elim F.coupon F'.coupon) (Sum.elim F.arc F'.arc)) := by
        generalize E.coupon d = d at hd
        rcases d with c | r
        · obtain ⟨c, rfl⟩ := not_not.1 fun hc => hd ⟨c, hc, rfl⟩
          exact ⟨.inl c, rfl⟩
        · obtain ⟨r, rfl⟩ := hc.bijective_arc.2 r
          exact ⟨.inr r, rfl⟩
      exact ⟨c, E.injective_coupon ((hE c).trans hc)⟩
  range_union := by
    refine eq_univ_of_forall fun u => ?_
    rcases hc.range_union.superset (mem_univ (j u)) with ⟨v, hv⟩ | ⟨v, hv⟩
    exacts [.inl ⟨v, j.injective ((j.apply_symm_apply _).trans hv)⟩,
      .inr ⟨v, j.injective ((j.apply_symm_apply _).trans hv)⟩]
  mem_boundary v v' e := by
    obtain ⟨h₁, h₂, h₃⟩ := hc.mem_boundary v v' (j.symm.injective e)
    refine ⟨h₁, h₂, fun hb => h₃ ?_⟩
    rw [← j.preimage_boundary (by simp)] at hb
    exact j.apply_symm_apply (F.map v) ▸ hb
  goesOn := Meets.goesOn hj hm hm' h h'
  goesOn' := Meets.goesOn hj hm' hm h' h

end Meets

end Portion

end FurtherTheorems.GraphHQFT.UprightGraph

end
