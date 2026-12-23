/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Labels

/-!
# Arcs that return to their coupon

The strips of a ribbon graph meet only in the middles of its coupons and arcs.  So a graph with an
arc that returns to its coupon has no presentation by a plexus: the two strips of this arc would
have a common edge.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.strip_inter_strip_subset`: the intersection of two strips.
* `FurtherTheory.GraphHQFT.StateSumPresentation.eq_of_coupon_eq`: the two ends of an arc are at
  different coupons.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box portPlace)

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The middle of a stratum, thickened along the framing. -/
def post (e : Γ.Stratum) : Set W.W :=
  (fun z : ℝ => Γ.thick e (1 / 2, 1 / 2, z)) '' Icc (-1) 1

variable {Γ} {l l' : Γ.Leg}

/-- The middles of strata are disjoint. -/
theorem eq_of_thick_eq {e e' : Γ.Stratum} {z z' : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hz' : z' ∈ Icc (-1 : ℝ) 1) (h : Γ.thick e (1 / 2, 1 / 2, z) = Γ.thick e' (1 / 2, 1 / 2, z')) :
    e = e' ∧ z = z' := by
  have hb : ∀ {z : ℝ}, z ∈ Icc (-1 : ℝ) 1 → ((1 / 2 : ℝ), (1 / 2 : ℝ), z) ∈ box := fun hz =>
    ⟨by norm_num, by norm_num, hz⟩
  have hac : ∀ {r c} {z z' : ℝ}, z ∈ Icc (-1 : ℝ) 1 → z' ∈ Icc (-1 : ℝ) 1 →
      Γ.arc r (1 / 2, 1 / 2, z) ≠ Γ.coupon c (1 / 2, 1 / 2, z') := fun hz hz' h => by
    obtain ⟨e, -, -, he⟩ := Γ.arc_coupon _ _ _ (hb hz) _ (hb hz') h
    cases e <;> norm_num [level] at he
  have he : e = e' := by
    rcases e with r | c <;> rcases e' with r' | c'
    · by_contra hr
      exact (Γ.arc_disjoint r r' fun h => hr (congrArg _ h)).ne_of_mem (mem_image_of_mem _ (hb hz))
        (mem_image_of_mem _ (hb hz')) h
    · exact absurd h (hac hz hz')
    · exact absurd h.symm (hac hz' hz)
    · by_contra hr
      exact (Γ.coupon_disjoint c c' fun h => hr (congrArg _ h)).ne_of_mem
        (mem_image_of_mem _ (hb hz)) (mem_image_of_mem _ (hb hz')) h
  subst he
  exact ⟨rfl, congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (Γ.injOn_thick e (hb hz) (hb hz') h)⟩

/-- The place of an arc determines the arc. -/
theorem eq_of_portPlace_eq {n : ℕ} {i j : Fin n}
    (h : portPlace n i (1 / 2) = portPlace n j (1 / 2)) : i = j := by
  have hn : (4 * (n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    linarith
  unfold portPlace at h
  rw [div_left_inj' hn] at h
  have : (i : ℝ) = j := by linarith
  exact Fin.ext (by exact_mod_cast this)

/-- Different ways in a coupon meet only in its middle. -/
theorem Leg.eq_of_mem_way {c : Fin Γ.coupons} {a a' : Σ top, Fin (Γ.legs c top).length}
    (h : a ≠ a') {q : ℝ × ℝ} (hq : q ∈ Leg.way (Γ := Γ) ⟨c, a⟩)
    (hq' : q ∈ Leg.way (Γ := Γ) ⟨c, a'⟩) : q = (1 / 2, 1 / 2) := by
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨t', ht', e⟩ := hq'
  obtain ⟨top, i⟩ := a
  obtain ⟨top', j⟩ := a'
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add, Prod.mk.injEq,
    legPlace] at e ⊢
  obtain ⟨e₁, e₂⟩ := e
  suffices t = 0 by simp [this]
  by_contra ht0
  replace ht0 := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have htop : top = top' := by
    cases top <;> cases top' <;> simp only [level] at e₂ ⊢ <;> norm_num at e₂ ⊢ <;>
      linarith [ht'.1]
  subst htop
  have htt : t' = t := by
    cases top <;> simp only [level] at e₂ <;> norm_num at e₂ <;> linarith
  subst htt
  have h0 : t' * (2 - t') ≠ 0 := (mul_pos ht0 (by linarith [ht.2])).ne'
  refine h (congrArg _ (eq_of_portPlace_eq ?_))
  linarith [mul_left_cancel₀ h0 (add_right_cancel e₁)]

/-- The ways are in the unit square. -/
theorem Leg.way_subset (l : Γ.Leg) : l.way ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
  rintro _ ⟨t, ht, rfl⟩
  have h : ∀ {a s : ℝ}, a ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      AffineMap.lineMap (1 / 2) a s ∈ Icc (0 : ℝ) 1 := fun ha hs =>
    (convex_Icc (0 : ℝ) 1).lineMap_mem (by norm_num) ha hs
  exact ⟨h (portPlace_mem l.2.2 (by norm_num))
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩, h (level_mem _) ht⟩

/-- An end of an arc has one place. -/
theorem eq_of_tip_eq (h : l.tip = l'.tip) : l = l' := by
  obtain ⟨c, top, i⟩ := l
  obtain ⟨c', top', j⟩ := l'
  obtain ⟨rfl, rfl, h⟩ := Γ.leg_unique h
  obtain rfl : i = j := Fin.ext h
  rfl

/-- The strip of an arc meets the way to another arc nowhere. -/
theorem eq_of_coupon_eq_arc {q p : ℝ × ℝ × ℝ} (hq : (q.1, q.2.1) ∈ l.way)
    (hq' : q.2.2 ∈ Icc (-1 : ℝ) 1) (hp : p.1 = 1 / 2)
    (hp' : p.2.1 ∈ uIcc (level l'.tip.2) (1 / 2)) (hp'' : p.2.2 ∈ Icc (-1 : ℝ) 1)
    (h : Γ.coupon l.1 q = Γ.arc l'.tip.1 p) : l = l' := by
  have hqb : q ∈ box := ⟨(l.way_subset hq).1, (l.way_subset hq).2, hq'⟩
  have hpt : p.2.1 ∈ Icc (0 : ℝ) 1 :=
    uIcc_subset_Icc (level_mem _) (by norm_num) hp'
  have hpb : p ∈ box := ⟨hp ▸ (by norm_num), hpt, hp''⟩
  obtain ⟨e, top, he, hpe⟩ := Γ.arc_coupon _ _ p hpb q hqb h.symm
  have hee : e = l'.tip.2 := by
    rw [hpe] at hp'
    generalize l'.tip.2 = e' at hp'
    cases e <;> cases e' <;> simp only [level] at hp' ⊢ <;> rw [mem_uIcc] at hp' <;>
      norm_num at hp'
  obtain ⟨i, hi⟩ := List.get_of_mem he
  obtain ⟨c, top₀, i₀⟩ := l
  have hl : (⟨c, top, i⟩ : Γ.Leg) = l' := eq_of_tip_eq (hi.trans (Prod.ext rfl hee))
  subst hl
  have h' := Γ.arc_level c top i (s := 1 / 2) (by norm_num) hp''
  have hj := joint_mem i ((Γ.legs c top).get i).2 top (s := 1 / 2) (by norm_num) hp''
  have hpp : p = (1 / 2, level ((Γ.legs c top).get i).2, p.2.2) :=
    Prod.ext hp (Prod.ext (hpe.trans (congrArg level hee)) rfl)
  have hq₂ := Γ.injOn_thick (.inr c) hqb hj (h.trans ((congrArg _ hpp).trans h'))
  have hq₃ : (q.1, q.2.1) = (portPlace (Γ.legs c top).length i (1 / 2), level top) := by
    rw [hq₂, joint]
    split_ifs <;> norm_num
  rw [hq₃] at hq
  by_contra hne
  have h1 : (portPlace (Γ.legs c top).length i (1 / 2), level top) ∈ Leg.way (Γ := Γ) ⟨c, top, i⟩ :=
    ⟨1, by norm_num, by norm_num [legPlace]⟩
  have h2 := congrArg Prod.snd (Leg.eq_of_mem_way (fun ha => hne (congrArg _ ha)) hq h1)
  cases top <;> norm_num [level] at h2

/-- **Two strips** meet only in the middles of coupons and arcs. -/
theorem strip_inter_strip_subset (h : l ≠ l') : l.strip ∩ l'.strip ⊆ ⋃ e, Γ.post e := by
  rintro _ ⟨⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩, ⟨q', hq', e⟩ | ⟨p', hp', e⟩⟩
  · have hqb : q ∈ box := ⟨(l.way_subset hq.1).1, (l.way_subset hq.1).2, hq.2⟩
    have hqb' : q' ∈ box := ⟨(l'.way_subset hq'.1).1, (l'.way_subset hq'.1).2, hq'.2⟩
    obtain ⟨c, a⟩ := l
    obtain ⟨c', a'⟩ := l'
    obtain rfl : c = c' := by
      by_contra hc
      exact (Γ.coupon_disjoint _ _ hc).ne_of_mem (mem_image_of_mem _ hqb) (mem_image_of_mem _ hqb')
        e.symm
    obtain rfl := Γ.injOn_thick (.inr c) hqb' hqb e
    have := Leg.eq_of_mem_way (fun ha => h (congrArg _ ha)) hq.1 hq'.1
    rw [Prod.mk.injEq] at this
    exact mem_iUnion.2 ⟨.inr c, q'.2.2, hq.2,
      congrArg (Γ.coupon c) (Prod.ext this.1.symm (Prod.ext this.2.symm rfl))⟩
  · exact absurd (eq_of_coupon_eq_arc hq.1 hq.2 hp'.1 hp'.2.1 hp'.2.2 e.symm) h
  · exact absurd (eq_of_coupon_eq_arc hq'.1 hq'.2 hp.1 hp.2.1 hp.2.2 e).symm h
  · have hb : ∀ {p : ℝ × ℝ × ℝ} {l : Γ.Leg}, p.1 = 1 / 2 ∧ p.2.1 ∈ uIcc (level l.tip.2) (1 / 2) ∧
        p.2.2 ∈ Icc (-1 : ℝ) 1 → p ∈ box := fun {p l} hp =>
      ⟨hp.1 ▸ (by norm_num), uIcc_subset_Icc (level_mem _) (by norm_num) hp.2.1, hp.2.2⟩
    have hr : l.tip.1 = l'.tip.1 := by
      by_contra hr
      exact (Γ.arc_disjoint _ _ hr).ne_of_mem (mem_image_of_mem _ (hb hp))
        (mem_image_of_mem _ (hb hp')) e.symm
    rw [hr] at e
    obtain rfl := Γ.injOn_thick (.inl _) (hb hp') (hb hp) e
    have ht : l.tip.2 ≠ l'.tip.2 := fun ht => h (eq_of_tip_eq (Prod.ext hr ht))
    have h2 : p'.2.1 = 1 / 2 := by
      have h₁ := hp.2.1
      have h₂ := hp'.2.1
      rw [Bool.eq_not_iff.2 ht, mem_uIcc] at h₁
      rw [mem_uIcc] at h₂
      generalize l'.tip.2 = b at h₁ h₂
      cases b <;> simp only [level, Bool.not_false, Bool.not_true, if_true, if_false,
          Bool.false_eq_true] at h₁ h₂ <;>
        rcases h₁ with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;> rcases h₂ with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;> linarith
    exact mem_iUnion.2 ⟨.inl l.tip.1, p'.2.2, hp.2.2,
      congrArg (Γ.arc l.tip.1) (Prod.ext hp.1.symm (Prod.ext h2.symm rfl))⟩

end RibbonGraph

namespace StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : StateSumPresentation P)

/-- The vertices behind and in front of a stratum. -/
def post (e : P.graph.Stratum) (b : Bool) : Fin Q.T.numVertices :=
  if b then Q.front e else Q.back e

theorem vertex_post (e : P.graph.Stratum) (b : Bool) :
    Q.T.vertex (Q.post e b) = P.graph.thick e (1 / 2, 1 / 2, if b then 1 else -1) := by
  cases b
  exacts [Q.vertex_back e, Q.vertex_front e]

/-- The vertices behind and in front of the strata are different. -/
theorem post_injective : Function.Injective fun a : P.graph.Stratum × Bool => Q.post a.1 a.2 := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  replace h := congrArg Q.T.vertex h
  simp only [vertex_post] at h
  obtain ⟨rfl, hz⟩ := RibbonGraph.eq_of_thick_eq (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num) h
  cases b <;> cases b' <;> first | rfl | norm_num at hz

/-- A strip contains the edge of the triangulation in front of it. -/
theorem exists_front_subset (l : P.graph.Leg) : ∃ t : Q.T.Simplex 2,
    {Q.front (.inr l.1), Q.front (.inl l.tip.1)} ⊆ t.1 ∧ Q.T.simplex t.1 ⊆ l.strip := by
  have hn := Q.near_vertex l
  have hf := Q.far_vertex l
  rw [Q.strip_eq l]
  have hmem : ∀ (t : Q.T.Simplex 2) i, t.vertex i ∈ t.1 := fun t => Finset.orderEmbOfFin_mem _ _
  split_ifs at hn hf
  · refine ⟨Q.near l, ?_, subset_union_left⟩
    have h₁ := hmem (Q.near l) 1
    have h₂ := hmem (Q.near l) 2
    rw [hn] at h₁ h₂
    exact Finset.insert_subset h₂ (Finset.singleton_subset_iff.2 h₁)
  · refine ⟨Q.far l, ?_, subset_union_right⟩
    have h₁ := hmem (Q.far l) 1
    have h₂ := hmem (Q.far l) 2
    rw [hf] at h₁ h₂
    exact Finset.insert_subset h₂ (Finset.singleton_subset_iff.2 h₁)

include Q in
/-- **No arc returns to its coupon.** -/
theorem eq_of_coupon_eq {l l' : P.graph.Leg} (hc : l.1 = l'.1) (hr : l.tip.1 = l'.tip.1) :
    l = l' := by
  by_contra h
  obtain ⟨t, ht, hs⟩ := Q.exists_front_subset l
  obtain ⟨t', ht', hs'⟩ := Q.exists_front_subset l'
  rw [← hc, ← hr] at ht'
  have hne : Q.front (.inr l.1) ≠ Q.front (.inl l.tip.1) := fun h => by
    have := Q.post_injective (a₁ := (.inr l.1, true)) (a₂ := (.inl l.tip.1, true)) h
    simp at this
  let e : Q.T.Simplex 1 := ⟨{Q.front (.inr l.1), Q.front (.inl l.tip.1)},
    Q.T.down_closed _ t.2.1 _ ht (Finset.insert_nonempty _ _), Finset.card_pair hne⟩
  have hsub : ∀ (t : Q.T.Simplex 2), e.1 ⊆ t.1 → range e.toSingular ⊆ Q.T.simplex t.1 := by
    rintro t ht _ ⟨y, rfl⟩
    exact ⟨_, AbstractSimplicialComplex.map_mem_closedFace e.vertex
      (fun j => ht (Finset.orderEmbOfFin_mem _ _ j)) y, rfl⟩
  have : T2Space P.space.W := Q.T.toHomeomorph.t2Space
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  have hclosed : ∀ a, IsClosed (P.graph.post a) := fun a =>
    (isCompact_Icc.image_of_continuousOn ((P.graph.continuousOn_thick a).comp (by fun_prop)
      fun z hz => ⟨by norm_num, by norm_num, hz⟩)).isClosed
  have hmem : ∀ a, Q.front a ∈ e.1 → Q.T.vertex (Q.front a) ∈ range e.toSingular := fun a ha => by
    obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_vertex_eq ha
    exact ⟨_, (e.toSingular_vertex i).trans (congrArg _ hi)⟩
  have hself : ∀ a, Q.T.vertex (Q.front a) ∈ P.graph.post a := fun a =>
    ⟨1, by norm_num, (Q.vertex_front a).symm⟩
  let a : P.graph.Stratum := .inr l.1
  have hcover : range e.toSingular ⊆ P.graph.post a ∪ ⋃ b ∈ {b | b ≠ a}, P.graph.post b :=
    fun w hw => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 (RibbonGraph.strip_inter_strip_subset h
        ⟨hs (hsub t ht hw), hs' (hsub t' ht' hw)⟩)
      by_cases hba : b = a
      · exact .inl (hba ▸ hb)
      · exact .inr (mem_biUnion hba hb)
  obtain ⟨w, -, ⟨z, hz, rfl⟩, hw⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range e.toSingular.continuous) _ _ (hclosed a)
    ((toFinite _).isClosed_biUnion fun b _ => hclosed b) hcover
    ⟨_, hmem a (Finset.mem_insert_self _ _), hself a⟩
    ⟨_, hmem (.inl l.tip.1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
      mem_biUnion (by simp [a]) (hself _)⟩
  obtain ⟨b, hb, z', hz', hw⟩ := mem_iUnion₂.1 hw
  exact hb (RibbonGraph.eq_of_thick_eq hz' hz hw).1

end StateSumPresentation

end FurtherTheory.GraphHQFT
