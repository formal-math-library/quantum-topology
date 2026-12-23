/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.EdgePieces
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Returning
import Canon.Lemmas.Triangulation.OrdTriangle

/-!
# The edges of the strips

The posts of a stratum are the vertices behind and in front of its middle.  The strip at a place of
an arc on a coupon is a square with the posts of both as corners.  It has the middles of the coupon
and of the arc in common with other strips, and no other edges.

## Main definitions

* `FurtherTheory.GraphHQFT.StateSumPresentation.pole`: the edge through the middle of a stratum.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.prod_edge`: products over the faces of a plexus as
  products over the edges of the triangulation.
* `FurtherTheory.GraphHQFT.StateSumPresentation.eq_of_strips`: functions of the faces that are
  functions of the edges.
* `FurtherTheory.GraphHQFT.StateSumPresentation.mk_near`: between the two triangles of a strip there
  is one face on each side.
-/

open Set

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : StateSumPresentation P)

theorem pole_mem (a : P.graph.Stratum) : {Q.post a false, Q.post a true} ∈ Q.T.faces := by
  suffices h : ∃ s ∈ Q.T.faces, ∀ b, Q.post a b ∈ s by
    obtain ⟨s, hs, h⟩ := h
    exact Q.T.down_closed _ hs _ (Finset.insert_subset (h _) (Finset.singleton_subset_iff.2 (h _)))
      (Finset.insert_nonempty _ _)
  obtain r | c := a
  · obtain ⟨l, hl⟩ := Q.exists_tip_eq r true
    refine ⟨(Q.far l).1, (Q.far l).2.1, fun b => ?_⟩
    have h : ∀ i, (Q.far l).vertex i ∈ (Q.far l).1 := Finset.orderEmbOfFin_mem _ _
    rw [Q.far_vertex, hl] at h
    split_ifs at h <;> cases b
    exacts [h 1, h 2, h 0, h 1]
  · obtain ⟨h₁, h₂⟩ := Q.coupon_pos c (1 / 2, 1 / 2) (by norm_num [RibbonGraphB.unitSquare])
    generalize Q.T.toHomeomorph.symm _ = w at h₁ h₂
    obtain ⟨s, hs, hw⟩ := mem_iUnion₂.1 w.2
    refine ⟨s, hs, fun b => ?_⟩
    by_contra hb
    have := hw.2 _ hb
    cases b
    exacts [h₁.ne' this, h₂.ne' this]

/-- The edge through the middle of a stratum. -/
def pole (a : P.graph.Stratum) : Q.T.Simplex 1 :=
  ⟨_, Q.pole_mem a, Finset.card_pair fun h => by
    simpa using Q.post_injective (a₁ := (a, false)) (a₂ := (a, true)) h⟩

theorem pole_injective : Function.Injective Q.pole := fun a a' h => by
  have h' : Q.post a false ∈ (Q.pole a').1 := h ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.1 h' with h' | h'
  · exact congrArg Prod.fst (Q.post_injective (a₁ := (a, false)) (a₂ := (a', false)) h')
  · exact congrArg Prod.fst (Q.post_injective (a₁ := (a, false)) (a₂ := (a', true))
      (Finset.mem_singleton.1 h'))

variable {Q} (l : P.graph.Leg)

theorem near_face_one : (Q.near l).face 1 = Q.pole (.inr l.1) :=
  Subtype.ext <| by
    rw [TriangulationB.Simplex.coe_face_triangle, Q.near_vertex]
    split_ifs <;> rfl

theorem far_face_middle : (Q.far l).face (if Q.rises l then 0 else 2) = Q.pole (.inl l.tip.1) :=
  Subtype.ext <| by
    rw [TriangulationB.Simplex.coe_face_triangle, Q.far_vertex]
    split_ifs <;> rfl

theorem far_face_one : (Q.far l).face 1 = (Q.near l).face (if Q.rises l then 2 else 0) :=
  Subtype.ext <| by
    rw [TriangulationB.Simplex.coe_face_triangle, TriangulationB.Simplex.coe_face_triangle,
      Q.far_vertex, Q.near_vertex]
    split_ifs <;> rfl

variable (Q) in
/-- The edge joins the posts of the coupon and of the arc at a place. -/
def IsLink (e : Q.T.Simplex 1) (l : P.graph.Leg) : Prop :=
  ∃ b b', e.1 = {Q.post (.inr l.1) b, Q.post (.inl l.tip.1) b'}

variable {l}

theorem isLink_near {j : Fin 3} (hj : j ≠ 1) : Q.IsLink ((Q.near l).face j) l := by
  unfold IsLink
  rw [TriangulationB.Simplex.coe_face_triangle, Q.near_vertex]
  fin_cases j
  · split_ifs
    exacts [⟨true, true, Finset.pair_comm _ _⟩, ⟨true, false, Finset.pair_comm _ _⟩]
  · exact absurd rfl hj
  · split_ifs
    exacts [⟨false, true, rfl⟩, ⟨false, false, rfl⟩]

theorem isLink_far {j : Fin 3} (hj : j ≠ if Q.rises l then 0 else 2) :
    Q.IsLink ((Q.far l).face j) l := by
  unfold IsLink
  rw [TriangulationB.Simplex.coe_face_triangle, Q.far_vertex]
  split_ifs at hj ⊢ <;> fin_cases j
  exacts [absurd rfl hj, ⟨false, true, rfl⟩, ⟨false, false, rfl⟩,
    ⟨true, true, Finset.pair_comm _ _⟩, ⟨true, false, Finset.pair_comm _ _⟩, absurd rfl hj]

variable {e : Q.T.Simplex 1}

theorem IsLink.unique {l' : P.graph.Leg} (h : Q.IsLink e l) (h' : Q.IsLink e l') : l = l' := by
  obtain ⟨b, b', h⟩ := h
  obtain ⟨c, c', h'⟩ := h'
  have key : ∀ a d, Q.post a d ∈ e.1 → a = .inr l'.1 ∨ a = .inl l'.tip.1 := fun a d ha => by
    rw [h', Finset.mem_insert, Finset.mem_singleton] at ha
    exact ha.imp (fun h => congrArg Prod.fst (Q.post_injective (a₁ := (_, _)) (a₂ := (_, _)) h))
      fun h => congrArg Prod.fst (Q.post_injective (a₁ := (_, _)) (a₂ := (_, _)) h)
  exact Q.eq_of_coupon_eq (by simpa using key (.inr l.1) b (by simp [h]))
    (by simpa using key (.inl l.tip.1) b' (by simp [h]))

theorem not_isLink_pole (a : P.graph.Stratum) : ¬ Q.IsLink (Q.pole a) l := by
  rintro ⟨b, b', h⟩
  have key : ∀ a' d, Q.post a' d ∈ (Q.pole a).1 → a' = a := fun a' d ha => by
    rcases Finset.mem_insert.1 ha with h | h
    · exact congrArg Prod.fst (Q.post_injective (a₁ := (_, _)) (a₂ := (_, _)) h)
    · exact congrArg Prod.fst (Q.post_injective (a₁ := (_, _)) (a₂ := (_, _))
        (Finset.mem_singleton.1 h))
  have h₁ := key (.inr l.1) b (by simp [h])
  have h₂ := key (.inl l.tip.1) b' (by simp [h])
  exact Sum.inr_ne_inl (h₁.trans h₂.symm)

theorem near_injective : Function.Injective Q.near := fun l l' h =>
  (isLink_near (j := 0) (by decide)).unique (h ▸ isLink_near (l := l') (j := 0) (by decide))

theorem far_injective : Function.Injective Q.far := fun l l' h =>
  (isLink_far (j := 1) (by split_ifs <;> decide)).unique
    (h ▸ isLink_far (l := l') (j := 1) (by split_ifs <;> decide))

theorem near_ne_far (l l' : P.graph.Leg) : Q.near l ≠ Q.far l' := fun h =>
  not_isLink_pole (l := l') (.inr l.1) <| by
    rw [← near_face_one, h]
    exact isLink_far (by split_ifs <;> decide)

/-- A strip has one edge between its triangles. -/
theorem far_face_one_eq_iff : (Q.far l).face 1 = e ↔ e.1 ⊆ (Q.near l).1 ∧ e.1 ⊆ (Q.far l).1 := by
  have h : ∀ {e : Q.T.Simplex 1}, e.1 ⊆ (Q.near l).1 ∧ e.1 ⊆ (Q.far l).1 →
      e.1 = (Q.near l).1 ∩ (Q.far l).1 := fun {e} h =>
    Finset.eq_of_subset_of_card_le (Finset.subset_inter h.1 h.2) <| by
      rw [e.2.2]
      refine Nat.le_of_lt_succ ((Finset.card_lt_card ⟨Finset.inter_subset_left, fun h =>
        near_ne_far (Q := Q) l l (Subtype.ext ?_)⟩).trans_eq (Q.near l).2.2)
      exact Finset.eq_of_subset_of_card_le (h.trans Finset.inter_subset_right)
        ((Q.far l).2.2.trans (Q.near l).2.2.symm).le
  have h₁ : ((Q.far l).face 1).1 ⊆ (Q.near l).1 ∧ ((Q.far l).face 1).1 ⊆ (Q.far l).1 :=
    ⟨far_face_one (Q := Q) l ▸ Finset.erase_subset _ _, Finset.erase_subset _ _⟩
  exact ⟨fun h => h ▸ h₁, fun h' => Subtype.ext ((h h₁).trans (h h').symm)⟩

open Classical in
theorem natCard_cut (e : Q.T.Simplex 1) : Nat.card {t : Q.T.Simplex 2 // Q.IsCut t ∧ e.1 ⊆ t.1} =
    Finset.card {l | e.1 ⊆ (Q.near l).1} + Finset.card {l | e.1 ⊆ (Q.far l).1} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_sum,
    ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim
    (fun l : {l // e.1 ⊆ (Q.near l).1} => ⟨Q.near l, .inl ⟨l, rfl⟩, l.2⟩)
    fun l : {l // e.1 ⊆ (Q.far l).1} => ⟨Q.far l, .inr ⟨l, rfl⟩, l.2⟩) ⟨?_, ?_⟩)).symm
  · rintro (l | l) (l' | l') h
    · exact congrArg _ (Subtype.ext (near_injective (congrArg Subtype.val h)))
    · exact absurd (congrArg Subtype.val h) (near_ne_far _ _)
    · exact absurd (congrArg Subtype.val h).symm (near_ne_far _ _)
    · exact congrArg _ (Subtype.ext (far_injective (congrArg Subtype.val h)))
  · rintro ⟨_, ⟨l, rfl⟩ | ⟨l, rfl⟩, h⟩
    exacts [⟨.inl ⟨l, h⟩, rfl⟩, ⟨.inr ⟨l, h⟩, rfl⟩]

open Classical in
/-- **The number of pieces** of the faces of the skeleton. -/
theorem natCard_edge_add (hL : (Q.T.complex.toPreAbstractSimplicialComplex.link e.1).IsCircle) :
    Nat.card {r : Q.Face // Q.edge r = e} +
        Finset.card {c ∈ {c | ∃ l : P.graph.Leg, l.1 = c} | Q.pole (.inr c) = e} =
      1 + Finset.card {l | (Q.far l).face 1 = e} +
        Finset.card {l : P.graph.Leg | Q.pole (.inr l.1) = e} +
          Finset.card {r | Q.pole (.inl r) = e} := by
  rw [natCard_edge hL, natCard_cut]
  have hsub : ∀ {t : Q.T.Simplex 2}, e.1 ⊆ t.1 ↔ ∃ j, t.face j = e := fun {t} =>
    ⟨TriangulationB.Simplex.exists_face_eq, fun ⟨j, h⟩ => h ▸ Finset.erase_subset _ _⟩
  by_cases h : ∃ l, Q.IsLink e l
  · obtain ⟨l, hl⟩ := h
    have hpole : ∀ a, Q.pole a ≠ e := fun a h => not_isLink_pole a (h ▸ hl)
    have hnear : ∀ l', e.1 ⊆ (Q.near l').1 → l' = l := fun l' h => by
      obtain ⟨j, rfl⟩ := hsub.1 h
      exact (isLink_near fun h => hpole (.inr l'.1) (by rw [h, near_face_one])).unique hl
    have hfar : ∀ l', e.1 ⊆ (Q.far l').1 → l' = l := fun l' h => by
      obtain ⟨j, rfl⟩ := hsub.1 h
      exact (isLink_far fun h => hpole (.inl l'.tip.1) (by rw [h, far_face_middle])).unique hl
    have key : ∀ (p : P.graph.Leg → Prop) [DecidablePred p], (∀ l', p l' → l' = l) →
        Finset.card {l | p l} = if p l then 1 else 0 := fun p _ hp => by
      split_ifs with h
      · rw [Finset.card_eq_one]
        exact ⟨l, Finset.ext fun l' => by simpa using ⟨hp l', fun h' => h' ▸ h⟩⟩
      · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l' _ h' => h (hp l' h' ▸ h'))
    rw [key _ hnear, key _ hfar, key _ fun l' h => hnear l' (far_face_one_eq_iff.1 h).1]
    simp only [hpole, far_face_one_eq_iff, Finset.filter_false, Finset.card_empty]
    by_cases h₁ : e.1 ⊆ (Q.near l).1 <;> by_cases h₂ : e.1 ⊆ (Q.far l).1 <;> simp [h₁, h₂]
  · push Not at h
    have hnear : ∀ l, e.1 ⊆ (Q.near l).1 ↔ Q.pole (.inr l.1) = e := fun l => by
      rw [← near_face_one, hsub]
      refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨1, h⟩⟩
      obtain rfl : j = 1 := by
        by_contra h'
        exact h l (hj ▸ isLink_near h')
      exact hj
    have hfar : ∀ l, e.1 ⊆ (Q.far l).1 ↔ Q.pole (.inl l.tip.1) = e := fun l => by
      rw [← far_face_middle, hsub]
      refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨_, h⟩⟩
      rwa [← show j = _ from by_contra fun h' => h l (hj ▸ isLink_far h')]
    have hone : ∀ l, (Q.far l).face 1 ≠ e := fun l h' =>
      h l (h' ▸ isLink_far (by split_ifs <;> decide))
    simp only [hnear, hfar, hone, Finset.filter_false, Finset.card_empty]
    by_cases hr : ∃ r, Q.pole (.inl r) = e
    · obtain ⟨r, rfl⟩ := hr
      have hc : Finset.card {l : P.graph.Leg | l.tip.1 = r} = 2 := by
        obtain ⟨l, hl⟩ := Q.exists_tip_eq r true
        obtain ⟨l', hl'⟩ := Q.exists_tip_eq r false
        refine Finset.card_eq_two.2 ⟨l, l', fun h' => ?_, Finset.ext fun m => ?_⟩
        · rw [h', hl'] at hl
          simp at hl
        · simp only [Finset.mem_filter_univ, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hm => ?_, ?_⟩
          swap
          · rintro (rfl | rfl)
            exacts [congrArg Prod.fst hl, congrArg Prod.fst hl']
          obtain h₂ | h₂ := Bool.eq_false_or_eq_true m.tip.2
          · exact .inl (RibbonGraph.eq_of_tip_eq (hl ▸ Prod.ext hm h₂))
          · exact .inr (RibbonGraph.eq_of_tip_eq (hl' ▸ Prod.ext hm h₂))
      simp only [Q.pole_injective.eq_iff, reduceCtorEq, Sum.inl.injEq, hc, Finset.filter_false,
        Finset.card_empty, Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton]
      rfl
    · push Not at hr
      by_cases hc : ∃ l : P.graph.Leg, Q.pole (.inr l.1) = e
      · obtain ⟨l, rfl⟩ := hc
        have h₁ : Finset.card {c ∈ {c | ∃ l : P.graph.Leg, l.1 = c} |
            Q.pole (.inr c) = Q.pole (.inr l.1)} = 1 :=
          Finset.card_eq_one.2 ⟨l.1, Finset.ext fun c => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Q.pole_injective.eq_iff, Sum.inr.injEq]
            exact ⟨And.right, fun h => ⟨⟨l, h.symm⟩, h⟩⟩⟩
        have h₂ : 0 < Finset.card {m : P.graph.Leg | Q.pole (.inr m.1) = Q.pole (.inr l.1)} :=
          Finset.card_pos.2 ⟨l, by simp⟩
        rw [h₁]
        simp only [hr, Finset.filter_false, Finset.card_empty]
        omega
      · push Not at hc
        have h₁ : Finset.card {c ∈ {c | ∃ l : P.graph.Leg, l.1 = c} | Q.pole (.inr c) = e} = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c hc' h' => by
            obtain ⟨l, rfl⟩ := (Finset.mem_filter_univ _).1 hc'
            exact hc l h')
        simp only [hr, hc, h₁, Finset.filter_false, Finset.card_empty]
        rfl

open Classical in
/-- **A product over the faces** of a plexus as a product over the edges of the triangulation. -/
theorem prod_edge (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) {M : Type*}
    [CommMonoid M] (D : Q.T.Simplex 1 → M) :
    (∏ᶠ r, D (Q.edge r)) * ∏ c with ∃ l : P.graph.Leg, l.1 = c, D (Q.pole (.inr c)) =
      (∏ᶠ e, D e) * (∏ l, D ((Q.far l).face 1)) * (∏ l : P.graph.Leg, D (Q.pole (.inr l.1))) *
        ∏ r, D (Q.pole (.inl r)) := by
  have : Finite Q.Face := Quot.finite _
  have := Fintype.ofFinite Q.Face
  have := Fintype.ofFinite (Q.T.Simplex 1)
  have key : ∀ {ι : Type} (s : Finset ι) (p : ι → Q.T.Simplex 1),
      ∏ i ∈ s, D (p i) = ∏ e, D e ^ Finset.card {i ∈ s | p i = e} := fun s p => by
    simp only [← Finset.prod_fiberwise' s p D, Finset.prod_const]
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, key _ Q.edge,
    key _ fun c => Q.pole (.inr c), key _ fun l => (Q.far l).face 1,
    key _ fun l : P.graph.Leg => Q.pole (.inr l.1), key _ fun r => Q.pole (.inl r),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h := natCard_edge_add (hK.2.2.1 e.1 e.2.1 e.2.2)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  rw [← pow_add, h, pow_add, pow_add, pow_add, pow_one]

/-- A function of the faces that does not change at the middles of coupons and of arcs and between
the triangles of the strips is a function of the edges. -/
theorem eq_of_strips (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    {β : Type*} {f : Q.Face → β}
    (hf : ∀ l, f (Quot.mk _ ((Q.near l, true), 1)) = f (Quot.mk _ ((Q.near l, false), 1)) ∧
      f (Quot.mk _ ((Q.far l, true), 1)) = f (Quot.mk _ ((Q.far l, false), 1)) ∧
      f (Quot.mk _ ((Q.far l, true), if Q.rises l then 0 else 2)) =
        f (Quot.mk _ ((Q.far l, false), if Q.rises l then 0 else 2)))
    {r r' : Q.Face} (h : Q.edge r = Q.edge r') : f r = f r' := by
  set e := Q.edge r'
  have hcut : ∀ {t : Q.T.Simplex 2}, (∃ j, t.face j = e ∧
      f (Quot.mk _ ((t, true), j)) ≠ f (Quot.mk _ ((t, false), j))) →
      ∃ l, Q.IsLink e l ∧ (Q.near l = t ∨ Q.far l = t ∧ ¬ e.1 ⊆ (Q.near l).1) := by
    rintro t ⟨j, hj, hne⟩
    have ht : Q.IsCut t := by
      by_contra ht
      exact hne (congrArg f (Quot.sound ⟨rfl, .inl ⟨rfl, ht⟩⟩))
    obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := ht
    · exact ⟨l, hj ▸ isLink_near fun h => hne (h ▸ (hf l).1), .inl rfl⟩
    · refine ⟨l, hj ▸ isLink_far fun h => hne (h ▸ (hf l).2.2), .inr ⟨rfl, fun h => hne ?_⟩⟩
      have h1 := far_face_one_eq_iff.2 ⟨h, hj ▸ Finset.erase_subset _ _⟩
      rw [(Q.far l).face_injective (hj.trans h1.symm)]
      exact (hf l).2.1
  refine eq_of_edge_eq (hK.2.2.1 e.1 e.2.1 e.2.2) (fun t ht t' ht' => ?_) h rfl
  have hsub : e.1 ⊆ t.1 ∧ e.1 ⊆ t'.1 := by
    obtain ⟨j, hj, -⟩ := ht
    obtain ⟨j', hj', -⟩ := ht'
    exact ⟨hj ▸ Finset.erase_subset _ _, hj' ▸ Finset.erase_subset _ _⟩
  obtain ⟨l, hl, hlt⟩ := hcut ht
  obtain ⟨l', hl', hlt'⟩ := hcut ht'
  obtain rfl := hl.unique hl'
  obtain rfl | ⟨rfl, hn⟩ := hlt <;> obtain rfl | ⟨rfl, hn'⟩ := hlt'
  exacts [rfl, absurd hsub.1 hn', absurd hsub.2 hn, rfl]

/-- **Between the two triangles** of a strip there is one face on each side. -/
theorem mk_near (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (l : P.graph.Leg) (o : Bool) :
    (Quot.mk _ ((Q.near l, o), if Q.rises l then 2 else 0) : Q.Face) =
      Quot.mk _ ((Q.far l, o), 1) := by
  have hl : Q.IsLink ((Q.far l).face 1) l := isLink_far (by split_ifs <;> decide)
  refine mk_eq_mk_of_turn (hK.2.2.1 _ ((Q.far l).face 1).2.1 ((Q.far l).face 1).2.2)
    (near_ne_far l l) (far_face_one l).symm rfl (fun u hu hs => ?_) ?_
  · obtain ⟨j, hj⟩ := TriangulationB.Simplex.exists_face_eq hs
    rcases hu with ⟨l', rfl⟩ | ⟨l', rfl⟩
    · refine .inl (congrArg Q.near ((isLink_near fun h => ?_).unique (hj ▸ hl)))
      rw [← hj, h, near_face_one] at hl
      exact not_isLink_pole _ hl
    · refine .inr (congrArg Q.far ((isLink_far fun h => ?_).unique (hj ▸ hl)))
      rw [← hj, h, far_face_middle] at hl
      exact not_isLink_pole _ hl
  · unfold turn
    cases Q.rises l <;> cases o <;> simp

end FurtherTheory.GraphHQFT.StateSumPresentation
