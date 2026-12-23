/-
The thin facets of a coloured foam at a vertex.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleLocal
import Canon.Lemmas.LinkPoly.FoamEvaluation.LinkTransport
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThinFacets

/-!
# Thin facets at a vertex

At a vertex of a closed foam with a colouring by three pigments the triangles of thickness one and
two are connected through their sides, which passes to parts of the foam.  At a vertex off the
boundary at most one of the bindings of thicknesses `1`, `1`, `2` starts and at most one ends.

## Main results

* `GlFoam.Foam.thinConnectedAt_of_isClosed`: the first law.
* `GlFoam.Foam.IsThinBinding.eq_of_dartPoint_eq`: the second law.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation Colouring

variable {α : Type} [DecidableEq α]

/-- Two corners at one vertex are adjacent when their triangles have another vertex in common. -/
theorem cornerAdj_iff {T V : Type*} {p : T → Fin 3 → V} {a b : T × Fin 3} : CornerAdj p a b ↔
    p a.1 a.2 = p b.1 b.2 ∧ ∃ i j, i ≠ a.2 ∧ j ≠ b.2 ∧ p a.1 i = p b.1 j := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro (h | h | h | h) <;> exact ⟨_, _, by simp, by simp, h⟩
  · rintro ⟨i, j, hi, hj, h⟩
    rcases (by omega : i = a.2 + 1 ∨ i = a.2 + 2) with rfl | rfl <;>
      rcases (by omega : j = b.2 + 1 ∨ j = b.2 + 2) with rfl | rfl <;> simp [h]

namespace Foam

variable {F : Foam α}

/-- The triangles of thickness one and two at the vertex `v` are connected through their sides
there. -/
def ThinConnectedAt (F : Foam α) (v : α) : Prop :=
  ∀ a b : {t // F.thinSign t ≠ 0} × Fin 3, F.vertex a.1 a.2 = v → F.vertex b.1 b.2 = v →
    Relation.EqvGen (CornerAdj fun t : {t // F.thinSign t ≠ 0} => F.vertex t) a b

/-- The thick side of a binding of thicknesses `1`, `1`, `2`. -/
def IsThinBinding (F : Foam α) (s : F.Side) : Prop :=
  IsThick F.vertex F.prev s ∧ F.thinSign s.1 = -1 ∧ F.thinSign (F.prev s).1 = 1 ∧
    F.thinSign (F.prev (F.prev s)).1 = 1

/-- A triangle of thickness one or two carries some of the three pigments and not all. -/
theorem thinSign_ne_zero_iff (c : Colouring 3 F) (t : Fin F.numTriangles) :
    F.thinSign t ≠ 0 ↔ c.pigments t ≠ ∅ ∧ c.pigments t ≠ Finset.univ := by
  have hc : (c.pigments t).card = F.thickness (F.facet t) := c.2.1 _
  have key : ∀ A : Finset (Fin 3), (A ≠ ∅ ∧ A ≠ Finset.univ) ↔ A.card = 1 ∨ A.card = 2 := by decide
  rw [key, hc, thinSign]
  split_ifs <;> simp_all

/-- In a closed foam coloured by three pigments the thin triangles at a vertex are connected. -/
theorem thinConnectedAt_of_isClosed (hF : F.IsClosed) (c : Colouring 3 F) (v : α) :
    F.ThinConnectedAt v := by
  intro a b ha hb
  have key : ∀ A B : Finset (Fin 3), (A ≠ ∅ ∧ A ≠ Finset.univ) → (B ≠ ∅ ∧ B ≠ Finset.univ) →
      ∃ p q, ¬ (p ∈ A ↔ q ∈ A) ∧ ¬ (p ∈ B ↔ q ∈ B) := by decide
  obtain ⟨p, q, hpa, hpb⟩ := key _ _ ((thinSign_ne_zero_iff c _).1 a.1.2)
    ((thinSign_ne_zero_iff c _).1 b.1.2)
  let w : Fin F.numTriangles → ℤ := fun t => c.indicator p t - c.indicator q t
  have hw : ∀ t, w t ≠ 0 ↔ ¬ (p ∈ c.pigments t ↔ q ∈ c.pigments t) := by
    intro t
    by_cases h1 : p ∈ c.pigments t <;> by_cases h2 : q ∈ c.pigments t <;>
      simp [w, indicator, h1, h2]
  have hthin : ∀ t, w t ≠ 0 → F.thinSign t ≠ 0 := by
    intro t ht
    rw [hw] at ht
    refine (thinSign_ne_zero_iff c t).2 ⟨fun h => ht ?_, fun h => ht ?_⟩ <;> simp [h]
  let f : {t // w t ≠ 0} × Fin 3 → {t // F.thinSign t ≠ 0} × Fin 3 :=
    fun x => (⟨x.1.1, hthin _ x.1.2⟩, if 0 < w x.1.1 then x.2 else -x.2)
  let g : ∀ x : {t // F.thinSign t ≠ 0} × Fin 3, w x.1 ≠ 0 → {t // w t ≠ 0} × Fin 3 :=
    fun x hx => (⟨x.1, hx⟩, if 0 < w x.1 then x.2 else -x.2)
  have hfg : ∀ x hx, f (g x hx) = x := by
    rintro ⟨⟨t, ht⟩, k⟩ hx
    refine Prod.ext rfl ?_
    show (if 0 < w t then (if 0 < w t then k else -k) else -(if 0 < w t then k else -k)) = k
    split_ifs <;> simp
  have hf : ∀ x y, CornerAdj (IsUnitCycle.orientedVertex F w) x y →
      CornerAdj (fun t : {t // F.thinSign t ≠ 0} => F.vertex t) (f x) (f y) := by
    intro x y h
    rw [cornerAdj_iff] at h ⊢
    obtain ⟨h1, i, j, hi, hj, h2⟩ := h
    refine ⟨h1, if 0 < w x.1.1 then i else -i, if 0 < w y.1.1 then j else -j, ?_, ?_, h2⟩
    · show (if 0 < w x.1.1 then i else -i) ≠ if 0 < w x.1.1 then x.2 else -x.2
      split_ifs <;> simpa
    · show (if 0 < w y.1.1 then j else -j) ≠ if 0 < w y.1.1 then y.2 else -y.2
      split_ifs <;> simpa
  have hab := IsUnitCycle.link_connected hF (c.isUnitCycle_sub p q) (g a ((hw _).2 hpa))
    (g b ((hw _).2 hpb)) ?_
  · have hmap : ∀ {x y}, Relation.EqvGen (CornerAdj (IsUnitCycle.orientedVertex F w)) x y →
        Relation.EqvGen (CornerAdj fun t : {t // F.thinSign t ≠ 0} => F.vertex t) (f x) (f y) := by
      intro x y h
      induction h with
      | rel x y h => exact .rel _ _ (hf x y h)
      | refl x => exact .refl _
      | symm x y _ ih => exact ih.symm _ _
      | trans x y z _ _ h1 h2 => exact h1.trans _ _ _ h2
    rw [← hfg a ((hw _).2 hpa), ← hfg b ((hw _).2 hpb)]
    exact hmap hab
  · have hg : ∀ x hx, IsUnitCycle.orientedVertex F w (g x hx).1 (g x hx).2 = F.vertex x.1 x.2 :=
      fun x hx => congrArg (fun y : {t // F.thinSign t ≠ 0} × Fin 3 => F.vertex y.1 y.2) (hfg x hx)
    exact (hg a _).trans (ha.trans (hb.symm.trans (hg b _).symm))

/-- A binding is a branch point of the links of its ends. -/
theorem mem_branchPoints_of_isBinding {d : F.Dart} (hd : IsBinding F.vertex d.1)
    {z : neighbours F.vertex (dartPoint F.vertex d)} (hz : (z : α) = dartNode d) :
    z ∈ branchPoints (linkGraph F.vertex (dartPoint F.vertex d)) := by
  classical
  obtain ⟨s, ⟨hs, he⟩, -⟩ := existsUnique_thick hd
  obtain ⟨b, hb⟩ : ∃ b, dartPoint F.vertex (s, b) = dartPoint F.vertex d := by
    have hm : dartPoint F.vertex d ∈ edge F.vertex s := by
      rw [he, edge_eq]
      exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 hm with h1 | h1
    · exact ⟨true, h1.symm⟩
    · exact ⟨false, h1.symm⟩
  have hn : dartNode (s, b) = dartNode d := by
    have := edge_eq (s, b)
    rw [hb, he, edge_eq] at this
    exact ((Sym2.congr_right).1 this).symm
  have himg : Subtype.val '' (linkGraph F.vertex (dartPoint F.vertex d)).neighborSet z =
      ((dartsWith (s, b)).image fun e => dartNode (otherCorner e) : Finset α) := by
    ext w
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_dartsWith, hb, hn]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨e, h1, h2, h3⟩ := exists_dart_of_adj hy
      exact ⟨e, ⟨h1, h2.trans hz⟩, h3⟩
    · rintro ⟨e, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨dartNode (otherCorner e), ?_⟩, ⟨fun h => dartNode_otherCorner_ne e ?_, e.1.1,
        ?_, ?_, ?_⟩, rfl⟩
      · rw [← h1, ← dartPoint_otherCorner e]
        exact dartNode_mem_neighbours _
      · exact (congrArg Subtype.val h).symm.trans (hz.trans h2.symm)
      · rw [← h1]; exact (dartPoint_mem e).1
      · rw [hz, ← h2]; exact (dartPoint_mem e).2
      · show dartNode (otherCorner e) ∈ _
        rw [← otherCorner_fst]; exact (dartPoint_mem (otherCorner e)).2
  rw [branchPoints, Set.mem_ofPred_eq, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    himg, Set.ncard_coe_finset, Finset.card_image_of_injOn, dartsWith_of_thick hs]
  · obtain ⟨h1, h2, h3, -⟩ := sidesAlong_of_binding hs.1
    rw [Finset.card_insert_of_notMem (by simp [h1.symm, h2.symm]),
      Finset.card_insert_of_notMem (by simp [h3.symm]), Finset.card_singleton]
  · intro e he e' he' h
    obtain ⟨h1, h2⟩ := mem_dartsWith.1 (Finset.mem_coe.1 he)
    obtain ⟨h1', h2'⟩ := mem_dartsWith.1 (Finset.mem_coe.1 he')
    exact dart_eq_of_nodes (h1.trans h1'.symm) (h2.trans h2'.symm) h

/-- Two bindings at a vertex off the boundary are one when at all their sides there a weight of
the facets, taken with the direction of the side, has the same value: two branch points of the link
that are joined through no further one look opposite ways. -/
theorem eq_of_dartSign_eq {u : Fin F.numTriangles → ℤ}
    (hu : ∀ s s' : F.Side, Triangulation.IsRegular F.vertex s →
      edge F.vertex s' = edge F.vertex s → u s'.1 = u s.1)
    {s s' : F.Side} {b : Bool} {τ : ℤ} (hτ : τ ≠ 0) (hs : IsThick F.vertex F.prev s)
    (hs' : IsThick F.vertex F.prev s')
    (hb : ∀ x, dartPoint F.vertex (s, b) ∈ edge F.vertex x → ¬ IsBoundary F.vertex x)
    (h1 : ∀ d ∈ dartsWith (s, b), dartSign d * u d.1.1 = τ)
    (h2 : ∀ d ∈ dartsWith (s', b), dartSign d * u d.1.1 = τ)
    (h : dartPoint F.vertex (s, b) = dartPoint F.vertex (s', b)) : s = s' := by
  classical
  by_contra hne
  let v := dartPoint F.vertex (s, b)
  let g : F.Dart → ℤ := fun d => dartSign d * u d.1.1
  let z : neighbours F.vertex v := ⟨dartNode (s, b), dartNode_mem_neighbours _⟩
  let z' : neighbours F.vertex v :=
    ⟨dartNode (s', b), by rw [show v = _ from h]; exact dartNode_mem_neighbours _⟩
  have hzz : z ≠ z' := by
    intro hz
    have he : edge F.vertex s' = edge F.vertex s := by
      have e1 := edge_eq (s, b)
      have e2 := edge_eq (s', b)
      rw [← h, ← show dartNode (s, b) = dartNode (s', b) from congrArg Subtype.val hz] at e2
      exact e2.trans e1.symm
    obtain ⟨x, -, hx⟩ := existsUnique_thick hs.1
    exact hne ((hx s ⟨hs, rfl⟩).trans (hx s' ⟨hs', he⟩).symm)
  have hbr : ∀ (d : F.Dart), dartPoint F.vertex d = v → ∀ y : neighbours F.vertex v,
      (y : α) = dartNode d → IsBinding F.vertex d.1 →
      y ∈ branchPoints (linkGraph F.vertex v) := by
    intro d hd
    rw [← hd]
    intro y hy hb
    exact mem_branchPoints_of_isBinding hb hy
  have hjoin : IsInteriorLink (linkGraph F.vertex v) := by
    refine (F.link v ?_).resolve_right fun hB => ?_
    · obtain ⟨k, hk⟩ := (dartPoint_mem (F := F) (s, b)).1
      exact Finset.mem_image.2 ⟨(s.1, k), Finset.mem_univ _, hk⟩
    · have : Finite (neighbours F.vertex v) :=
        ((Set.finite_range fun e : F.Dart => dartNode e).subset fun y hy =>
          (exists_dart_of_neighbour ⟨y, hy⟩).imp fun _ => And.right).to_subtype
      exact hzz ((Set.ncard_le_one (Set.toFinite _)).1 hB.2.2.2 z (hbr (s, b) rfl z rfl hs.1) z'
        (hbr (s', b) h.symm z' rfl hs'.1))
  obtain ⟨-, -, -, -, hjoin⟩ := hjoin
  obtain ⟨p₀, hp₀⟩ := hjoin z (hbr (s, b) rfl z rfl hs.1) z'
    (hbr (s', b) h.symm z' rfl hs'.1) hzz
  have key : ∀ {y w : neighbours F.vertex v} (p : (linkGraph F.vertex v).Walk y w),
      p.IsPath → y ≠ w →
      (∀ x ∈ p.support, x ≠ y → x ∈ branchPoints (linkGraph F.vertex v) → x = w) →
      (∀ d : F.Dart, dartPoint F.vertex d = v → dartNode d = y →
        (∃ x ∈ p.support, x ≠ y ∧ (x : α) = dartNode (otherCorner d)) → g d = τ) →
      ∃ d : F.Dart, dartPoint F.vertex d = v ∧ dartNode d = w ∧ g d = -τ := by
    intro y w p
    induction p with
    | nil => intro _ h; exact absurd rfl h
    | @cons y x w hadj q ih =>
      intro hpath hyw hclean hg
      obtain ⟨d, hdv, hdy, hdx⟩ := exists_dart_of_adj hadj
      obtain ⟨hq, hyq⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hpath
      have hxy : x ≠ y := hadj.ne'
      have hd1 : g d = τ := hg d hdv hdy ⟨x, by simp, hxy, hdx.symm⟩
      have hd2 : g (otherCorner d) = -τ := by
        rw [← hd1]
        show dartSign (otherCorner d) * u (otherCorner d).1.1 = -(dartSign d * u d.1.1)
        rw [otherCorner_fst, dartSign, dartSign, otherCorner_snd]
        cases d.2 <;> simp
      have hov : dartPoint F.vertex (otherCorner d) = v := by rw [dartPoint_otherCorner, hdv]
      by_cases hxw : x = w
      · exact ⟨_, hov, hxw ▸ hdx, hd2⟩
      refine ih hq hxw (fun x' hx' _ hb => hclean x' (by simp [hx'])
        (fun e => hyq (e ▸ hx')) hb) fun e hev hex hthird => ?_
      have hreg : Triangulation.IsRegular F.vertex (otherCorner d).1 := by
        have h₁ := hb (otherCorner d).1 (by rw [edge_eq, hov]; exact Sym2.mem_mk_left _ _)
        have h₂ : ¬ IsBinding F.vertex (otherCorner d).1 := fun hb =>
          hxw (hclean x (by simp) hxy (hbr _ hov x hdx.symm hb))
        have h₃ := Finset.card_pos.2 ⟨_, mem_sidesAlong_self (otherCorner d).1⟩
        have h₄ := F.sides_le (otherCorner d).1
        unfold IsBoundary at h₁
        unfold IsBinding at h₂
        unfold Triangulation.IsRegular
        omega
      obtain ⟨d', hd'ne, hd'b, heq⟩ := dartsWith_of_regular hreg
      have hm : e ∈ dartsWith (otherCorner d) :=
        mem_dartsWith.2 ⟨hev.trans hov.symm, hex.trans hdx.symm⟩
      rw [heq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · obtain ⟨x', hx', -, hx'n⟩ := hthird
        rw [otherCorner_otherCorner, hdy] at hx'n
        exact absurd ((Subtype.ext hx'n : x' = y) ▸ hx') hyq
      · have hd'm : e ∈ dartsWith (otherCorner d) := by rw [heq]; simp
        have : g e = -g (otherCorner d) := by
          simp only [g, dartSign, hd'b, hu _ _ hreg (mem_dartsWith_iff.1 hd'm).1]
          cases (otherCorner d).2 <;> simp
        rw [this, hd2, neg_neg]
  obtain ⟨d, hdv, hdz, hdg⟩ := key p₀.bypass p₀.bypass_isPath hzz
    (fun x hx hxy hb => (hp₀ x (p₀.support_bypass_subset_support hx) hb).resolve_left hxy)
    (fun d hdv hdy _ => h1 d (mem_dartsWith.2 ⟨hdv, hdy⟩))
  have := h2 d (mem_dartsWith.2 ⟨hdv.trans h, hdz⟩)
  have hdg : dartSign d * u d.1.1 = -τ := hdg
  omega

/-- At most one binding of thicknesses `1`, `1`, `2` comes into a vertex off the boundary, and at
most one leaves it. -/
theorem IsThinBinding.eq_of_dartPoint_eq {s s' : F.Side} (hs : F.IsThinBinding s)
    (hs' : F.IsThinBinding s') {b : Bool}
    (hF : ∀ x, dartPoint F.vertex (s, b) ∈ edge F.vertex x → ¬ IsBoundary F.vertex x)
    (h : dartPoint F.vertex (s, b) = dartPoint F.vertex (s', b)) : s = s' := by
  have key : ∀ x, F.IsThinBinding x → ∀ d ∈ dartsWith (x, b),
      dartSign d * F.thinSign d.1.1 = if b then -1 else 1 := by
    rintro x ⟨hx, h0, h1, h2⟩ d hd
    rw [dartsWith_of_thick hx] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> cases b <;> simp [dartSign, h0, h1, h2]
  exact eq_of_dartSign_eq (fun _ _ hr he => thinSign_of_regular hr he)
    (by cases b <;> simp) hs.1 hs'.1 hF (key s hs) (key s' hs') h

/-- The thin triangles at a vertex of a part of a foam are connected when they are so in the foam
and all triangles there belong to the part. -/
theorem ThinConnectedAt.of_transport {β : Type} [DecidableEq β] {H : Foam β}
    {ι : Fin F.numTriangles → Fin H.numTriangles} {φ : α → β}
    (h : IsTransport F.vertex F.prev H.vertex H.prev ι φ)
    (hι : ∀ t, H.thinSign (ι t) = F.thinSign t) {v : α} (hfull : IsFull H.vertex ι φ v)
    (hH : H.ThinConnectedAt (φ v)) : F.ThinConnectedAt v := by
  intro a b ha hb
  let f : {t // F.thinSign t ≠ 0} × Fin 3 → {t // H.thinSign t ≠ 0} × Fin 3 :=
    fun x => (⟨ι x.1, (hι x.1).symm ▸ x.1.2⟩, x.2)
  have hf : ∀ x y, f x = f y → x = y := fun x y e => by
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at e
    exact Prod.ext (Subtype.ext (h.inj_index e.1)) e.2
  have hsurj : ∀ y : {t // H.thinSign t ≠ 0} × Fin 3, H.vertex y.1 y.2 = φ v → ∃ x, f x = y := by
    rintro ⟨⟨t, ht⟩, k⟩ hy
    obtain ⟨t, rfl⟩ := hfull t ⟨k, hy⟩
    exact ⟨(⟨t, hι t ▸ ht⟩, k), rfl⟩
  have hpoint : ∀ {x y}, Relation.EqvGen
      (CornerAdj fun t : {t // H.thinSign t ≠ 0} => H.vertex t) x y →
      H.vertex x.1 x.2 = H.vertex y.1 y.2 := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact h.1
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  have key : ∀ {x y}, Relation.EqvGen
      (CornerAdj fun t : {t // H.thinSign t ≠ 0} => H.vertex t) x y → ∀ a b, f a = x → f b = y →
      F.vertex a.1 a.2 = v →
      Relation.EqvGen (CornerAdj fun t : {t // F.thinSign t ≠ 0} => F.vertex t) a b := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rintro a b rfl rfl -
      rw [cornerAdj_iff] at hxy
      obtain ⟨h1, i, j, hi, hj, h2⟩ := hxy
      refine .rel _ _ (cornerAdj_iff.2 ⟨h.inj_point ?_, i, j, hi, hj, h.inj_point ?_⟩)
      · rw [← h.vertex_eq, ← h.vertex_eq]; exact h1
      · rw [← h.vertex_eq, ← h.vertex_eq]; exact h2
    | refl x => rintro a b rfl hb -; exact hf _ _ hb ▸ .refl _
    | symm x y hxy ih =>
      rintro a b rfl rfl hv
      refine (ih b a rfl rfl ?_).symm _ _
      refine h.inj_point ?_
      rw [← h.vertex_eq, ← hv, ← h.vertex_eq]
      exact hpoint hxy
    | trans x y z hxy _ h1 h2 =>
      rintro a b rfl rfl hv
      have hy : H.vertex y.1 y.2 = φ v := by
        rw [← hpoint hxy, ← hv]
        exact h.vertex_eq _ _
      obtain ⟨c, rfl⟩ := hsurj y hy
      exact (h1 a c rfl rfl hv).trans _ _ _
        (h2 c b rfl rfl (h.inj_point (by rw [← h.vertex_eq]; exact hy)))
  refine key (hH (f a) (f b) ?_ ?_) a b rfl rfl ha
  · rw [← ha]; exact h.vertex_eq _ _
  · rw [← hb]; exact h.vertex_eq _ _

end Foam

end GlFoam
