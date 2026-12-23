/-
The triangulated spheres of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.TriangleGluing.Count
import Canon.Lemmas.SpineCalculus.Sweep.Sphere
import Canon.Published2.TriangleGluing.Sphere

/-!
# Triangulated spheres

The proofs record a triangulated sphere by the three sides of each triangle and the two ends of each
edge, `SpineCalculus.LinkSphere`. Officially a sphere is glued from triangles along their sides,
`Published2.TriangleGluing.IsSphere`. The spheres of the proofs are the official spheres in which
every triangle has three different vertices; other official spheres have triangles that meet a
vertex twice, and the proofs do not have them.

## Main results

* `Published2.Links.SpineCalculus.HasIncidences`: the sides and ends in a gluing of triangles.
* `Published2.Links.SpineCalculus.exists_linkSphere_iff`: the spheres of the proofs are the official
  spheres whose triangles have three different vertices.
-/

universe u v w

open Finset _root_.SpineCalculus

namespace Published2.Links.SpineCalculus

variable {F : Type u} {E : Type v} {V : Type w} [Fintype F] [Fintype E] [Fintype V] [DecidableEq F]
  [DecidableEq E] [DecidableEq V]

/-- The surface that is glued from the triangles by `g` has the edges `E` and the vertices `V`, and
`sides` gives the three sides of each triangle and `ends` the ends of each edge. -/
def HasIncidences (g : TriangleGluing F) (sides : F → Finset E) (ends : E → Finset V) : Prop :=
  ∃ (e : g.Edge ≃ E) (v : g.Vertex ≃ V),
    (∀ t, sides t = univ.image fun i => e (g.edgeAt (t, i))) ∧
    ∀ s, ends (e (g.edgeAt s)) = {v (g.vertexAt (s.1, s.2 + 1)), v (g.vertexAt (s.1, s.2 + 2))}

/-- A relation leads out of a set that a chain leaves. -/
theorem exists_step {α : Type*} {r : α → α → Prop} {C : α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : C a) (hb : ¬ C b) : ∃ c d, r c d ∧ C c ∧ ¬ C d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : C c
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

/-- The two other vertices of a triangle. -/
theorem ne_iff (a i : Fin 3) : a ≠ i ↔ a = i + 1 ∨ a = i + 2 := by decide +revert

/-- The official spheres whose triangles have three different vertices are spheres of the proofs. -/
theorem exists_linkSphere {g : TriangleGluing F} {sides : F → Finset E} {ends : E → Finset V}
    (hg : g.IsSphere) (hv : ∀ t, Function.Injective fun a => g.vertexAt (t, a))
    (h : HasIncidences g sides ends) : ∃ S : LinkSphere F E V, S.sides = sides ∧ S.ends = ends := by
  obtain ⟨e, v, hs, he⟩ := h
  obtain ⟨-, -, hconn, heuler⟩ := hg
  have hmem (t a i) : v (g.vertexAt (t, a)) ∈ ends (e (g.edgeAt (t, i))) ↔ a ≠ i := by
    have hi : ∀ b, v (g.vertexAt (t, a)) = v (g.vertexAt (t, b)) ↔ a = b := fun b =>
      ⟨fun h => hv t (v.injective h), fun h => h ▸ rfl⟩
    rw [he, mem_insert, mem_singleton, hi, hi, ne_iff]
  have hends (t i x) : x ∈ ends (e (g.edgeAt (t, i))) ↔ ∃ a, a ≠ i ∧ v (g.vertexAt (t, a)) = x := by
    simp_rw [he, mem_insert, mem_singleton, ne_iff, or_and_right, exists_or, exists_eq_left,
      eq_comm]
  have hinj (t i j) (h : e (g.edgeAt (t, i)) = e (g.edgeAt (t, j))) : i = j :=
    by_contra fun hij => (hmem t i i).1 (h ▸ (hmem t i j).2 hij) rfl
  have hsides (t x) : x ∈ sides t ↔ ∃ i, e (g.edgeAt (t, i)) = x := by simp [hs]
  have hedge (x) : ∃ t i, e (g.edgeAt (t, i)) = x := by
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨s, rfl⟩ := g.edgeAt_surjective y
    exact ⟨s.1, s.2, rfl⟩
  refine ⟨⟨sides, ends, fun x => ?_, fun t => ?_, fun t x => ?_, fun x => ?_, ?_, fun x => ?_,
    fun x => ?_, ?_⟩, rfl, rfl⟩
  · obtain ⟨t, i, rfl⟩ := hedge x
    rw [he, card_pair fun h => by simpa using hv t (v.injective h)]
  · rw [hs, card_image_of_injective _ fun i j h => hinj t i j h, card_univ, Fintype.card_fin]
  · by_cases hx : ∃ a, v (g.vertexAt (t, a)) = x
    · obtain ⟨a, rfl⟩ := hx
      refine .inr ?_
      have h2 : (univ.filter fun i : Fin 3 => a ≠ i).card = 2 := by decide +revert
      rw [hs, filter_image, card_image_of_injective _ fun i j h => hinj t i j h, ← h2]
      simp only [hmem]
    · refine .inl (card_eq_zero.2 (filter_eq_empty_iff.2 fun y hy hxy => ?_))
      obtain ⟨i, rfl⟩ := (hsides t y).1 hy
      obtain ⟨a, -, ha⟩ := (hends t i x).1 hxy
      exact hx ⟨a, ha⟩
  · obtain ⟨t, i, rfl⟩ := hedge x
    have hne : t ≠ (g.partner (t, i)).1 := fun h => g.partner_ne (t, i) <| Prod.ext h.symm <|
      (hinj t i _ (congrArg e ((g.edgeAt_eq_iff _ _).2 (.inr (Prod.ext h rfl))))).symm
    rw [← card_pair hne]
    congr 1
    ext t'
    simp only [mem_filter, mem_univ, true_and, hsides, mem_insert, mem_singleton,
      e.apply_eq_iff_eq, eq_comm (b := g.edgeAt (t, i)), g.edgeAt_eq_iff]
    constructor
    · rintro ⟨j, h | h⟩
      exacts [.inl (congrArg Prod.fst h), .inr (congrArg Prod.fst h)]
    · rintro (rfl | rfl)
      exacts [⟨i, .inl rfl⟩, ⟨_, .inr rfl⟩]
  · intro C _ ⟨t, ht⟩ ⟨t', ht'⟩
    obtain ⟨a, _, ⟨i, rfl⟩, ha, hb⟩ :=
      exists_step (C := (· ∈ C)) (hconn t t') ht (mem_sdiff.1 ht').2
    exact ⟨a, ha, _, mem_sdiff.2 ⟨mem_univ _, hb⟩, e (g.edgeAt (a, i)), (hsides _ _).2 ⟨i, rfl⟩,
      (hsides _ _).2 ⟨(g.partner (a, i)).2, congrArg e ((g.edgeAt_eq_iff _ _).2
        (.inr (g.partner_partner _).symm))⟩⟩
  · intro C hC ⟨t, ht⟩ ⟨t', ht'⟩
    by_contra hno
    -- Turning from a corner at `x` to the next one stays in `C`, or stays outside.
    have key (c d) (hcd : g.CornerGlued c d) :
        (v (g.vertexAt c) = x ∧ c.1 ∈ C) = (v (g.vertexAt d) = x ∧ d.1 ∈ C) := by
      rw [show g.vertexAt d = g.vertexAt c from (Quot.sound hcd).symm]
      refine propext (and_congr_right fun hx => ?_)
      obtain ⟨i, hi, rfl⟩ := hcd
      have hc : e (g.edgeAt (c.1, i)) ∈ sides c.1 := (hsides _ _).2 ⟨i, rfl⟩
      have hd : e (g.edgeAt (c.1, i)) ∈ sides (g.partner (c.1, i)).1 := (hsides _ _).2
        ⟨(g.partner (c.1, i)).2,
          congrArg e ((g.edgeAt_eq_iff _ _).2 (.inr (g.partner_partner _).symm))⟩
      have hx : x ∈ ends (e (g.edgeAt (c.1, i))) := hx ▸ (hmem c.1 c.2 i).2 hi.symm
      exact ⟨fun h => by_contra fun h' => hno ⟨_, h, _,
          mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, _, hd, hx⟩, h'⟩, _, hc, hd, hx⟩,
        fun h => by_contra fun h' => hno ⟨_, h, _,
          mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, _, hc, hx⟩, h'⟩, _, hd, hc, hx⟩⟩
    have hcorner (t) (h : t ∈ univ.filter fun t => ∃ y ∈ sides t, x ∈ ends y) :
        ∃ a, v (g.vertexAt (t, a)) = x := by
      obtain ⟨-, y, hy, hxy⟩ := mem_filter.1 h
      obtain ⟨i, rfl⟩ := (hsides t y).1 hy
      obtain ⟨a, -, ha⟩ := (hends t i x).1 hxy
      exact ⟨a, ha⟩
    obtain ⟨a, ha⟩ := hcorner t (hC ht)
    obtain ⟨b, hb⟩ := hcorner t' (mem_sdiff.1 ht').1
    exact (mem_sdiff.1 ht').2 ((congrArg (Quot.lift _ key) (v.injective (ha.trans hb.symm))).mp
      ⟨ha, ht⟩).2
  · obtain ⟨y, rfl⟩ := v.surjective x
    obtain ⟨c, rfl⟩ := Quot.exists_rep y
    exact ⟨e (g.edgeAt (c.1, c.2 + 1)), (hmem c.1 c.2 _).2 (by simp)⟩
  · rw [Nat.card_congr v, Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at heuler
    omega

/-- The spheres of the proofs are official spheres whose triangles have three different vertices. -/
theorem exists_isSphere (S : LinkSphere F E V) : ∃ g : TriangleGluing F, g.IsSphere ∧
    (∀ t, Function.Injective fun a => g.vertexAt (t, a)) ∧ HasIncidences g S.sides S.ends := by
  classical
  -- The sides of each triangle in some order.
  have hn (t) : ∃ side : Fin 3 → E, Function.Injective side ∧ S.sides t = univ.image side := by
    let n := (S.sides t).equivFinOfCardEq (S.card_sides t)
    refine ⟨fun i => n.symm i, Subtype.val_injective.comp n.symm.injective, ext fun x => ?_⟩
    refine ⟨fun hx => mem_image.2 ⟨n ⟨x, hx⟩, mem_univ _, by simp⟩, fun hx => ?_⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact (n.symm i).2
  choose side hinj hs using hn
  have hside (t i) : side t i ∈ S.sides t := hs t ▸ mem_image_of_mem _ (mem_univ i)
  -- The vertex opposite a side is the common end of the two other sides.
  have hv (t a) : ∃ x, ∀ i, x ∈ S.ends (side t i) ↔ a ≠ i := by
    obtain ⟨x, h1, h2⟩ := S.exists_common_end (hside t (a + 1)) (hside t (a + 2))
    have h12 (i) (h : i ≠ a) : x ∈ S.ends (side t i) := by
      rcases (ne_iff i a).1 h with rfl | rfl
      exacts [h1, h2]
    refine ⟨x, fun i => ⟨?_, fun h => h12 i h.symm⟩⟩
    rintro hi rfl
    have h3 := S.sides_at t x
    rw [hs, filter_image, card_image_of_injective _ (hinj t), filter_true_of_mem fun i _ => by
      rcases eq_or_ne i a with rfl | h
      exacts [hi, h12 i h]] at h3
    simp at h3
  choose vert hmem using hv
  have vinj (t) : Function.Injective (vert t) := fun a b h =>
    by_contra fun hab => (hmem t b b).1 (h ▸ (hmem t a b).2 hab) rfl
  have hends (t i) : S.ends (side t i) = {vert t (i + 1), vert t (i + 2)} :=
    (eq_of_subset_of_card_le (by simp [insert_subset_iff, hmem])
      (by rw [S.card_ends, card_pair ((vinj t).ne (by simp))])).symm
  -- The other triangle at a side.
  have hp (s : F × Fin 3) : ∃ s', s' ≠ s ∧ ∀ r : F × Fin 3,
      side r.1 r.2 = side s.1 s.2 ↔ r = s ∨ r = s' := by
    have hmem (t) : side s.1 s.2 ∈ S.sides t ↔ ∃ i, side t i = side s.1 s.2 := by simp [hs]
    obtain ⟨t, t', hne, hst⟩ := card_eq_two.1 (S.two_triangles (side s.1 s.2))
    have hst (r) : side s.1 s.2 ∈ S.sides r ↔ r = t ∨ r = t' := by simpa using congrArg (r ∈ ·) hst
    obtain ⟨t', hne, hst⟩ : ∃ t', t' ≠ s.1 ∧ ∀ r, side s.1 s.2 ∈ S.sides r ↔ r = s.1 ∨ r = t' := by
      rcases (hst s.1).1 (hside _ _) with h | h
      · exact ⟨t', h ▸ hne.symm, h ▸ hst⟩
      · exact ⟨t, h ▸ hne, fun r => (hst r).trans (h ▸ or_comm)⟩
    obtain ⟨i, hi⟩ := (hmem t').1 ((hst t').2 (.inr rfl))
    refine ⟨(t', i), fun h => hne (congrArg Prod.fst h), fun r => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨r, j⟩ := r
      rcases (hst r).1 ((hmem r).2 ⟨_, h⟩) with rfl | rfl
      · exact .inl (Prod.ext rfl (hinj _ h))
      · exact .inr (Prod.ext rfl (hinj _ (h.trans hi.symm)))
    · rintro (rfl | rfl)
      exacts [rfl, hi]
  choose partner hne hp using hp
  have hpp (s) : partner (partner s) = s :=
    (((hp (partner s) s).1 ((hp s _).2 (.inr rfl)).symm).resolve_left (hne s).symm).symm
  -- The ends of a side are those of its partner, in one of the two orders.
  have hm (s : F × Fin 3) : ∃ π : Equiv.Perm (Fin 3), π s.2 = (partner s).2 ∧
      ∀ a, a ≠ s.2 → vert (partner s).1 (π a) = vert s.1 a := by
    have hperm : ∀ i j : Fin 3, (∃ π : Equiv.Perm (Fin 3), π i = j ∧ π (i + 1) = j + 1 ∧
        π (i + 2) = j + 2) ∧ ∃ π : Equiv.Perm (Fin 3), π i = j ∧ π (i + 1) = j + 2 ∧
        π (i + 2) = j + 1 := by decide
    have h := hends (partner s).1 (partner s).2
    rw [(hp s _).2 (.inr rfl), hends, ← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff] at h
    obtain ⟨⟨π, h0, h1, h2⟩, π', h0', h1', h2'⟩ := hperm s.2 (partner s).2
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine ⟨π, h0, fun a ha => ?_⟩
      rcases (ne_iff a s.2).1 ha with rfl | rfl
      exacts [h1 ▸ h.symm, h2 ▸ h'.symm]
    · refine ⟨π', h0', fun a ha => ?_⟩
      rcases (ne_iff a s.2).1 ha with rfl | rfl
      exacts [h1' ▸ h.symm, h2' ▸ h'.symm]
  choose map hself hmap using hm
  have hinv (s) : map (partner s) = (map s)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun a => ?_)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rcases eq_or_ne a s.2 with rfl | ha
    · rw [hself, hself, hpp]
    · have h := hmap (partner s) (map s a) (hself s ▸ (map s).injective.ne ha)
      rw [hpp, hmap s a ha] at h
      exact vinj _ h
  let g : TriangleGluing F := ⟨partner, map, hpp, hne, hself, hinv⟩
  have hadj (t i t') (h : side t i ∈ S.sides t') : t' = t ∨ t' = (partner (t, i)).1 := by
    rw [hs, mem_image] at h
    obtain ⟨j, -, hj⟩ := h
    exact ((hp (t, i) (t', j)).1 hj).imp (congrArg Prod.fst) (congrArg Prod.fst)
  let e : g.Edge → E := Quotient.lift (s := g.edgeSetoid) (fun s => side s.1 s.2) fun s s' h =>
    ((hp s s').2 h).symm
  have he : Function.Bijective e := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨s⟩ ⟨s'⟩ h
      exact Quotient.sound (s := g.edgeSetoid) ((hp s s').1 h.symm)
    · obtain ⟨t, ht⟩ := card_pos.1 (by rw [S.two_triangles x]; decide)
      obtain ⟨i, -, hi⟩ := mem_image.1 (hs t ▸ (mem_filter.1 ht).2)
      exact ⟨g.edgeAt (t, i), hi⟩
  let v : g.Vertex → V := Quot.lift (fun c => vert c.1 c.2) (by
    rintro c _ ⟨i, hi, rfl⟩
    exact (hmap (c.1, i) c.2 hi.symm).symm)
  have hv : Function.Bijective v := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨c⟩ ⟨d⟩ (h : vert c.1 c.2 = vert d.1 d.2)
      by_contra hcd
      have hcorner (c : F × Fin 3) : c.1 ∈ univ.filter fun t => ∃ y ∈ S.sides t,
          vert c.1 c.2 ∈ S.ends y :=
        mem_filter.2 ⟨mem_univ _, _, hside c.1 (c.2 + 1), (hmem _ _ _).2 (by simp)⟩
      -- The triangles at `vert c` that are reached from `c` by turning about the vertex.
      obtain ⟨t, ht, t', ht', y, hy, hy', hcy⟩ := S.ring (vert c.1 c.2)
        ((univ.filter fun t => ∃ y ∈ S.sides t, vert c.1 c.2 ∈ S.ends y).filter fun t =>
          ∃ a, vert t a = vert c.1 c.2 ∧ g.vertexAt (t, a) = g.vertexAt c) (filter_subset _ _)
        ⟨c.1, mem_filter.2 ⟨hcorner c, c.2, rfl, rfl⟩⟩
        ⟨d.1, mem_sdiff.2 ⟨h ▸ hcorner d, fun hd => by
          obtain ⟨-, a, ha, had⟩ := mem_filter.1 hd
          exact hcd (vinj _ (ha.trans h) ▸ had).symm⟩⟩
      obtain ⟨-, a, ha, hac⟩ := mem_filter.1 ht
      obtain ⟨ht', hn⟩ := mem_sdiff.1 ht'
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hs t ▸ hy)
      have hai : a ≠ i := (hmem t a i).1 (ha ▸ hcy)
      refine hn (mem_filter.2 ⟨ht', ?_⟩)
      rcases hadj t i t' hy' with rfl | rfl
      · exact ⟨a, ha, hac⟩
      · exact ⟨map (t, i) a, (hmap (t, i) a hai).trans ha,
          (Quot.sound ⟨i, hai.symm, rfl⟩ : g.vertexAt (t, a) = _).symm.trans hac⟩
    · obtain ⟨y, hy⟩ := S.exists_edge x
      obtain ⟨⟨s⟩, rfl⟩ := he.2 y
      have hy : x ∈ S.ends (side s.1 s.2) := hy
      rw [hends, mem_insert, mem_singleton] at hy
      exact hy.elim (fun h => ⟨g.vertexAt (s.1, s.2 + 1), h.symm⟩)
        fun h => ⟨g.vertexAt (s.1, s.2 + 2), h.symm⟩
  refine ⟨g, ⟨inferInstance, S.nonempty_triangle, fun t t' => ?_, ?_⟩,
    fun t a b h => vinj t (congrArg v h), .ofBijective e he, .ofBijective v hv, fun t => hs t,
    fun s => hends s.1 s.2⟩
  · by_contra hn
    obtain ⟨a, ha, b, hb, y, hy, hy'⟩ := S.linked
      (univ.filter fun t' => Relation.ReflTransGen g.Adjacent t t') (subset_univ _)
      ⟨t, mem_filter.2 ⟨mem_univ _, .refl⟩⟩
      ⟨t', mem_sdiff.2 ⟨mem_univ _, fun h => hn (mem_filter.1 h).2⟩⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 (hs a ▸ hy)
    refine (mem_sdiff.1 hb).2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rcases hadj a i b hy' with rfl | rfl
    exacts [(mem_filter.1 ha).2, (mem_filter.1 ha).2.tail ⟨i, rfl⟩]
  · rw [Nat.card_congr (.ofBijective v hv), Nat.card_congr (.ofBijective e he),
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have := S.euler
    omega

/-- **The spheres of the proofs are official ones**: sides of triangles and ends of edges are those
of a sphere in the sense of the proofs exactly when they are those of an official sphere in which
every triangle has three different vertices. -/
theorem exists_linkSphere_iff (sides : F → Finset E) (ends : E → Finset V) :
    (∃ S : LinkSphere F E V, S.sides = sides ∧ S.ends = ends) ↔
      ∃ g : TriangleGluing F, g.IsSphere ∧ (∀ t, Function.Injective fun a => g.vertexAt (t, a)) ∧
        HasIncidences g sides ends := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    exact exists_isSphere S
  · rintro ⟨g, hg, hv, h⟩
    exact exists_linkSphere hg hv h

end Published2.Links.SpineCalculus
