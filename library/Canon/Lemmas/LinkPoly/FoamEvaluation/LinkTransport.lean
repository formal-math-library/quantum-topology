/-
Darts of a triangulation and the transport of links along maps of triangulations.
-/
import Canon.LinkPoly.FoamEvaluation.Foam
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Transport of links

When a triangulation contains the image of another one, its link at the image of a vertex whose
star lies in this image is the link of that vertex, with the same turns and so with the same
regions.

* `GlFoam.Triangulation.exists_dart`, `GlFoam.Triangulation.dart_unique`: a triangle has one dart
  with given point and given other end.
* `GlFoam.Triangulation.card_sidesAlong_eq`: the sides along an edge are as many as the triangles
  with both ends.
* `GlFoam.Triangulation.IsTransport.turnsTo_map`: the turns correspond.
* `GlFoam.Triangulation.IsTransport.link_map`, `GlFoam.Triangulation.IsTransport.compatible_map`:
  the two laws of a foam at a vertex are transported.
-/

namespace GlFoam

/-- An isomorphism of graphs takes branch points to branch points. -/
theorem mem_branchPoints_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (x : V) : f x ∈ branchPoints H ↔ x ∈ branchPoints G := by
  simp only [branchPoints, Set.mem_ofPred_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (f.mapNeighborSet x)]

/-- An isomorphism of graphs keeps the number of branch points. -/
theorem ncard_branchPoints_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) : (branchPoints H).ncard = (branchPoints G).ncard := by
  have h : branchPoints H = f '' branchPoints G := by
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [mem_branchPoints_map, f.injective.mem_set_image]
  rw [h, Set.ncard_image_of_injective _ f.injective]

/-- An isomorphism of graphs keeps the number of neighbours. -/
theorem ncard_neighborSet_map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (x : V) : (H.neighborSet (f x)).ncard = (G.neighborSet x).ncard := by
  simp only [← Nat.card_coe_set_eq, Nat.card_congr (f.mapNeighborSet x)]

/-- A graph isomorphic to the link of an interior point is one. -/
theorem IsInteriorLink.of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (h : IsInteriorLink G) : IsInteriorLink H := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨f.connected_iff.1 h1, fun y => ?_, fun e he => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [ncard_neighborSet_map]
    exact h2 x
  · induction e with
    | h y z =>
      obtain ⟨x, rfl⟩ := f.surjective y
      obtain ⟨u, rfl⟩ := f.surjective z
      have hadj : G.Adj x u := f.map_rel_iff.1 he
      have hr := h3 s(x, u) hadj
      rw [SimpleGraph.isBridge_iff, not_not] at hr ⊢
      let g : G.deleteEdges {s(x, u)} →g H.deleteEdges {s(f x, f u)} :=
        { toFun := f
          map_rel' := fun {a b} hab => by
            rw [SimpleGraph.deleteEdges_adj] at hab ⊢
            refine ⟨f.map_rel_iff.2 hab.1, fun hc => hab.2 ?_⟩
            simpa [Sym2.eq_iff, f.injective.eq_iff] using hc }
      exact hr.map g
  · rw [ncard_branchPoints_map f]
    exact h4
  · intro y hy z hz hne
    obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨u, rfl⟩ := f.surjective z
    obtain ⟨p, hp⟩ := h5 x ((mem_branchPoints_map f x).1 hy) u ((mem_branchPoints_map f u).1 hz)
      fun e => hne (by rw [e])
    refine ⟨p.map f.toHom, fun w hw hwb => ?_⟩
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    exact (hp a ha ((mem_branchPoints_map f a).1 hwb)).imp (congrArg f) (congrArg f)

/-- A graph isomorphic to the link of a boundary point is one. -/
theorem IsBoundaryLink.of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (h : IsBoundaryLink G) : IsBoundaryLink H := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨f.isTree_iff.1 h1, (Nat.card_congr f.toEquiv) ▸ h2, fun y => ?_,
    (ncard_branchPoints_map f).symm ▸ h4⟩
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [ncard_neighborSet_map]
  exact h3 x

namespace Triangulation

variable {α : Type} {T : ℕ} {vertex : Fin T → Fin 3 → α}

/-- The ends of a side lie in its triangle. -/
theorem ends_mem_range (s : Fin T × Fin 3) :
    tail vertex s ∈ Set.range (vertex s.1) ∧ head vertex s ∈ Set.range (vertex s.1) :=
  ⟨⟨s.2, rfl⟩, s.2 + 1, rfl⟩

/-- A side whose edge is spanned by two points has them in its triangle. -/
theorem mem_range_of_edge {s : Fin T × Fin 3} {v w : α} (h : edge vertex s = s(v, w)) :
    v ∈ Set.range (vertex s.1) ∧ w ∈ Set.range (vertex s.1) := by
  obtain ⟨h1, h2⟩ := ends_mem_range (vertex := vertex) s
  rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨a ▸ h1, b ▸ h2⟩
  · exact ⟨b ▸ h2, a ▸ h1⟩

/-- A triangle with two given points has a side between them. -/
theorem exists_side {t : Fin T} {v w : α} (hv : v ∈ Set.range (vertex t))
    (hw : w ∈ Set.range (vertex t)) (hne : v ≠ w) : ∃ k, edge vertex (t, k) = s(v, w) := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  have hab : a ≠ b := fun e => hne (by rw [e])
  rcases (by omega : b = a + 1 ∨ a = b + 1) with rfl | rfl
  · exact ⟨a, rfl⟩
  · exact ⟨b, Sym2.eq_swap⟩

/-- A triangle has one side along an edge. -/
theorem side_unique (hinj : ∀ t, Function.Injective (vertex t)) {t : Fin T} {k k' : Fin 3}
    (h : edge vertex (t, k') = edge vertex (t, k)) : k' = k := by
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hinj t h1
  · have e1 : k' = k + 1 := hinj t h1
    have e2 : k' + 1 = k := hinj t h2
    omega

/-- A triangle with two given points has a dart at the first whose edge they span. -/
theorem exists_dart {t : Fin T} {v w : α} (hv : v ∈ Set.range (vertex t))
    (hw : w ∈ Set.range (vertex t)) (hne : v ≠ w) :
    ∃ d : (Fin T × Fin 3) × Bool,
      d.1.1 = t ∧ dartPoint vertex d = v ∧ edge vertex d.1 = s(v, w) := by
  obtain ⟨k, hk⟩ := exists_side hv hw hne
  rcases Sym2.eq_iff.1 hk with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact ⟨((t, k), true), rfl, h1, hk⟩
  · exact ⟨((t, k), false), rfl, h2, hk⟩

/-- A dart is determined by its triangle, its point and its edge. -/
theorem dart_unique (hinj : ∀ t, Function.Injective (vertex t)) {d e : (Fin T × Fin 3) × Bool}
    (ht : e.1.1 = d.1.1) (hp : dartPoint vertex e = dartPoint vertex d)
    (he : edge vertex e.1 = edge vertex d.1) : e = d := by
  obtain ⟨⟨t, k⟩, b⟩ := d
  obtain ⟨⟨t', k'⟩, b'⟩ := e
  obtain rfl : t' = t := ht
  obtain rfl : k' = k := side_unique hinj he
  have hne : k' ≠ k' + 1 := by omega
  cases b <;> cases b' <;> simp_all [dartPoint, tail, head, (hinj t').eq_iff]

/-- The corner across from a dart in its triangle: same triangle, same point and the edge to the
third vertex. -/
theorem edge_otherCorner (hinj : ∀ t, Function.Injective (vertex t))
    {d : (Fin T × Fin 3) × Bool} {v w x : α} (hp : dartPoint vertex d = v)
    (he : edge vertex d.1 = s(v, w)) (hr : Set.range (vertex d.1.1) = {v, w, x}) :
    (otherCorner d).1.1 = d.1.1 ∧ dartPoint vertex (otherCorner d) = v ∧
      edge vertex (otherCorner d).1 = s(v, x) := by
  obtain ⟨⟨t, k⟩, b⟩ := d
  simp only [edge, tail, head] at he
  dsimp only at hr
  have key : ∀ j, vertex t j ≠ v → vertex t j ≠ w → vertex t j = x := fun j h1 h2 => by
    have := Set.mem_range_self (f := vertex t) j
    rw [hr] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact (this.resolve_left h1).resolve_left h2
  have e0 : k - 1 + 1 = k := by omega
  cases b
  · simp only [dartPoint, head, Bool.false_eq_true, if_false] at hp
    subst hp
    have hw : vertex t k = w := by
      rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd (hinj t h1) (by omega)
      · exact h1
    subst hw
    refine ⟨rfl, by simp [otherCorner, dartPoint, tail], ?_⟩
    have := key (k + 1 + 1) (fun e => absurd (hinj t e) (by omega))
      (fun e => absurd (hinj t e) (by omega))
    simp [otherCorner, edge, tail, head, this]
  · simp only [dartPoint, tail, if_true] at hp
    subst hp
    have hw : vertex t (k + 1) = w := by
      rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2
      · exact absurd (hinj t h2) (by omega)
    subst hw
    refine ⟨rfl, by simp [otherCorner, dartPoint, head, e0], ?_⟩
    have := key (k - 1) (fun e => absurd (hinj t e) (by omega))
      (fun e => absurd (hinj t e) (by omega))
    simp [otherCorner, edge, tail, head, this, e0, Sym2.eq_swap]

variable [DecidableEq α]

/-- The sides along the edge spanned by two points are as many as the triangles with both. -/
theorem card_sidesAlong_eq (hinj : ∀ t, Function.Injective (vertex t)) {s : Fin T × Fin 3}
    {v w : α} (h : edge vertex s = s(v, w)) :
    (sidesAlong vertex s).card =
      Nat.card {t // v ∈ Set.range (vertex t) ∧ w ∈ Set.range (vertex t)} := by
  classical
  have hne : v ≠ w := by
    intro e
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (hinj s.1 (h1.trans (e.trans h2.symm))) (by omega)
    · exact absurd (hinj s.1 (h1.trans (e.symm.trans h2.symm))) (by omega)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact mem_range_of_edge (hx.trans h)
  · rintro ⟨t, k⟩ hx ⟨t', k'⟩ hx' (rfl : t = t')
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    rw [side_unique hinj (hx.trans hx'.symm)]
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨k, hk⟩ := exists_side ht.1 ht.2 hne
    exact ⟨(t, k), by simp [sidesAlong, hk.trans h.symm], rfl⟩

variable {β : Type} {T' : ℕ}

/-- A map of triangulations with cyclic orders: injective on triangles and on points, compatible
with the vertices and the cyclic orders. -/
structure IsTransport (vertex : Fin T → Fin 3 → α) (next : Fin T × Fin 3 → Fin T × Fin 3)
    (vertex' : Fin T' → Fin 3 → β) (next' : Fin T' × Fin 3 → Fin T' × Fin 3)
    (ι : Fin T → Fin T') (φ : α → β) : Prop where
  inj_index : Function.Injective ι
  inj_point : Function.Injective φ
  vertex_eq : ∀ t k, vertex' (ι t) k = φ (vertex t k)
  next_eq : ∀ s, next' (ι s.1, s.2) = (ι (next s).1, (next s).2)

/-- The whole star of a point lies in the image of a map of triangulations. -/
def IsFull (vertex' : Fin T' → Fin 3 → β) (ι : Fin T → Fin T') (φ : α → β) (v : α) : Prop :=
  ∀ t', φ v ∈ Set.range (vertex' t') → t' ∈ Set.range ι

/-- The dart in the image. -/
def mapDart (ι : Fin T → Fin T') (d : (Fin T × Fin 3) × Bool) : (Fin T' × Fin 3) × Bool :=
  ((ι d.1.1, d.1.2), d.2)

namespace IsTransport

variable [DecidableEq β] {next : Fin T × Fin 3 → Fin T × Fin 3} {vertex' : Fin T' → Fin 3 → β}
  {next' : Fin T' × Fin 3 → Fin T' × Fin 3} {ι : Fin T → Fin T'} {φ : α → β}
  (h : IsTransport vertex next vertex' next' ι φ)

include h

omit [DecidableEq α] [DecidableEq β] in
/-- Ranges of triangles are mapped. -/
theorem range_map (t : Fin T) : Set.range (vertex' (ι t)) = φ '' Set.range (vertex t) := by
  ext x
  simp [h.vertex_eq]

omit [DecidableEq α] [DecidableEq β] in
/-- Edges are mapped. -/
theorem edge_map (s : Fin T × Fin 3) :
    edge vertex' (ι s.1, s.2) = (edge vertex s).map φ := by
  simp [edge, tail, head, h.vertex_eq]

omit [DecidableEq α] [DecidableEq β] in
/-- Edges in the image are equal exactly when they are equal. -/
theorem edge_map_eq_iff (s s' : Fin T × Fin 3) :
    edge vertex' (ι s.1, s.2) = edge vertex' (ι s'.1, s'.2) ↔ edge vertex s = edge vertex s' := by
  rw [h.edge_map, h.edge_map, (Sym2.map.injective h.inj_point).eq_iff]

omit [DecidableEq α] [DecidableEq β] in
/-- Points of darts are mapped. -/
theorem dartPoint_map (d : (Fin T × Fin 3) × Bool) :
    dartPoint vertex' (mapDart ι d) = φ (dartPoint vertex d) := by
  obtain ⟨⟨t, k⟩, _ | _⟩ := d <;> simp [mapDart, dartPoint, tail, head, h.vertex_eq]

omit h [DecidableEq α] [DecidableEq β] in
/-- The other corner is mapped. -/
theorem otherCorner_map (d : (Fin T × Fin 3) × Bool) :
    otherCorner (mapDart ι d) = mapDart ι (otherCorner d) := by
  obtain ⟨⟨t, k⟩, _ | _⟩ := d <;> rfl

omit [DecidableEq α] [DecidableEq β] in
/-- A side in the big triangulation at an edge with a full end is in the image. -/
theorem exists_side_map {s : Fin T × Fin 3} {w : α} (hw : w ∈ edge vertex s)
    (hfull : IsFull vertex' ι φ w) {x : Fin T' × Fin 3}
    (hx : edge vertex' x = edge vertex' (ι s.1, s.2)) :
    ∃ s' : Fin T × Fin 3, edge vertex s' = edge vertex s ∧ (ι s'.1, s'.2) = x := by
  have hm : φ w ∈ edge vertex' x := by
    rw [hx, h.edge_map]
    exact Sym2.mem_map.2 ⟨w, hw, rfl⟩
  have hr : φ w ∈ Set.range (vertex' x.1) := by
    rcases Sym2.mem_iff.1 hm with e | e
    · exact ⟨x.2, e.symm⟩
    · exact ⟨x.2 + 1, e.symm⟩
  obtain ⟨t, ht⟩ := hfull x.1 hr
  refine ⟨(t, x.2), (h.edge_map_eq_iff (t, x.2) s).1 ?_, Prod.ext ht rfl⟩
  rw [show (ι t, x.2) = x from Prod.ext ht rfl]
  exact hx

/-- At an edge with a full end the sides correspond. -/
theorem card_sidesAlong_map {s : Fin T × Fin 3} {w : α} (hw : w ∈ edge vertex s)
    (hfull : IsFull vertex' ι φ w) :
    (sidesAlong vertex' (ι s.1, s.2)).card = (sidesAlong vertex s).card := by
  refine (Finset.card_bij (fun x _ => (ι x.1, x.2)) ?_ ?_ ?_).symm
  · intro x hx
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (h.edge_map_eq_iff x s).2 hx
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (h.inj_index e.1) e.2
  · intro y hy
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨x, hx, hxy⟩ := h.exists_side_map hw hfull hy
    exact ⟨x, by simp [sidesAlong, hx], hxy⟩

/-- At an edge with a full end the turns correspond. -/
theorem turnsTo_map {d d' : (Fin T × Fin 3) × Bool} {w : α} (hw : w ∈ edge vertex d.1)
    (hfull : IsFull vertex' ι φ w) :
    TurnsTo vertex' next' (mapDart ι d) (mapDart ι d') ↔ TurnsTo vertex next d d' := by
  obtain ⟨⟨t, k⟩, b⟩ := d
  have hc := h.card_sidesAlong_map hw hfull
  have hb : IsBinding vertex' (ι t, k) ↔ IsBinding vertex (t, k) := by rw [IsBinding, IsBinding, hc]
  have hbd : IsBoundary vertex' (ι t, k) ↔ IsBoundary vertex (t, k) := by
    rw [IsBoundary, IsBoundary, hc]
  have hn := h.next_eq (t, k)
  have hnn : next' (next' (ι t, k)) = (ι (next (next (t, k))).1, (next (next (t, k))).2) := by
    rw [hn]; exact h.next_eq _
  have htail : ∀ s : Fin T × Fin 3, tail vertex' (ι s.1, s.2) = φ (tail vertex s) := fun s =>
    h.vertex_eq _ _
  have hth : IsThick vertex' next' (ι t, k) ↔ IsThick vertex next (t, k) := by
    rw [IsThick, IsThick, hb, hn, h.next_eq, htail, htail, htail (t, k),
      h.inj_point.ne_iff, h.inj_point.ne_iff]
  have hinj : Function.Injective fun s : Fin T × Fin 3 => (ι s.1, s.2) := fun x y e => by
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (h.inj_index e.1) e.2
  simp only [TurnsTo, h.dartPoint_map, h.inj_point.eq_iff]
  simp only [mapDart, hb, hbd, hth]
  rw [h.edge_map_eq_iff d'.1 (t, k), hn, h.next_eq]
  have key : ∀ z : Fin T × Fin 3, ((ι d'.1.1, d'.1.2) = (ι z.1, z.2)) ↔ d'.1 = z := fun z =>
    hinj.eq_iff (a := d'.1) (b := z)
  have key' : ((ι d'.1.1, d'.1.2) = (ι t, k)) ↔ d'.1 = (t, k) := key (t, k)
  simp only [ne_eq, key, key']

omit [DecidableEq α] [DecidableEq β] in
/-- A dart at a point of an edge with a full end is in the image. -/
theorem exists_mapDart {d : (Fin T × Fin 3) × Bool} {w : α} (hw : w ∈ edge vertex d.1)
    (hfull : IsFull vertex' ι φ w) {y : (Fin T' × Fin 3) × Bool}
    (he : edge vertex' y.1 = edge vertex' (mapDart ι d).1) :
    ∃ d', mapDart ι d' = y := by
  obtain ⟨s', -, hs'⟩ := h.exists_side_map hw hfull he
  exact ⟨(s', y.2), Prod.ext hs' rfl⟩

omit [DecidableEq α] [DecidableEq β] in
/-- The neighbours of a full point are mapped. -/
theorem neighbours_map {v : α} (hfull : IsFull vertex' ι φ v) :
    neighbours vertex' (φ v) = φ '' neighbours vertex v := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := hfull x.1 (mem_range_of_edge hx).1
    have hx' : edge vertex' (ι t, x.2) = s(φ v, y) := by
      rw [show (ι t, x.2) = x from Prod.ext ht rfl]; exact hx
    rw [h.edge_map (t, x.2)] at hx'
    have hy : y ∈ (edge vertex (t, x.2)).map φ := by rw [hx']; exact Sym2.mem_mk_right _ _
    obtain ⟨u, hu, rfl⟩ := Sym2.mem_map.1 hy
    exact ⟨u, ⟨(t, x.2), Sym2.map.injective h.inj_point (by rw [hx', Sym2.map_mk])⟩, rfl⟩
  · rintro ⟨u, ⟨s, hs⟩, rfl⟩
    exact ⟨(ι s.1, s.2), by rw [h.edge_map, hs, Sym2.map_mk]⟩

omit [DecidableEq α] [DecidableEq β] in
/-- The link of a full point is mapped isomorphically. -/
theorem exists_link_iso {v : α} (hfull : IsFull vertex' ι φ v) :
    Nonempty (linkGraph vertex v ≃g linkGraph vertex' (φ v)) := by
  let e : neighbours vertex v ≃ neighbours vertex' (φ v) :=
    (Equiv.Set.image φ _ h.inj_point).trans (Equiv.setCongr (h.neighbours_map hfull).symm)
  have he : ∀ a, ((e a : neighbours vertex' (φ v)) : β) = φ a := fun a => rfl
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  show (e a ≠ e b ∧ _) ↔ (a ≠ b ∧ _)
  rw [e.injective.ne_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨t', hv, ha, hb⟩
    obtain ⟨t, rfl⟩ := hfull t' hv
    rw [h.range_map] at hv ha hb
    rw [he] at ha hb
    exact ⟨t, h.inj_point.mem_set_image.1 hv, h.inj_point.mem_set_image.1 ha,
      h.inj_point.mem_set_image.1 hb⟩
  · rintro ⟨t, hv, ha, hb⟩
    refine ⟨ι t, ?_, ?_, ?_⟩ <;> rw [h.range_map]
    · exact ⟨v, hv, rfl⟩
    · rw [he]; exact ⟨_, ha, rfl⟩
    · rw [he]; exact ⟨_, hb, rfl⟩

omit [DecidableEq α] [DecidableEq β] in
/-- A full point has the link it had. -/
theorem link_map {v : α} (hfull : IsFull vertex' ι φ v)
    (hv : IsInteriorLink (linkGraph vertex v) ∨ IsBoundaryLink (linkGraph vertex v)) :
    IsInteriorLink (linkGraph vertex' (φ v)) ∨ IsBoundaryLink (linkGraph vertex' (φ v)) := by
  obtain ⟨f⟩ := h.exists_link_iso hfull
  exact hv.imp (fun hh => hh.of_iso f) fun hh => hh.of_iso f

/-- The cyclic orders at a full point are compatible if they were. -/
theorem compatible_map {v : α} (hfull : IsFull vertex' ι φ v)
    (hv : IsCompatibleAt vertex next v) : IsCompatibleAt vertex' next' (φ v) := by
  have hedge : ∀ d : (Fin T × Fin 3) × Bool, dartPoint vertex d = v → v ∈ edge vertex d.1 := by
    rintro ⟨s, _ | _⟩ rfl
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
  have hoc : ∀ d : (Fin T × Fin 3) × Bool,
      dartPoint vertex (otherCorner d) = dartPoint vertex d := by
    rintro ⟨⟨t, k⟩, _ | _⟩ <;> simp [otherCorner, dartPoint, tail, head]
  let f : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} →
      {d : (Fin T' × Fin 3) × Bool // dartPoint vertex' d = φ v} := fun d =>
    ⟨mapDart ι d.1, by rw [h.dartPoint_map, d.2]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      have := congrArg Subtype.val e
      simp only [f, mapDart, Prod.mk.injEq] at this
      exact Subtype.ext (Prod.ext (Prod.ext (h.inj_index this.1.1) this.1.2) this.2)
    · rintro ⟨⟨⟨t', k⟩, b⟩, hd⟩
      have hr : φ v ∈ Set.range (vertex' t') := by
        cases b
        · exact ⟨k + 1, hd⟩
        · exact ⟨k, hd⟩
      obtain ⟨t, rfl⟩ := hfull t' hr
      exact ⟨⟨((t, k), b), h.inj_point ((h.dartPoint_map ((t, k), b)).symm.trans hd)⟩, rfl⟩
  have hq : Nat.card (LinkFace vertex' next' (φ v)) = Nat.card (LinkFace vertex next v) := by
    refine (Nat.card_congr (Quot.congr (Equiv.ofBijective f hf) fun a b => ?_)).symm
    show _ ↔ TurnsTo vertex' next' (otherCorner (mapDart ι a.1)) (mapDart ι b.1)
    rw [otherCorner_map, h.turnsTo_map (hedge _ ((hoc a.1).trans a.2)) hfull]
  have hn : Nat.card (neighbours vertex' (φ v)) = Nat.card (neighbours vertex v) := by
    rw [h.neighbours_map hfull, Nat.card_image_of_injective h.inj_point]
  have ht : (Finset.univ.filter fun t => ∃ k, vertex' t k = φ v).card =
      (Finset.univ.filter fun t => ∃ k, vertex t k = v).card := by
    refine (Finset.card_bij (fun t _ => ι t) ?_ (fun _ _ _ _ e => h.inj_index e) ?_).symm
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨k, hk⟩ := ht
      exact ⟨k, by rw [h.vertex_eq, hk]⟩
    · intro t' ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨t, rfl⟩ := hfull t' ht
      obtain ⟨k, hk⟩ := ht
      exact ⟨t, by simpa using ⟨k, h.inj_point ((h.vertex_eq t k).symm.trans hk)⟩, rfl⟩
  unfold IsCompatibleAt at hv ⊢
  rw [hq, hn, ht, hv]

end IsTransport

end Triangulation

end GlFoam
