/-
The net of a decorated sphere.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Nets
import Canon.Lemmas.FurtherNotions.RTDefect.RowColours
import Canon.Lemmas.FurtherNotions.RTDefect.VertexTriangles

/-!
# The net of a decorated sphere

The edges of a triangulated sphere are listed around its vertices.

## Main results

* `FurtherNotions.RTDefect.isSpherical_stars`: the cycles of edges around the vertices of a decorated
  sphere.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

universe u

namespace FurtherNotions.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1}

/-- `l` lists the neighbours of `v` in their order around it. -/
def IsStar (S : StratifiedComplex L 1) (v : ℕ) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ u, u ∈ l ↔ u ≠ v ∧ {v, u} ∈ S.faces) ∧
    Cycle.Chain (fun u w => {v, u, w} ∈ S.faces ∧
      S.orient {v, u, w} * shuffleSign {v} {u} * shuffleSign {v, u} {w} = 1) l

/-- The edges at a vertex, from the vertex to its neighbours. -/
theorem IsStar.mem_map {v : ℕ} {l : List ℕ} (h : IsStar S v l) {x : ℕ × ℕ} :
    x ∈ l.map (fun u => (v, u)) ↔ v = x.1 ∧ x.1 ≠ x.2 ∧ {x.1, x.2} ∈ S.faces := by
  rw [List.mem_map]
  simp only [h.2.1, Prod.ext_iff]
  constructor
  · rintro ⟨u, hu, rfl, rfl⟩
    exact ⟨rfl, hu.1.symm, hu.2⟩
  · rintro ⟨rfl, h₂, h₃⟩
    exact ⟨_, ⟨h₂.symm, h₃⟩, rfl, rfl⟩

/-- The order of the neighbours can begin anywhere. -/
theorem IsStar.of_isRotated {v : ℕ} {l l' : List ℕ} (h : IsStar S v l) (hr : l ~r l') :
    IsStar S v l' :=
  ⟨hr.nodup_iff.1 h.1, fun u => hr.mem_iff.symm.trans (h.2.1 u), Cycle.coe_eq_coe.2 hr ▸ h.2.2⟩

/-- The triangles at a vertex, one after the other. -/
theorem eq_map_range {v : ℕ} (C : CyclicOrder (S.link v)) : ∀ {l : List ℕ} {i : ℕ},
    (C.vertex i :: l).IsChain (IsTri S 1 v) →
      C.vertex i :: l = (List.range (l.length + 1)).map fun j => C.vertex (i + j)
  | [], i, _ => by simp
  | a :: l, i, h => by
    rw [List.isChain_cons_cons] at h
    obtain rfl := h.1.eq_vertex
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, eq_map_range C h.2]
    simp [Function.comp_def, add_comm, add_left_comm]

/-- The neighbours in their order. -/
theorem IsStar.isRotated_vertex {v : ℕ} {l : List ℕ} (h : IsStar S v l) (C : CyclicOrder (S.link v))
    (i : ℕ) : l ~r (List.range C.size).map fun j => C.vertex (i + j) := by
  have hm (j : ℕ) : C.vertex j ∈ l :=
    (h.2.1 _).2 ⟨(ne_vertex C j).symm, (mem_faces_link.1 (C.vertex_mem j)).2.2⟩
  obtain ⟨s, t, rfl⟩ := List.append_of_mem (hm i)
  have hr : s ++ C.vertex i :: t ~r C.vertex i :: (t ++ s) := List.isRotated_append
  refine hr.trans ?_
  have hs := h.of_isRotated hr
  have hn : (v :: C.vertex i :: (t ++ s)).Nodup :=
    List.nodup_cons.2 ⟨fun hv => ((hs.2.1 v).1 hv).1 rfl, hs.1⟩
  have hc : (C.vertex i :: (t ++ s)).toFinset = (range C.size).image C.vertex := by
    ext u
    rw [List.mem_toFinset, hs.2.1, mem_image]
    constructor
    · rintro ⟨hu, hf⟩
      obtain ⟨j, rfl⟩ := exists_vertex_eq C (u := u)
        (mem_faces_link.2 ⟨by simpa using hu.symm, by simp, hf⟩)
      exact ⟨_, mem_range.2 (Nat.mod_lt _ C.size_pos), C.vertex_eq_iff.2 (Nat.mod_mod _ _)⟩
    · rintro ⟨j, -, rfl⟩
      exact (h.2.1 _).1 (hm j)
  replace hc := congrArg Finset.card hc
  rw [List.toFinset_card_of_nodup hs.1, card_image_of_injOn (by simpa using C.injOn), card_range,
    List.length_cons] at hc
  rw [eq_map_range C (isChain_isTri hn (isChain_of_cycle hs.2.2)), hc]

/-- What holds along a star holds along the circle. -/
theorem IsStar.rel {v : ℕ} {l : List ℕ} (h : IsStar S v l) (C : CyclicOrder (S.link v))
    {R : ℕ → ℕ → Prop} (hR : (l : Cycle ℕ).Chain R) (i : ℕ) :
    R (C.vertex i) (C.vertex (i + 1)) := by
  rw [Cycle.coe_eq_coe.2 (h.isRotated_vertex C i)] at hR
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' C.three_le
  rw [hn, List.range_succ_eq_map, List.range_succ_eq_map] at hR
  exact (List.isChain_cons_cons.1 (isChain_of_cycle hR)).1

/-- Around a vertex the changes of a colouring of the angles add up to zero. -/
theorem sum_edges {v : ℕ} (C : CyclicOrder (S.link v)) {p q : ℕ → ZMod 2}
    (h : ∀ i, q (C.vertex i) = p (C.vertex (i + 1))) {c : Finset ℕ → ZMod 2}
    (hc : ∀ i, c {v, C.vertex i} = p (C.vertex i) + q (C.vertex i)) :
    ∑ e ∈ (facesOf S 2).filter ({v} ⊆ ·), c e = 0 := by
  have key : (facesOf S 2).filter ({v} ⊆ ·) =
      (range C.size).image fun i => {v, C.vertex i} := by
    ext e
    rw [mem_filter, mem_facesOf, mem_image]
    constructor
    · rintro ⟨⟨he, he'⟩, hv⟩
      have hv := singleton_subset_iff.1 hv
      have hc := card_erase_of_mem hv
      have hl : e.erase v ∈ (S.link v).faces := mem_faces_link.2
        ⟨notMem_erase v e, card_pos.1 (by omega), by rwa [insert_erase hv]⟩
      obtain ⟨j, hj, h | h⟩ := (C.isSome_label _).1 (mem_faces.1 hl)
      · exact ⟨j, mem_range.2 hj, by rw [← h, insert_erase hv]⟩
      · rw [h, card_pair (C.vertex_ne_succ j)] at hc
        omega
    · rintro ⟨i, -, rfl⟩
      exact ⟨⟨(mem_faces_link.1 (C.vertex_mem i)).2.2, card_pair (ne_vertex C i)⟩, by simp⟩
  rw [key, sum_image, sum_congr rfl fun i _ => (hc i).trans
    ((congrArg _ (h i)).trans ((add_comm _ _).trans (CharTwo.sub_eq_add _ _).symm)),
    sum_range_sub fun i => p (C.vertex i), ← zero_add C.size, C.periodic, sub_self]
  exact fun i hi j hj hij => C.injOn (mem_range.1 hi) (mem_range.1 hj) (by
    simpa [(ne_vertex C i).symm] using (Finset.ext_iff.1 hij (C.vertex i)).1 (by simp))

section Sphere

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}
  (hS : IsDefectSphere D.adjacency (i := 0) S)

include hS

/-- The neighbours of a vertex have one order. -/
theorem IsStar.isRotated {v : ℕ} {l l' : List ℕ} (h : IsStar S v l) (h' : IsStar S v l') :
    l ~r l' := by
  cases l with
  | nil =>
    rw [List.eq_nil_iff_forall_not_mem.2 fun u hu =>
      List.not_mem_nil ((h.2.1 u).2 ((h'.2.1 u).1 hu))]
  | cons u l =>
    have hv := mem_vertices_of_mem ((h.2.1 u).1 List.mem_cons_self).2 (mem_insert_self v _)
    obtain ⟨C⟩ := nonempty_cyclicOrder hS hv
    exact (h.isRotated_vertex C 0).trans (h'.isRotated_vertex C 0).symm

/-- Colours of the angles that change at both ends of an edge or at none come from a colouring of
the triangles and one of the vertices. -/
theorem exists_vertex_colouring {p q : ℕ → ℕ → ZMod 2}
    (h : ∀ v ∈ S.vertices, ∀ (C : CyclicOrder (S.link v)) (i : ℕ),
      q v (C.vertex i) = p v (C.vertex (i + 1)))
    (h' : ∀ v u, v ≠ u → {v, u} ∈ S.faces → p v u + q v u = p u v + q u v) :
    ∃ g : ℕ → ZMod 2, ∀ v u, v ≠ u → {v, u} ∈ S.faces → p v u + q u v = g v + g u := by
  obtain ⟨c, hc⟩ : ∃ c : Finset ℕ → ZMod 2, ∀ v u, v ≠ u → {v, u} ∈ S.faces →
      c {v, u} = p v u + q v u := by
    have key (e : Finset ℕ) : ∃ z, ∀ v u, v ≠ u → {v, u} ∈ S.faces → e = {v, u} →
        z = p v u + q v u := by
      by_cases he : ∃ v u, v ≠ u ∧ {v, u} ∈ S.faces ∧ e = {v, u}
      · obtain ⟨v, u, hvu, hf, rfl⟩ := he
        refine ⟨p v u + q v u, fun a b hab _ e => ?_⟩
        rw [← coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff] at e
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, h' _ _ hvu hf]
      · exact ⟨0, fun v u h₁ h₂ h₃ => absurd ⟨v, u, h₁, h₂, h₃⟩ he⟩
    choose c hc using key
    exact ⟨c, fun v u h₁ h₂ => hc _ v u h₁ h₂ rfl⟩
  have hf {v : ℕ} (C : CyclicOrder (S.link v)) (i : ℕ) : {v, C.vertex i} ∈ S.faces :=
    (mem_faces_link.1 (C.vertex_mem i)).2.2
  obtain ⟨t, ht⟩ := exists_colouring hS (c := c) fun e he => by
    obtain ⟨he, he'⟩ := mem_facesOf.1 he
    obtain ⟨v, rfl⟩ := card_eq_one.1 he'
    obtain ⟨C⟩ := nonempty_cyclicOrder hS he
    exact sum_edges C (h v he C) fun i => hc _ _ (ne_vertex C i) (hf C i)
  have key (v : S.vertices) : ∃ z, ∃ C : CyclicOrder (S.link v), ∀ i,
      q v (C.vertex i) = z + t {v.1, C.vertex i, C.vertex (i + 1)} := by
    obtain ⟨C⟩ := nonempty_cyclicOrder hS v.2
    refine ⟨q v (C.vertex 0) + t {v.1, C.vertex 0, C.vertex (0 + 1)}, C, fun i => ?_⟩
    induction i with
    | zero => rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    | succ i ih =>
      have h₂ := ht _ (mem_facesOf.2 ⟨hf C (i + 1), card_pair (ne_vertex C _)⟩)
      rw [sum_triangles C i t, hc _ _ (ne_vertex C _) (hf C _), ← h v v.2 C i, ih] at h₂
      revert h₂
      generalize t {v.1, C.vertex i, _} = a
      generalize t {v.1, C.vertex (i + 1), _} = b
      generalize q v (C.vertex 0) + _ = z
      generalize q v _ = x
      revert a b z x
      decide
  choose g C hg using key
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ZMod 2, ∀ v, G v.1 = g v :=
    ⟨Function.extend (↑) g 0, Subtype.val_injective.extend_apply g 0⟩
  refine ⟨G, fun v u hvu hf' => ?_⟩
  lift v to S.vertices using mem_vertices_of_mem hf' (by simp)
  lift u to S.vertices using mem_vertices_of_mem hf' (by simp)
  obtain ⟨i, hi⟩ := exists_vertex_eq (C u) (u := v)
    (mem_faces_link.2 ⟨by simpa using hvu.symm, by simp, pair_comm v.1 u ▸ hf'⟩)
  have hw := isTri_vertex (C u) (i + 1)
  have hu := hg u (i + 1)
  revert hw hu
  rw [hi]
  generalize (C u).vertex (i + 1 + 1) = w
  intro hw hu
  have e : ({u.1, v.1, w} : Finset ℕ) = {v.1, w, u.1} := by rw [insert_comm, pair_comm u.1]
  rw [e] at hu
  obtain ⟨k, rfl⟩ := exists_vertex_eq (C v) (u := w) (mem_faces_link.2
    ⟨by simpa using (List.nodup_cons.1 hw.1).2, by simp,
      S.isSome_of_subset hw.2.1 (by simp) (by simp)⟩)
  have hk := hw.rotate.rotate.eq_vertex
  have hv := hg v (k + 1)
  rw [h v v.2 (C v), ← hk] at hv
  rw [hv, hu, hG, hG]
  generalize t _ = a
  generalize g v = b
  generalize g u = c
  revert a b c
  decide

/-- The edges around the vertices of a decorated sphere are a map on a sphere. -/
theorem isSpherical_stars {star : ℕ → List ℕ} (h : ∀ v ∈ S.vertices, IsStar S v (star v))
    {V : Finset ℕ} (hV : ∀ v, v ∈ V ↔ v ∈ S.vertices) :
    IsSpherical (V.val.map fun v => (((star v).map fun u => (v, u) : List (ℕ × ℕ)) :
      Cycle (ℕ × ℕ))) := by
  have hm {v : ℕ} (hv : v ∈ V.val) {x : ℕ × ℕ} :
      x ∈ (((star v).map fun u => (v, u) : List (ℕ × ℕ)) : Cycle (ℕ × ℕ)) ↔
        v = x.1 ∧ x.1 ≠ x.2 ∧ {x.1, x.2} ∈ S.faces :=
    Cycle.mem_coe_iff.trans (h v ((hV v).1 hv)).mem_map
  have hs {x : ℕ × ℕ} (hx : {x.1, x.2} ∈ S.faces) : x.2 ∈ V.val :=
    (hV _).2 (mem_vertices_of_mem hx (by simp))
  refine ⟨?_, Multiset.forall_mem_map_iff.2 fun v hv e => ?_, Multiset.forall_mem_map_iff.2
    fun v hv x hx e => ((hm hv).1 hx).2.1 (congrArg Prod.snd e), Multiset.forall_mem_map_iff.2
    fun v hv x hx => ?_, ?_, ?_⟩
  · rw [Multiset.bind_map, Multiset.nodup_bind]
    refine ⟨fun v hv => (h v ((hV v).1 hv)).1.map (Prod.mk_right_injective v),
      V.nodup.pairwise fun v hv w hw hvw => Multiset.disjoint_left.2 fun hx hx' => hvw ?_⟩
    exact ((hm hv).1 hx).1.trans ((hm hw).1 hx').1.symm
  · obtain ⟨C⟩ := nonempty_cyclicOrder hS ((hV v).1 hv)
    have := (hm hv (x := (v, C.vertex 0))).2
      ⟨rfl, ne_vertex C 0, (mem_faces_link.1 (C.vertex_mem 0)).2.2⟩
    exact Cycle.notMem_nil _ (e ▸ this)
  · obtain ⟨-, h₁, h₂⟩ := (hm hv).1 hx
    exact ⟨_, Multiset.mem_map_of_mem _ (hs h₂),
      (hm (hs h₂)).2 ⟨rfl, h₁.symm, pair_comm x.1 x.2 ▸ h₂⟩⟩
  · simp only [Multiset.forall_mem_map_iff]
    intro s h' v hv x hx hxs w hw y hy
    have hO := mem_of_adjacent (preconnectedSpace hS)
      (O := {v | ∀ u, v ≠ u → {v, u} ∈ S.faces → (v, u) ∈ s}) ((hV v).1 hv)
      (fun u h₁ h₂ => (h' v hv x hx hxs).2 _ ((hm hv).2 ⟨rfl, h₁, h₂⟩)) (fun a b hab ha => ?_)
      ((hV w).1 hw)
    · obtain ⟨rfl, h₁, h₂⟩ := (hm hw).1 hy
      exact hO _ h₁ h₂
    · rcases eq_or_ne a b with rfl | hne
      · exact ha
      have ha' := (hV a).2 (mem_vertices_of_mem hab (by simp))
      have hb := hs (x := (a, b)) hab
      exact fun u h₁ h₂ => (h' b hb (b, a) ((hm hb).2 ⟨rfl, hne.symm, pair_comm a b ▸ hab⟩)
        (h' a ha' (a, b) ((hm ha').2 ⟨rfl, hne, hab⟩) (ha b hne hab)).1).2 _
        ((hm hb).2 ⟨rfl, h₁, h₂⟩)
  · simp only [Multiset.forall_mem_map_iff]
    intro p q h₁ h₂
    obtain ⟨g, hg⟩ := exists_vertex_colouring hS (p := fun v u => p (v, u))
      (q := fun v u => q (v, u))
      (fun v hv C => (h v hv).rel C ((Cycle.chain_map _).1 (h₁ v ((hV v).2 hv))))
      fun v u hvu hf => h₂ v ((hV v).2 (mem_vertices_of_mem hf (by simp))) (v, u)
        ((hm ((hV v).2 (mem_vertices_of_mem hf (by simp)))).2 ⟨rfl, hvu, hf⟩)
    exact ⟨fun x => g x.1, fun v hv x hx =>
      ⟨fun y hy => congrArg g (((hm hv).1 hx).1.symm.trans ((hm hv).1 hy).1),
        hg _ _ ((hm hv).1 hx).2.1 ((hm hv).1 hx).2.2⟩⟩

end Sphere

end FurtherNotions.RTDefect
