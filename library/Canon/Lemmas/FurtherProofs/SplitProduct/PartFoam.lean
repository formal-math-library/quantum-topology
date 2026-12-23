/-
The foam of some triangles of a foam that share no point with the others.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.FoamUnion

/-!
# Parts of foams

Triangles of a decorated foam in space that share no vertex with the remaining ones make a
decorated foam in space by themselves, with the same cyclic orders, thicknesses and decorations.

* `FurtherProofs.SplitProduct.IsPart`: the triangles share no vertex with the others.
* `FurtherProofs.SplitProduct.IsPart.foam`: their foam.
* `FurtherProofs.SplitProduct.IsPart.isTransport`: it sits in the given foam.
* `FurtherProofs.SplitProduct.IsPart.isEmbedded`: it lies in space when the given foam does.
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation

variable {α : Type} [DecidableEq α] {M : DecoratedFoam α} {n : ℕ}
  {ι : Fin n → Fin M.numTriangles}

/-- The triangles share no vertex with the others. -/
structure IsPart (M : DecoratedFoam α) (ι : Fin n → Fin M.numTriangles) : Prop where
  /-- They are listed once. -/
  injective : Function.Injective ι
  /-- A triangle with one of their vertices is one of them. -/
  full : ∀ t k t' k', M.vertex t' k' = M.vertex (ι t) k → t' ∈ Set.range ι

namespace IsPart

variable (h : IsPart M ι)
include h

/-- A side along the edge of one of their sides is one of theirs. -/
theorem mem_of_edge_eq {t : Fin n} {k : Fin 3} {s : M.toFoam.Side}
    (e : edge M.vertex s = edge M.vertex (ι t, k)) : s.1 ∈ Set.range ι := by
  rcases Sym2.eq_iff.1 e with ⟨e', -⟩ | ⟨e', -⟩
  · exact h.full t k s.1 s.2 e'
  · exact h.full t (k + 1) s.1 s.2 e'

/-- The cyclic order stays among them. -/
theorem prev_mem (s : Fin n × Fin 3) : (M.prev (ι s.1, s.2)).1 ∈ Set.range ι := by
  by_cases hb : IsBinding M.vertex (ι s.1, s.2)
  · exact h.mem_of_edge_eq (M.prev_of_binding _ hb).1
  · rw [M.prev_of_not_binding _ hb]
    exact ⟨s.1, rfl⟩

/-- Their cyclic order. -/
noncomputable def next (s : Fin n × Fin 3) : Fin n × Fin 3 :=
  ((h.prev_mem s).choose, (M.prev (ι s.1, s.2)).2)

theorem next_spec (s : Fin n × Fin 3) :
    M.prev (ι s.1, s.2) = (ι (h.next s).1, (h.next s).2) :=
  Prod.ext (h.prev_mem s).choose_spec.symm rfl

theorem isTransport_vertex : IsTransport (M.vertex ∘ ι) h.next M.vertex M.prev ι id :=
  ⟨h.injective, Function.injective_id, fun _ _ => rfl, h.next_spec⟩

theorem isFull {v : α} (hv : v ∈ points (M.vertex ∘ ι)) : IsFull M.vertex ι id v := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  rintro t' ⟨k', e⟩
  exact h.full t k t' k' e

theorem card_sides (s : Fin n × Fin 3) :
    (sidesAlong M.vertex (ι s.1, s.2)).card = (sidesAlong (M.vertex ∘ ι) s).card :=
  h.isTransport_vertex.card_sidesAlong_map (Sym2.mem_mk_left _ _)
    (h.isFull (vertex_mem_points _ s.1 s.2))

theorem isBinding_iff (s : Fin n × Fin 3) :
    IsBinding M.vertex (ι s.1, s.2) ↔ IsBinding (M.vertex ∘ ι) s := by
  rw [IsBinding, IsBinding, h.card_sides]

theorem isBoundary_iff (s : Fin n × Fin 3) :
    IsBoundary M.vertex (ι s.1, s.2) ↔ IsBoundary (M.vertex ∘ ι) s := by
  rw [IsBoundary, IsBoundary, h.card_sides]

theorem isRegular_iff (s : Fin n × Fin 3) :
    Triangulation.IsRegular M.vertex (ι s.1, s.2) ↔
      Triangulation.IsRegular (M.vertex ∘ ι) s := by
  unfold Triangulation.IsRegular
  rw [h.card_sides]

theorem isThick_iff (s : Fin n × Fin 3) :
    IsThick M.vertex M.prev (ι s.1, s.2) ↔ IsThick (M.vertex ∘ ι) h.next s := by
  unfold IsThick
  rw [h.isBinding_iff, h.next_spec, h.next_spec]
  rfl

/-- Neighbours among them are neighbours. -/
theorem regularAdj_map {t u : Fin n} (ha : RegularAdj (M.vertex ∘ ι) t u) :
    RegularAdj M.vertex (ι t) (ι u) := by
  obtain ⟨hne, k, k', he, hr⟩ := ha
  exact ⟨h.injective.ne hne, k, k', he, (h.isRegular_iff (t, k)).2 hr⟩

/-- Their facets among those of the foam. -/
def facetMap : Facet (M.vertex ∘ ι) → Facet M.vertex :=
  Quot.lift (fun t => facetOf M.vertex (ι t)) fun _ _ ha => Quot.sound (h.regularAdj_map ha)

omit h in
/-- The cyclic orders at a full point are compatible when they are in the big triangulation. -/
theorem compatible_of_map {β : Type} [DecidableEq β] {T T' : ℕ} {vertex : Fin T → Fin 3 → β}
    {next : Fin T × Fin 3 → Fin T × Fin 3} {vertex' : Fin T' → Fin 3 → β}
    {next' : Fin T' × Fin 3 → Fin T' × Fin 3} {ι : Fin T → Fin T'}
    (h : IsTransport vertex next vertex' next' ι id) {v : β} (hfull : IsFull vertex' ι id v)
    (hv : IsCompatibleAt vertex' next' v) : IsCompatibleAt vertex next v := by
  have hn : Nat.card (neighbours vertex v) = Nat.card (neighbours vertex' v) := by
    have e := h.neighbours_map hfull
    rw [Set.image_id] at e
    exact congrArg (fun s : Set β => Nat.card s) e.symm
  have ht : (Finset.univ.filter fun t => ∃ k, vertex' t k = v) =
      (Finset.univ.filter fun t => ∃ k, vertex t k = v).image ι := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨t, rfl⟩ := hfull t' ⟨k, hk⟩
      exact ⟨t, ⟨k, (h.vertex_eq t k).symm.trans hk⟩, rfl⟩
    · rintro ⟨t, ⟨k, hk⟩, rfl⟩
      exact ⟨k, (h.vertex_eq t k).trans hk⟩
  have hpt : ∀ d, dartPoint vertex' (mapDart ι d) = dartPoint vertex d := h.dartPoint_map
  let e : {d : (Fin T × Fin 3) × Bool // dartPoint vertex d = v} ≃
      {d : (Fin T' × Fin 3) × Bool // dartPoint vertex' d = v} :=
    Equiv.ofBijective (fun d => ⟨mapDart ι d.1, (hpt d.1).trans d.2⟩)
      ⟨fun a b hab => by
        obtain ⟨hab, hb⟩ := Prod.ext_iff.1 (congrArg Subtype.val hab)
        exact Subtype.ext
          (Prod.ext (Prod.ext (h.inj_index (Prod.ext_iff.1 hab).1) (Prod.ext_iff.1 hab).2) hb),
      fun d => by
        obtain ⟨⟨⟨t', k⟩, b⟩, hd⟩ := d
        have hr : v ∈ Set.range (vertex' t') := by
          cases b
          · exact ⟨k + 1, hd⟩
          · exact ⟨k, hd⟩
        obtain ⟨t, rfl⟩ := hfull t' hr
        exact ⟨⟨((t, k), b), (hpt ((t, k), b)).symm.trans hd⟩, rfl⟩⟩
  have hend : ∀ d : (Fin T × Fin 3) × Bool, dartPoint vertex d = v →
      v ∈ edge vertex (otherCorner d).1 := by
    rintro ⟨⟨t, k⟩, _ | _⟩ rfl <;> simp [otherCorner, dartPoint, edge, tail, head]
  have hf : Nat.card (LinkFace vertex next v) = Nat.card (LinkFace vertex' next' v) := by
    refine Nat.card_congr (Quot.congr e fun a b => ?_)
    show TurnsTo vertex next (otherCorner a.1) b.1 ↔
      TurnsTo vertex' next' (otherCorner (mapDart ι a.1)) (mapDart ι b.1)
    rw [IsTransport.otherCorner_map]
    exact (h.turnsTo_map (hend _ a.2) hfull).symm
  unfold IsCompatibleAt at hv ⊢
  rw [hf, hn, hv, ht, Finset.card_image_of_injective _ h.inj_index]

/-- The decorated foam of the triangles. -/
@[reducible]
noncomputable def foam : DecoratedFoam α where
  numTriangles := n
  vertex := M.vertex ∘ ι
  prev := h.next
  vertex_injective t := M.vertex_injective (ι t)
  triangle_injective := M.triangle_injective.comp h.injective
  sides_le s := by rw [← h.card_sides]; exact M.sides_le _
  regular_opposite s s' hne he hr :=
    M.regular_opposite (ι s.1, s.2) (ι s'.1, s'.2)
      (fun e => hne (Prod.ext (h.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2)) he
      ((h.isRegular_iff s).2 hr)
  prev_of_not_binding s hs := by
    have e := (h.next_spec s).symm.trans
      (M.prev_of_not_binding _ (mt (h.isBinding_iff s).1 hs))
    exact Prod.ext (h.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e :).2
  prev_of_binding s hs := by
    obtain ⟨h1, h2, h3⟩ := M.prev_of_binding _ ((h.isBinding_iff s).2 hs)
    rw [h.next_spec] at h1 h2 h3
    rw [h.next_spec, h.next_spec] at h3
    refine ⟨h1, fun e => h2 (by rw [e]), ?_⟩
    exact Prod.ext (h.injective (Prod.ext_iff.1 h3).1) (Prod.ext_iff.1 h3 :).2
  exists_thick s hs := by
    have := M.exists_thick _ ((h.isBinding_iff s).2 hs)
    rw [h.next_spec, h.next_spec] at this
    exact this.imp (h.isThick_iff _).1 fun p => p.imp (h.isThick_iff _).1 (h.isThick_iff _).1
  thickness f := M.thickness (h.facetMap f)
  thickness_pos f := M.thickness_pos _
  flow s hs := by
    have := M.flow _ ((h.isThick_iff s).2 hs)
    rw [h.next_spec, h.next_spec] at this
    exact this
  link v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    have hp := vertex_mem_points (M.vertex ∘ ι) t k
    obtain ⟨f⟩ := h.isTransport_vertex.exists_link_iso (h.isFull hp)
    exact (M.link _ (vertex_mem_points M.vertex (ι t) k)).imp (fun hh => hh.of_iso f.symm)
      fun hh => hh.of_iso f.symm
  compatible v hv := by
    obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
    exact compatible_of_map h.isTransport_vertex (h.isFull (vertex_mem_points _ t k))
      (M.compatible _ (vertex_mem_points M.vertex (ι t) k))
  decoration f := M.decoration (h.facetMap f)

theorem isTransport : IsTransport h.foam.vertex h.foam.prev M.vertex M.prev ι id :=
  h.isTransport_vertex

/-- A part of a foam in space lies in space. -/
theorem isEmbedded {place : α → Space} (hM : M.toFoam.IsEmbedded place) :
    h.foam.toFoam.IsEmbedded place := by
  refine ⟨hM.1.mono fun v hv => ?_, fun t => hM.2.1 (ι t), fun t u => hM.2.2.1 (ι t) (ι u),
    fun s hs => ?_⟩
  · obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    exact Finset.mem_coe.2 (vertex_mem_points M.vertex (ι t) k)
  · have := hM.2.2.2 _ ((h.isThick_iff s).2 hs)
    simp only [tail, head] at this ⊢
    rw [h.next_spec, h.next_spec] at this
    exact this

end IsPart

end FurtherProofs.SplitProduct
