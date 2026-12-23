import Canon.Lemmas.Topology.TetrahedralGluing.Region
import Canon.Published2.Pseudomanifold.Boundary
import Canon.Published2.Pseudomanifold.WithBoundary
import Canon.Published2.SimplicialComplex.Generated

/-!
# Named tetrahedra and pseudomanifolds with boundary

The proofs about gluings of tetrahedra name the vertices of the tetrahedra and of the ports, which
are the free triangles of the boundary. `TetrahedralGluing.Patch.IsNamed` says when the names
describe a gluing. It means that the vertex sets of the tetrahedra generate a simplicial complex
that is a pseudomanifold of dimension three with boundary, and that the ports are the triangles of
its boundary.

## Main results

* `Published2.Links.TetrahedralGluing.isNamed_iff`: the two descriptions agree.
-/

open Finset

namespace Published2.Links.TetrahedralGluing

open _root_.TetrahedralGluing Published2.Pseudomanifold Published2.SimplicialComplex

variable {α B U : Type} [DecidableEq U] {v : α → Fin 4 → U} {w : B → Fin 4 → U}

/-- The simplicial complex of a family of tetrahedra with named vertices: a simplex is a nonempty
set of names that all occur at one tetrahedron. -/
def namedComplex (v : α → Fin 4 → U) : PreAbstractSimplicialComplex U :=
  generatedBy (Set.range fun i => univ.image (v i))

/-- The triangle of a face of a tetrahedron lies in that tetrahedron. -/
theorem slotTriangle_subset (f : α × Fin 4) :
    Patch.slotTriangle v w (.inl f) ⊆ univ.image (v f.1) :=
  image_subset_image (subset_univ _)

/-- If the four vertices of a tetrahedron have different names, then two of its faces with the same
triangle of names are equal. -/
theorem eq_of_slotTriangle_eq {i : α} (hv : Function.Injective (v i)) {c d : Fin 4}
    (h : Patch.slotTriangle v w (.inl (i, c)) = Patch.slotTriangle v w (.inl (i, d))) : c = d := by
  by_contra hcd
  have hm : v i c ∈ Patch.slotTriangle v w (.inl (i, d)) :=
    mem_image_of_mem _ (mem_erase.2 ⟨hcd, mem_univ c⟩)
  rw [← h] at hm
  obtain ⟨e, he, hec⟩ := mem_image.1 hm
  exact (mem_erase.1 he).1 (hv hec)

/-- If the four vertices of a tetrahedron have different names, then the triangle of a face has
three names. -/
theorem card_slotTriangle (f : α × Fin 4) (hv : Function.Injective (v f.1)) :
    (Patch.slotTriangle v w (.inl f)).card = 3 := by
  refine (card_image_of_injective _ hv).trans ?_
  rw [card_erase_of_mem (mem_univ _)]
  rfl

/-- A set of three names that all occur at a tetrahedron is the triangle of one of its faces. -/
theorem exists_slotTriangle_eq {i : α} (hv : Function.Injective (v i)) {t : Finset U}
    (ht : t.card = 3) (hti : t ⊆ univ.image (v i)) :
    ∃ c, Patch.slotTriangle v w (.inl (i, c)) = t := by
  obtain ⟨u, hu, hut⟩ : ∃ u ∈ univ.image (v i), u ∉ t := by
    refine exists_mem_notMem_of_card_lt_card ?_
    rw [card_image_of_injective _ hv, ht]
    decide
  obtain ⟨c, -, rfl⟩ := mem_image.1 hu
  refine ⟨c, (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm⟩
  · obtain ⟨d, -, rfl⟩ := mem_image.1 (hti hx)
    refine mem_image_of_mem _ (mem_erase.2 ⟨?_, mem_univ d⟩)
    rintro rfl
    exact hut hx
  · rw [ht, card_slotTriangle (i, c) hv]

/-- The tetrahedra are the simplices of dimension three of their complex. -/
theorem mem_facets_namedComplex (hv : ∀ i, Function.Injective (v i)) {s : Finset U} :
    s ∈ PureComplex.facets (namedComplex v) 3 ↔ ∃ i, univ.image (v i) = s := by
  constructor
  · rintro ⟨⟨-, -, ⟨i, rfl⟩, hs⟩, hc⟩
    refine ⟨i, (eq_of_subset_of_card_le hs ?_).symm⟩
    rw [hc]
    exact card_image_le
  · rintro ⟨i, rfl⟩
    exact ⟨⟨univ_nonempty.image _, _, ⟨i, rfl⟩, subset_rfl⟩, card_image_of_injective _ (hv i)⟩

/-- A set of three names is a triangle of the boundary of the complex of the tetrahedra when it lies
in exactly one tetrahedron. -/
theorem mem_boundary_namedComplex (hv : ∀ i, Function.Injective (v i)) {t : Finset U}
    (ht : t.card = 3) :
    t ∈ boundary (namedComplex v) 3 ↔ ∃! s, (∃ i, univ.image (v i) = s) ∧ t ⊆ s := by
  have key (t s : Finset U) : s ∈ namedComplex v ∧ t ⊆ s ∧ s.card = 3 + 1 ↔
      (∃ i, univ.image (v i) = s) ∧ t ⊆ s := by
    rw [← mem_facets_namedComplex hv]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  constructor
  · rintro ⟨-, t', -, htt, ht', h⟩
    obtain rfl := eq_of_subset_of_card_le htt (by omega)
    exact (existsUnique_congr (key t)).1 h
  · intro h
    have h' := (existsUnique_congr (key t)).2 h
    obtain ⟨s, hs, -⟩ := h'
    have hne : t.Nonempty := card_pos.1 (by omega)
    exact ⟨hne, t, (namedComplex v).isRelLowerSet_faces hs.1 |>.2 hs.2.1 hne, subset_rfl, ht,
      (existsUnique_congr (key t)).2 h⟩

/-- **Names describe a gluing exactly when the tetrahedra form a pseudomanifold and the ports are
the triangles of its boundary.** This holds for every family of tetrahedra `v` and of ports `w` with
named vertices. The names at a tetrahedron and at a port have to be different, and different
tetrahedra have different sets of names. -/
theorem isNamed_iff :
    Patch.IsNamed v w ↔
      (∀ i, Function.Injective (v i)) ∧ (∀ b, Set.InjOn (w b) {c | c ≠ 3}) ∧
        Function.Injective (fun i => univ.image (v i)) ∧
        IsPseudomanifoldWithBoundary (namedComplex v) 3 ∧
        Set.BijOn (portTriangle w) Set.univ {t ∈ boundary (namedComplex v) 3 | t.card = 3} := by
  have hport (b : B) : portTriangle w b = Patch.slotTriangle v w (.inr b) := rfl
  constructor
  · intro h
    have hv := h.injective
    have hunique (f g : α × Fin 4) (x : α × Fin 4 ⊕ B) (hf : .inl f ≠ x) (hg : .inl g ≠ x)
        (hfx : Patch.slotTriangle v w (.inl f) = Patch.slotTriangle v w x)
        (hgx : Patch.slotTriangle v w (.inl g) = Patch.slotTriangle v w x) : f = g :=
      Sum.inl_injective (h.other_unique x _ _ hf hg hfx hgx)
    refine ⟨hv, h.injOn_port, fun i j => h.eq_of_image_eq i j, ⟨fun s hs => ?_, fun r hr => ?_⟩,
      ⟨fun b _ => ?_, fun b _ b' _ => h.port_injective b b', ?_⟩⟩
    · obtain ⟨-, -, ⟨i, rfl⟩, hsi⟩ := hs
      exact ⟨_, (mem_facets_namedComplex hv).2 ⟨i, rfl⟩, hsi⟩
    · by_contra! hlt
      obtain ⟨S, hS, hS3⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.1 (hS3.trans (by norm_num))
      have hslot (s : Finset U) (hs : s ∈ ({a, b, c} : Set (Finset U))) :
          ∃ f : α × Fin 4, univ.image (v f.1) = s ∧ Patch.slotTriangle v w (.inl f) = r := by
        obtain ⟨hs, hrs⟩ := hS hs
        obtain ⟨i, rfl⟩ := (mem_facets_namedComplex hv).1 hs
        obtain ⟨d, hd⟩ := exists_slotTriangle_eq (w := w) (hv i) hr.2 hrs
        exact ⟨(i, d), rfl, hd⟩
      obtain ⟨f, rfl, hf⟩ := hslot a (by simp)
      obtain ⟨g, rfl, hg⟩ := hslot b (by simp)
      obtain ⟨k, rfl, hk⟩ := hslot c (by simp)
      exact hbc (congrArg (fun x : α × Fin 4 => univ.image (v x.1)) (hunique g k (.inl f)
        (fun e => hab (by rw [Sum.inl_injective e])) (fun e => hac (by rw [Sum.inl_injective e]))
        (hg.trans hf.symm) (hk.trans hf.symm)))
    · obtain ⟨y, hy, hyb⟩ := h.exists_other (.inr b)
      obtain f | b' := y
      · have hc := card_slotTriangle (w := w) f (hv f.1)
        rw [hyb] at hc
        refine ⟨(mem_boundary_namedComplex hv hc).2 ⟨univ.image (v f.1), ⟨⟨f.1, rfl⟩, ?_⟩, ?_⟩, hc⟩
        · exact hyb ▸ slotTriangle_subset f
        · rintro - ⟨⟨j, rfl⟩, hj⟩
          obtain ⟨d, hd⟩ := exists_slotTriangle_eq (w := w) (hv j) hc hj
          rw [← hunique (j, d) f (.inr b) (by simp) (by simp) hd hyb]
      · exact absurd (congrArg Sum.inr (h.port_injective _ _ hyb)) hy
    · rintro t ⟨ht, hc⟩
      obtain ⟨-, ⟨⟨i, rfl⟩, hti⟩, hi⟩ := (mem_boundary_namedComplex hv hc).1 ht
      obtain ⟨c, hct⟩ := exists_slotTriangle_eq (w := w) (hv i) hc hti
      obtain ⟨y, hy, hyc⟩ := h.exists_other (.inl (i, c))
      obtain ⟨j, d⟩ | b := y
      · have hj : univ.image (v j) = univ.image (v i) :=
          hi _ ⟨⟨j, rfl⟩, by
            rw [← hct, ← hyc]
            exact slotTriangle_subset (j, d)⟩
        obtain rfl := h.eq_of_image_eq _ _ hj
        rw [eq_of_slotTriangle_eq (hv j) hyc] at hy
        exact absurd rfl hy
      · exact ⟨b, Set.mem_univ b, hyc.trans hct⟩
  · rintro ⟨hv, hw, hinj, hK, hB⟩
    have hface (f : α × Fin 4) :
        Patch.slotTriangle v w (.inl f) ∈ PureComplex.ridges (namedComplex v) 3 :=
      ⟨⟨_, (mem_facets_namedComplex hv).2 ⟨f.1, rfl⟩, slotTriangle_subset f⟩,
        card_slotTriangle f (hv f.1)⟩
    have heq (f g : α × Fin 4) (hi : univ.image (v f.1) = univ.image (v g.1))
        (h : Patch.slotTriangle v w (.inl f) = Patch.slotTriangle v w (.inl g)) : f = g := by
      obtain ⟨i, c⟩ := f
      obtain ⟨j, d⟩ := g
      obtain rfl := hinj hi
      rw [eq_of_slotTriangle_eq (hv i) h]
    have hpp (b b' : B) (h : Patch.slotTriangle v w (.inr b) = Patch.slotTriangle v w (.inr b')) :
        b = b' := hB.injOn (Set.mem_univ b) (Set.mem_univ b') h
    have hpf (b : B) (f g : α × Fin 4)
        (hf : Patch.slotTriangle v w (.inl f) = Patch.slotTriangle v w (.inr b))
        (hg : Patch.slotTriangle v w (.inl g) = Patch.slotTriangle v w (.inr b)) : f = g := by
      obtain ⟨hb, hc⟩ := hB.mapsTo (Set.mem_univ b)
      refine heq f g (((mem_boundary_namedComplex hv hc).1 hb).unique ⟨⟨f.1, rfl⟩, ?_⟩
        ⟨⟨g.1, rfl⟩, ?_⟩) (hf.trans hg.symm)
      · exact (hport b).trans hf.symm ▸ slotTriangle_subset f
      · exact (hport b).trans hg.symm ▸ slotTriangle_subset g
    refine ⟨hv, hw, fun i j h => hinj h, fun x => ?_, fun x y z hy hz hyx hzx => ?_, hpp⟩
    · obtain f | b := x
      · by_cases ht : Patch.slotTriangle v w (.inl f) ∈ boundary (namedComplex v) 3
        · obtain ⟨b, -, hb⟩ := hB.surjOn ⟨ht, card_slotTriangle f (hv f.1)⟩
          exact ⟨.inr b, by simp, hb⟩
        · rw [mem_boundary_namedComplex hv (card_slotTriangle f (hv f.1))] at ht
          obtain ⟨i, hi, hif⟩ : ∃ i, Patch.slotTriangle v w (.inl f) ⊆ univ.image (v i) ∧
              i ≠ f.1 := by
            by_contra! hall
            refine ht ⟨_, ⟨⟨f.1, rfl⟩, slotTriangle_subset f⟩, ?_⟩
            rintro - ⟨⟨j, rfl⟩, hj⟩
            rw [hall j hj]
          obtain ⟨c, hc⟩ := exists_slotTriangle_eq (w := w) (hv i)
            (card_slotTriangle f (hv f.1)) hi
          exact ⟨.inl (i, c), fun e => hif (congrArg Prod.fst (Sum.inl_injective e)), hc⟩
      · obtain ⟨hb, hc⟩ := hB.mapsTo (Set.mem_univ b)
        obtain ⟨-, ⟨⟨i, rfl⟩, hi⟩, -⟩ := (mem_boundary_namedComplex hv hc).1 hb
        obtain ⟨c, hc⟩ := exists_slotTriangle_eq (w := w) (hv i) hc hi
        exact ⟨.inl (i, c), by simp, hc⟩
    · by_contra hyz
      obtain f | b := x <;> obtain g | b' := y <;> obtain k | b'' := z
      · have h3 : ({univ.image (v f.1), univ.image (v g.1), univ.image (v k.1)} :
            Set (Finset U)).encard = 3 := by
          refine Set.encard_eq_three.2
            ⟨_, _, _, fun e => hy ?_, fun e => hz ?_, fun e => hyz ?_, rfl⟩
          · rw [heq f g e hyx.symm]
          · rw [heq f k e hzx.symm]
          · rw [heq g k e (hyx.trans hzx.symm)]
        refine absurd (h3.symm.trans_le ((Set.encard_le_encard ?_).trans
          (hK.encard_facets_le _ (hface f)))) (by norm_num)
        rintro - (rfl | rfl | rfl)
        · exact ⟨(mem_facets_namedComplex hv).2 ⟨_, rfl⟩, slotTriangle_subset f⟩
        · exact ⟨(mem_facets_namedComplex hv).2 ⟨_, rfl⟩, hyx ▸ slotTriangle_subset g⟩
        · exact ⟨(mem_facets_namedComplex hv).2 ⟨_, rfl⟩, hzx ▸ slotTriangle_subset k⟩
      · exact hy (congrArg Sum.inl (hpf b'' g f (hyx.trans hzx.symm) hzx.symm))
      · exact hz (congrArg Sum.inl (hpf b' k f (hzx.trans hyx.symm) hyx.symm))
      · exact hyz (congrArg Sum.inr (hpp _ _ (hyx.trans hzx.symm)))
      · exact hyz (congrArg Sum.inl (hpf b g k hyx hzx))
      · exact hz (congrArg Sum.inr (hpp _ _ hzx))
      · exact hy (congrArg Sum.inr (hpp _ _ hyx))
      · exact hy (congrArg Sum.inr (hpp _ _ hyx))

end Published2.Links.TetrahedralGluing
