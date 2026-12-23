import Canon.Lemmas.Links2.Proofs.NormalPattern.Complex
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector
import Canon.ThreeDIndex.NormalSurface

/-!
# Normal surfaces in closed complexes of tetrahedra

A closed complex of tetrahedra, one in which every triangle lies in two tetrahedra, is a
triangulation by glued tetrahedra. Its reduced patterns are the closed normal surfaces of the
triangulation, with the same coordinates, the same points on every edge and the same Euler
characteristic.

## Main results

* `Published2.Links.NormalPattern.IsGluing`: a triangulation by glued tetrahedra is a given complex;
  `Published2.Links.NormalPattern.exists_isGluing`: every closed complex has one.
* `Published2.Links.NormalPattern.IsGluing.surface`: the normal surface of admissible coordinates;
  `Published2.Links.NormalPattern.IsGluing.exists_surface_eq`: all normal surfaces are surfaces of
  reduced patterns.
* `Published2.Links.NormalPattern.IsGluing.eulerChar_surface`: Euler characteristics agree.
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

open TuraevViro (TetEdge GluedTetrahedra)
open TuraevViro.GluedTetrahedra (faceArcs pairType)

variable {V : Type*} [LinearOrder V]

/-- The seven parts that discs cut off from a tetrahedron with vertices in increasing order: the
vertices, and the edges at the least one. -/
theorem discParts_image {v : Fin 4 → V} (hv : StrictMono v) : discParts (univ.image v) =
    (univ.image fun a => ({a} : Finset (Fin 4)).image v) ∪
      univ.image fun j : Fin 3 => ({0, j.succ} : Finset (Fin 4)).image v := by
  have h : univ.image v = {v 0, v 1, v 2, v 3} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  rw [h, discParts_four (hv (by decide)) (hv (by decide)) (hv (by decide))]
  ext U
  simp [Fin.exists_fin_succ, eq_comm, or_assoc, image_insert]

/-- A sum over the parts of a tetrahedron. -/
theorem sum_discParts {v : Fin 4 → V} (hv : StrictMono v) (g : Finset V → ℕ)
    (p : Finset V → Prop) [DecidablePred p] : ∑ U ∈ discParts (univ.image v) with p U, g U =
      (∑ a with p (({a} : Finset (Fin 4)).image v), g (({a} : Finset (Fin 4)).image v)) +
        ∑ j : Fin 3 with p (({0, j.succ} : Finset (Fin 4)).image v),
          g (({0, j.succ} : Finset (Fin 4)).image v) := by
  have hi := image_injective hv.injective
  simp only [sum_filter]
  rw [discParts_image hv, sum_union, sum_image, sum_image]
  · intro j _ k _ h
    exact (by decide : ∀ j k : Fin 3, ({0, j.succ} : Finset (Fin 4)) = {0, k.succ} → j = k) j k
      (hi h)
  · intro a _ b _ h
    exact singleton_injective (hi h)
  · rw [disjoint_left]
    intro U h₁ h₂
    obtain ⟨a, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨j, -, h⟩ := mem_image.1 h₂
    exact (by decide : ∀ (a : Fin 4) (j : Fin 3), ({0, j.succ} : Finset (Fin 4)) ≠ {a}) a j (hi h)

/-- The points that coordinates leave on an edge of a tetrahedron. -/
theorem crossing_image {v : Fin 4 → V} (hv : StrictMono v) (w : Finset V → Finset V → ℕ)
    (e : TetEdge) : crossing w (univ.image v) (e.1.image v) =
      (∑ a ∈ e.1, w (univ.image v) (({a} : Finset (Fin 4)).image v)) +
        ∑ j : Fin 3 with j ≠ e.parameterIndex,
          w (univ.image v) (({0, j.succ} : Finset (Fin 4)).image v) := by
  rw [crossing, sum_discParts hv]
  simp only [← image_inter _ _ hv.injective, card_image_of_injective _ hv.injective]
  have h : ∀ e : TetEdge, (univ.filter fun a => (({a} : Finset (Fin 4)) ∩ e.1).card = 1) = e.1 ∧
      ∀ j : Fin 3, (({0, j.succ} : Finset (Fin 4)) ∩ e.1).card = 1 ↔ j ≠ e.parameterIndex := by
    decide +kernel
  rw [(h e).1, filter_congr fun j _ => (h e).2 j]

/-- The arcs that coordinates leave round a corner of a face of a tetrahedron. -/
theorem arcCount_image {v : Fin 4 → V} (hv : StrictMono v) (w : Finset V → Finset V → ℕ)
    {b c : Fin 4} (hbc : c ≠ b) :
    arcCount w (univ.image v) ((univ.erase b).image v) (v c) =
      w (univ.image v) (({c} : Finset (Fin 4)).image v) +
        w (univ.image v) (({0, (pairType b c).succ} : Finset (Fin 4)).image v) := by
  have hs : ({v c} : Finset V) = ({c} : Finset (Fin 4)).image v := rfl
  have he : ((univ.erase b).image v).erase (v c) = ((univ.erase b).erase c).image v :=
    (image_erase hv.injective _ _).symm
  rw [arcCount, sum_discParts hv]
  simp only [← image_inter _ _ hv.injective, he, hs, (image_injective hv.injective).eq_iff]
  have h : ∀ b c : Fin 4, c ≠ b →
      (univ.filter fun a => ({a} : Finset (Fin 4)) ∩ univ.erase b = {c} ∨
        ({a} : Finset (Fin 4)) ∩ univ.erase b = (univ.erase b).erase c) = {c} ∧
      (univ.filter fun j : Fin 3 => ({0, j.succ} : Finset (Fin 4)) ∩ univ.erase b = {c} ∨
        ({0, j.succ} : Finset (Fin 4)) ∩ univ.erase b = (univ.erase b).erase c) =
          {pairType b c} := by
    unfold pairType
    decide +kernel
  rw [(h b c hbc).1, (h b c hbc).2, sum_singleton, sum_singleton]

/-- The number of discs that coordinates put in a tetrahedron. -/
theorem sum_discParts_image {v : Fin 4 → V} (hv : StrictMono v) (w : Finset V → Finset V → ℕ) :
    ∑ U ∈ discParts (univ.image v), w (univ.image v) U =
      (∑ a, w (univ.image v) (({a} : Finset (Fin 4)).image v)) +
        ∑ j : Fin 3, w (univ.image v) (({0, j.succ} : Finset (Fin 4)).image v) := by
  simpa using sum_discParts hv (w (univ.image v)) fun _ => True

/-- A triangle of a tetrahedron is the side opposite to one of its vertices. -/
theorem exists_eq_image_erase {v : Fin 4 → V} (hv : StrictMono v) {F : Finset V} (hF : F.card = 3)
    (h : F ⊆ univ.image v) : ∃ a, F = (univ.erase a).image v := by
  obtain ⟨x, hx, hxF⟩ := exists_mem_notMem_of_card_lt_card (s := F) (t := univ.image v) (by
    rw [hF, card_image_of_injective _ hv.injective]; simp)
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  refine ⟨a, eq_of_subset_of_card_le (fun y hy => ?_) ?_⟩
  · obtain ⟨b, -, rfl⟩ := mem_image.1 (h hy)
    exact mem_image_of_mem _ (mem_erase.2 ⟨fun e => hxF (e ▸ hy), mem_univ b⟩)
  · rw [card_image_of_injective _ hv.injective, card_erase_of_mem (mem_univ a), hF]
    simp

variable {M : Type*} [TopologicalSpace M]

/-- Twice the arcs of a normal surface on a side of a tetrahedron: the points on its three edges. -/
theorem two_mul_sum_faceArcs {T : GluedTetrahedra M} (S : T.NormalSurface) (t : T.Tet)
    (b : Fin 4) : 2 * ∑ c with c ≠ b, faceArcs S.tri S.quad t b c =
      ∑ e : TetEdge with b ∉ e.1, S.weightAt t e := by
  rw [sum_congr rfl fun e he => S.weightAt_eq_faceArcs t e b (mem_filter.1 he).2, mul_sum,
    sum_comm' (t' := {c | c ≠ b}) (s' := fun c => {e : TetEdge | b ∉ e.1 ∧ c ∈ e.1}) (by
      simp only [mem_filter, mem_univ, true_and]
      exact fun e c => ⟨fun hc => ⟨hc, fun hcb => hc.1 (hcb ▸ hc.2)⟩, fun hc => hc.1⟩)]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_const, smul_eq_mul, (by decide : ∀ b c : Fin 4, c ≠ b →
    #{e : TetEdge | b ∉ e.1 ∧ c ∈ e.1} = 2) b c (mem_filter.1 hc).2]

/-- The tetrahedra of `T`, with their vertices in increasing order, are those of the complex `K`,
and only equal vertices are glued: `v t a` is the vertex `a` of the tetrahedron `t`. -/
structure IsGluing (T : GluedTetrahedra M) (K : Canon.TetraComplex V) (v : T.Tet → Fin 4 → V) :
    Prop where
  strictMono : ∀ t, StrictMono (v t)
  bijOn : Set.BijOn (fun t => univ.image (v t)) Set.univ (K.tets : Set (Finset V))
  perm : ∀ f b, b ≠ (T.side (f, false)).2 →
    v (T.side (f, true)).1 (T.perm f b) = v (T.side (f, false)).1 b

variable {T : GluedTetrahedra M} {K : Canon.TetraComplex V} {v : T.Tet → Fin 4 → V}

namespace IsGluing

variable (h : IsGluing T K v)
include h

/-- The vertices of a tetrahedron span a tetrahedron of the complex. -/
theorem mem_tets (t : T.Tet) : univ.image (v t) ∈ K.tets :=
  h.bijOn.mapsTo (Set.mem_univ t)

/-- Glued edges have the same ends. -/
theorem image_eq_of_edgeStep {x y : T.Tet × TetEdge} (hxy : T.EdgeStep x y) :
    x.2.1.image (v x.1) = y.2.1.image (v y.1) := by
  obtain ⟨f, hx, hs, hy, hyx⟩ := hxy
  rw [hyx, image_image, hy, hx]
  exact image_congr fun b hb => (h.perm f b fun e => hs (e ▸ hb)).symm

/-- The triangle on the two sides of a face. -/
theorem image_side (f : T.Face) :
    (univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1) =
      (univ.erase (T.side (f, true)).2).image (v (T.side (f, true)).1) := by
  rw [show univ.erase (T.side (f, true)).2 = (univ.erase (T.side (f, false)).2).image (T.perm f) by
    rw [image_erase (T.perm f).injective, image_univ_equiv, T.perm_apex], image_image]
  exact image_congr fun b hb => (h.perm f b (mem_erase.1 hb).1).symm

/-- Sides of one tetrahedron that are the same triangle are equal. -/
theorem side_injective {t : T.Tet} {a b : Fin 4}
    (hab : (univ.erase a).image (v t) = (univ.erase b).image (v t)) : a = b := by
  have h₂ : a ∉ univ.erase b := by
    rw [← image_injective (h.strictMono _).injective hab]
    exact notMem_erase _ _
  simpa using h₂

/-- The two sides of a face belong to different tetrahedra. -/
theorem fst_side_ne (f : T.Face) : (T.side (f, true)).1 ≠ (T.side (f, false)).1 := fun e => by
  have key := h.image_side f
  rw [e] at key
  simpa using T.side.injective (Prod.ext e (h.side_injective key).symm)

/-- Across a side of a tetrahedron lies another tetrahedron, with the same triangle and, in the
triangulation, the same edges. -/
theorem exists_neighbour (t : T.Tet) (a : Fin 4) : ∃ t', t' ≠ t ∧
    (univ.erase a).image (v t) ⊆ univ.image (v t') ∧ ∀ e : TetEdge, a ∉ e.1 →
      ∃ e' : TetEdge, e'.1.image (v t') = e.1.image (v t) ∧ T.edge t' e' = T.edge t e := by
  obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (t, a)
  have key := h.image_side f
  have hne := h.fst_side_ne f
  have hedge : ∀ e : TetEdge, (T.side (f, false)).2 ∉ e.1 → ∀ e' : TetEdge,
      e'.1 = e.1.image (T.perm f) → e'.1.image (v (T.side (f, true)).1) =
        e.1.image (v (T.side (f, false)).1) ∧
      T.edge (T.side (f, true)).1 e' = T.edge (T.side (f, false)).1 e := fun e he e' h' =>
    have hs : T.EdgeStep ((T.side (f, false)).1, e) ((T.side (f, true)).1, e') :=
      ⟨f, rfl, he, rfl, h'⟩
    ⟨(h.image_eq_of_edgeStep hs).symm, (Quot.sound hs).symm⟩
  cases b <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hf
  · refine ⟨_, hne, key.subset.trans (image_subset_image (subset_univ _)), fun e he => ?_⟩
    exact ⟨⟨e.1.image (T.perm f), by rw [card_image_of_injective _ (T.perm f).injective, e.2]⟩,
      hedge e he _ rfl⟩
  · refine ⟨_, hne.symm, key.symm.subset.trans (image_subset_image (subset_univ _)), fun e he => ?_⟩
    let e' : TetEdge := ⟨e.1.image (T.perm f).symm, by
      rw [card_image_of_injective _ (T.perm f).symm.injective, e.2]⟩
    have := hedge e' (fun h' => he ?_) e (by simp [e', image_image])
    · exact ⟨e', this.1.symm, this.2.symm⟩
    · obtain ⟨b, hb, hb'⟩ := mem_image.1 h'
      rwa [← T.perm_apex f, ← hb', Equiv.apply_symm_apply]

/-- In a complex in which a triangle lies in at most two tetrahedra, these are the two on its
sides. -/
theorem tetsAt_eq (hK : K.IsPseudoManifold) {t t' : T.Tet} (htt' : t' ≠ t) {F : Finset V}
    (hF : F.card = 3) (ht : F ⊆ univ.image (v t)) (ht' : F ⊆ univ.image (v t')) :
    K.tetsAt F = {univ.image (v t), univ.image (v t')} := by
  refine (eq_of_subset_of_card_le ?_ ?_).symm
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_filter.2 ⟨h.mem_tets t, ht⟩, mem_filter.2 ⟨h.mem_tets t', ht'⟩⟩
  · rw [card_pair fun e => htt' (h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) e.symm)]
    exact hK.card_tetsAt_le F (K.mem_triangles.2 ⟨_, h.mem_tets t, ht, hF⟩)

/-- Edges of tetrahedra with the same ends are the same edge of the triangulation. -/
theorem edge_eq (hK : K.IsPseudoManifold) {t t' : T.Tet} {e e' : TetEdge}
    (hee' : e.1.image (v t) = e'.1.image (v t')) : T.edge t e = T.edge t' e' := by
  classical
  let d : Finset V → ZMod 2 := fun u => if ∃ s : T.Tet, ∃ c : TetEdge, univ.image (v s) = u ∧
    c.1.image (v s) = e.1.image (v t) ∧ T.edge s c = T.edge t e then 1 else 0
  have hcard : (e.1.image (v t)).card = 2 := by
    rw [card_image_of_injective _ (h.strictMono t).injective, e.2]
  have hsub : ∀ (s : T.Tet) (c : TetEdge), c.1.image (v s) ⊆ univ.image (v s) := fun s c =>
    image_subset_image (subset_univ _)
  have hd : ∀ F ∈ K.trianglesAt (e.1.image (v t)), ∀ u ∈ K.tetsAt F, ∀ w ∈ K.tetsAt F,
      d u = 1 → d w = 1 := by
    intro F hF u hu w hw hdu
    obtain ⟨hF, heF⟩ := mem_filter.1 hF
    obtain ⟨_, _, _, hF3⟩ := K.mem_triangles.1 hF
    obtain ⟨s, c, rfl, hc, hsc⟩ := by_contra fun hn => zero_ne_one ((if_neg hn).symm.trans hdu)
    have hFs := (mem_filter.1 hu).2
    obtain ⟨a, rfl⟩ := exists_eq_image_erase (h.strictMono s) hF3 hFs
    obtain ⟨t₂, hne, hsub₂, hedge⟩ := h.exists_neighbour s a
    rw [h.tetsAt_eq hK hne hF3 hFs hsub₂, mem_insert, mem_singleton] at hw
    obtain rfl | rfl := hw
    · exact hdu
    · have hac : a ∉ c.1 := fun hac => by
        have := heF (hc ▸ mem_image_of_mem (v s) hac)
        obtain ⟨b, hb, hb'⟩ := mem_image.1 this
        exact (mem_erase.1 hb).1 ((h.strictMono s).injective hb')
      obtain ⟨c', hc', hsc'⟩ := hedge c hac
      exact if_pos ⟨t₂, c', rfl, hc'.trans hc, hsc'.trans hsc⟩
  have two : ∀ x y : ZMod 2, (x = 1 ↔ y = 1) → x = y := by decide
  have := hK.star_connected _ (K.mem_edges.2 ⟨_, h.mem_tets t, hsub t e, hcard⟩) d
    (fun F hF u hu w hw => two _ _ ⟨hd F hF u hu w hw, hd F hF w hw u hu⟩) (univ.image (v t))
    (mem_filter.2 ⟨h.mem_tets t, hsub t e⟩) (univ.image (v t'))
    (mem_filter.2 ⟨h.mem_tets t', hee' ▸ hsub t' e'⟩)
  obtain ⟨s, c, hs, hc, hsc⟩ := by_contra fun hn => zero_ne_one ((if_neg hn).symm.trans
    (this.symm.trans (if_pos ⟨t, e, rfl, rfl, rfl⟩)))
  obtain rfl := h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) hs
  rw [← hsc, Subtype.ext (image_injective (h.strictMono s).injective (hc.trans hee'))]

/-- A face of the triangulation is determined by its vertices. -/
theorem face_injective (hK : K.IsPseudoManifold) : Function.Injective fun f : T.Face =>
    (univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1) := by
  intro f g hfg
  dsimp only at hfg
  have hsub : ∀ (t : T.Tet) (a : Fin 4), (univ.erase a).image (v t) ⊆ univ.image (v t) := fun t a =>
    image_subset_image (subset_univ _)
  have hF : ((univ.erase (T.side (g, false)).2).image (v (T.side (g, false)).1)).card = 3 := by
    rw [card_image_of_injective _ (h.strictMono _).injective, card_erase_of_mem (mem_univ _)]
    simp
  have hg := h.tetsAt_eq hK (h.fst_side_ne g) hF (hsub _ _) (h.image_side g ▸ hsub _ _)
  have hf : univ.image (v (T.side (f, false)).1) ∈
      K.tetsAt ((univ.erase (T.side (g, false)).2).image (v (T.side (g, false)).1)) :=
    mem_filter.2 ⟨h.mem_tets _, hfg ▸ hsub _ _⟩
  rw [hg, mem_insert, mem_singleton] at hf
  have key : ∀ b, univ.image (v (T.side (f, false)).1) = univ.image (v (T.side (g, b)).1) →
      (univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1) =
        (univ.erase (T.side (g, b)).2).image (v (T.side (g, b)).1) → f = g := fun b h₁ h₂ => by
    have e := h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) h₁
    rw [← e] at h₂
    exact congrArg Prod.fst (T.side.injective (Prod.ext e (h.side_injective h₂)))
  rcases hf with hf | hf
  exacts [key false hf hfg, key true hf (hfg.trans (h.image_side g))]

/-- The faces of the triangulation are the triangles of the complex. -/
theorem image_face : univ.image (fun f : T.Face =>
    (univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1)) = K.triangles := by
  ext F
  rw [mem_image, K.mem_triangles]
  constructor
  · rintro ⟨f, -, rfl⟩
    refine ⟨_, h.mem_tets (T.side (f, false)).1, image_subset_image (subset_univ _), ?_⟩
    rw [card_image_of_injective _ (h.strictMono _).injective, card_erase_of_mem (mem_univ _)]
    simp
  · rintro ⟨s, hs, hFs, hF⟩
    obtain ⟨t, -, rfl⟩ := h.bijOn.surjOn hs
    obtain ⟨a, rfl⟩ := exists_eq_image_erase (h.strictMono t) hF hFs
    obtain ⟨⟨f, b⟩, hf⟩ := T.side.surjective (t, a)
    refine ⟨f, mem_univ f, ?_⟩
    cases b <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hf
    exacts [rfl, h.image_side f]

/-- The ends of an edge of the triangulation. -/
def edgeEnds : T.Edge → Finset V :=
  Quot.lift (fun x => x.2.1.image (v x.1)) fun _ _ => h.image_eq_of_edgeStep

/-- The edges of the triangulation are the edges of the complex. -/
theorem image_edgeEnds : univ.image h.edgeEnds = K.edges := by
  ext e
  rw [mem_image, K.mem_edges]
  constructor
  · rintro ⟨⟨t, e⟩, -, rfl⟩
    exact ⟨_, h.mem_tets t, image_subset_image (subset_univ _), by
      rw [← e.2, ← card_image_of_injective _ (h.strictMono t).injective]
      rfl⟩
  · rintro ⟨s, hs, hes, he⟩
    obtain ⟨t, -, rfl⟩ := h.bijOn.surjOn hs
    obtain ⟨c, -, rfl⟩ := subset_image_iff.1 hes
    rw [card_image_of_injective _ (h.strictMono t).injective] at he
    exact ⟨T.edge t ⟨c, he⟩, mem_univ _, rfl⟩

/-- An edge of the triangulation is determined by its ends. -/
theorem edgeEnds_injective (hK : K.IsPseudoManifold) : Function.Injective h.edgeEnds := by
  rintro ⟨t, e⟩ ⟨t', e'⟩ hee'
  exact h.edge_eq hK hee'

/-- **The surface of coordinates.** Admissible coordinates on the complex are the coordinates of a
closed normal surface of the triangulation. -/
def surface {w : Finset V → Finset V → ℕ} (hw : K.IsAdmissible w) : T.NormalSurface where
  tri t a := w (univ.image (v t)) (({a} : Finset (Fin 4)).image (v t))
  quad t j := w (univ.image (v t)) (({0, j.succ} : Finset (Fin 4)).image (v t))
  admissible t i j hi hj := by
    have hmem : ∀ j : Fin 3, ({0, j.succ} : Finset (Fin 4)).image (v t) ∈
        discParts (univ.image (v t)) := fun j => by
      rw [discParts_image (h.strictMono t)]
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ j))
    have hcard : ∀ j : Fin 3, (({0, j.succ} : Finset (Fin 4)).image (v t)).card = 2 := fun j => by
      rw [card_image_of_injective _ (h.strictMono t).injective]
      exact card_pair (Fin.succ_ne_zero j).symm
    exact (by decide : ∀ i j : Fin 3, ({0, i.succ} : Finset (Fin 4)) = {0, j.succ} → i = j) i j
      (image_injective (h.strictMono t).injective
        (hw.quad _ (h.mem_tets t) _ (hmem i) _ (hmem j) (hcard i) (hcard j) hi hj))
  matching f c hc := by
    have hc' : T.perm f c ≠ (T.side (f, true)).2 := fun e =>
      hc ((T.perm f).injective (e.trans (T.perm_apex f).symm))
    have h3 : ((univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1)).card = 3 := by
      rw [card_image_of_injective _ (h.strictMono _).injective, card_erase_of_mem (mem_univ _)]
      simp
    have := hw.matching _ (h.mem_tets (T.side (f, true)).1) _ (h.mem_tets (T.side (f, false)).1)
      _ h3 (h.image_side f ▸ image_subset_image (subset_univ _))
      (image_subset_image (subset_univ _)) (v (T.side (f, false)).1 c)
      (mem_image_of_mem _ (mem_erase.2 ⟨hc, mem_univ c⟩))
    rw [arcCount_image (h.strictMono _) w hc, h.image_side f, ← h.perm f c hc,
      arcCount_image (h.strictMono _) w hc'] at this
    exact this

/-- The surface of coordinates meets each edge of a tetrahedron in the points that the coordinates
leave there. -/
theorem weightAt_surface {w : Finset V → Finset V → ℕ} (hw : K.IsAdmissible w) (t : T.Tet)
    (e : TetEdge) : (h.surface hw).weightAt t e = crossing w (univ.image (v t)) (e.1.image (v t)) :=
  (crossing_image (h.strictMono t) w e).symm

/-- **Euler characteristics agree.** For a reduced pattern on the complex, the Euler characteristic
of the proofs (points less arcs plus curves) is that of the normal surface with the coordinates of
the pattern. -/
theorem eulerChar_surface (hK : K.IsPseudoManifold) {P : K.Pattern} (hP : P.IsReduced) :
    (h.surface hP.isAdmissible_coord).eulerChar = P.eulerChar := by
  have hw : ∀ t (e : TetEdge), (h.surface hP.isAdmissible_coord).weightAt t e =
      P.count (e.1.image (v t)) := fun t e => by
    rw [h.weightAt_surface, hP.count_eq_crossing (h.mem_tets t)
      (image_subset_image (subset_univ _))
      (by rw [card_image_of_injective _ (h.strictMono t).injective, e.2])]
  have hpts : ∑ e, ((h.surface hP.isAdmissible_coord).edgeWeight e : ℤ) = P.pts.card := by
    rw [P.card_pts_eq_sum_count, ← h.image_edgeEnds,
      sum_image (h.edgeEnds_injective hK).injOn, Nat.cast_sum]
    refine sum_congr rfl ?_
    rintro ⟨t, e⟩ -
    exact congrArg Nat.cast (hw t e)
  have hrim : ∀ t b, #{x ∈ P.pts | x.1 ⊆ (univ.erase b).image (v t)} =
      ∑ e : TetEdge with b ∉ e.1, P.count (e.1.image (v t)) := fun t b => by
    have hinj := (h.strictMono t).injective
    have hmem : ∀ e : TetEdge, b ∉ e.1 → e.1.image (v t) ⊆ (univ.erase b).image (v t) := fun e he =>
      image_subset_image fun c hc => mem_erase.2 ⟨fun hcb => he (hcb ▸ hc), mem_univ c⟩
    rw [card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := ({e : TetEdge | b ∉ e.1} : Finset TetEdge).image fun e => e.1.image (v t)),
      sum_image fun e _ e' _ he => Subtype.ext (image_injective hinj he)]
    · refine sum_congr rfl fun e he => congrArg card ?_
      rw [filter_filter]
      exact filter_congr fun x _ => ⟨fun hx => hx.2, fun hx =>
        ⟨hx ▸ hmem e (mem_filter.1 he).2, hx⟩⟩
    · intro x hx
      obtain ⟨hx, hxb⟩ := mem_filter.1 hx
      obtain ⟨c, hc, hcx⟩ := subset_image_iff.1 hxb
      have h2 := P.card_fst hx
      rw [← hcx, card_image_of_injective _ hinj] at h2
      exact mem_image.2 ⟨⟨c, h2⟩,
        mem_filter.2 ⟨mem_univ _, fun hbc => notMem_erase b univ (hc hbc)⟩, hcx⟩
  have harcs : ∑ f, ∑ c with c ≠ (T.side (f, false)).2,
      (faceArcs (h.surface hP.isAdmissible_coord).tri (h.surface hP.isAdmissible_coord).quad
        (T.side (f, false)).1 (T.side (f, false)).2 c : ℤ) = P.arcs.card := by
    have h2 : 2 * ∑ f, ∑ c with c ≠ (T.side (f, false)).2,
      faceArcs (h.surface hP.isAdmissible_coord).tri (h.surface hP.isAdmissible_coord).quad
        (T.side (f, false)).1 (T.side (f, false)).2 c = 2 * P.arcs.card := by
      rw [← P.card_incidences, Pattern.incidences, card_filter, sum_product, ← h.image_face,
        sum_image (h.face_injective hK).injOn, mul_sum]
      refine sum_congr rfl fun f _ => ?_
      rw [two_mul_sum_faceArcs, ← card_filter, hrim]
      exact sum_congr rfl fun e _ => hw _ e
    exact_mod_cast Nat.eq_of_mul_eq_mul_left two_pos h2
  have hdiscs : ∑ t, ((∑ a, ((h.surface hP.isAdmissible_coord).tri t a : ℤ)) +
      ∑ j, ((h.surface hP.isAdmissible_coord).quad t j : ℤ)) =
        ∑ s ∈ K.tets, ((P.curvesIn s).card : ℤ) := by
    rw [show K.tets = univ.image fun t => univ.image (v t) from coe_injective (by
      rw [coe_image, coe_univ]; exact h.bijOn.image_eq.symm),
      sum_image fun t _ t' _ e => h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) e]
    refine sum_congr rfl fun t _ => ?_
    rw [hP.card_curvesIn (h.mem_tets t), sum_discParts_image (h.strictMono t)]
    push_cast
    rfl
  rw [GluedTetrahedra.NormalSurface.eulerChar, Pattern.eulerChar, hpts, harcs, hdiscs]

/-- **Normal surfaces are reduced patterns.** Every closed normal surface of the triangulation has
the coordinates of a reduced pattern on the complex. -/
theorem exists_surface_eq (hK : K.IsPseudoManifold) (S : T.NormalSurface) :
    ∃ (P : K.Pattern) (hP : P.IsReduced), h.surface hP.isAdmissible_coord = S := by
  classical
  let w : Finset V → Finset V → ℕ := fun u U => ∑ t with univ.image (v t) = u,
    ((∑ a with ({a} : Finset (Fin 4)).image (v t) = U, S.tri t a) +
      ∑ j : Fin 3 with ({0, j.succ} : Finset (Fin 4)).image (v t) = U, S.quad t j)
  have hwt : ∀ t U, w (univ.image (v t)) U =
      (∑ a with ({a} : Finset (Fin 4)).image (v t) = U, S.tri t a) +
        ∑ j : Fin 3 with ({0, j.succ} : Finset (Fin 4)).image (v t) = U, S.quad t j := fun t U => by
    refine (sum_eq_single_of_mem t (mem_filter.2 ⟨mem_univ t, rfl⟩) fun t' ht' hne => ?_)
    exact absurd (h.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) (mem_filter.1 ht').2) hne
  have htri : ∀ t a, w (univ.image (v t)) (({a} : Finset (Fin 4)).image (v t)) = S.tri t a := by
    intro t a
    rw [hwt]
    simp only [(image_injective (h.strictMono t).injective).eq_iff, singleton_inj]
    rw [sum_filter, sum_ite_eq' univ a, if_pos (mem_univ a), sum_filter, sum_eq_zero, add_zero]
    exact fun j _ => if_neg
      ((by decide : ∀ (a : Fin 4) (j : Fin 3), ({0, j.succ} : Finset (Fin 4)) ≠ {a}) a j)
  have hquad : ∀ t (j : Fin 3),
      w (univ.image (v t)) (({0, j.succ} : Finset (Fin 4)).image (v t)) = S.quad t j := by
    intro t j
    have hij : ∀ i j : Fin 3, ({0, i.succ} : Finset (Fin 4)) = {0, j.succ} ↔ i = j := by decide
    rw [hwt]
    simp only [(image_injective (h.strictMono t).injective).eq_iff, hij]
    rw [sum_filter, sum_eq_zero, zero_add, sum_filter, sum_ite_eq' univ j, if_pos (mem_univ j)]
    exact fun a _ => if_neg
      ((by decide : ∀ (a : Fin 4) (j : Fin 3), ({a} : Finset (Fin 4)) ≠ {0, j.succ}) a j)
  have hface : ∀ f, ∀ a ∈ (univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1),
      arcCount w (univ.image (v (T.side (f, false)).1))
        ((univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1)) a =
      arcCount w (univ.image (v (T.side (f, true)).1))
        ((univ.erase (T.side (f, false)).2).image (v (T.side (f, false)).1)) a := by
    intro f a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
    have hc := (mem_erase.1 hc).1
    have hc' : T.perm f c ≠ (T.side (f, true)).2 := fun e =>
      hc ((T.perm f).injective (e.trans (T.perm_apex f).symm))
    have := S.matching f c hc
    rw [arcCount_image (h.strictMono _) w hc, h.image_side f, ← h.perm f c hc,
      arcCount_image (h.strictMono _) w hc', htri, htri, hquad, hquad]
    exact this.symm
  have hw : K.IsAdmissible w := by
    constructor
    · intro s hs U hU W hW hU2 hW2 hwU hwW
      obtain ⟨t, -, rfl⟩ := h.bijOn.surjOn hs
      have key : ∀ {U}, U ∈ discParts (univ.image (v t)) → U.card = 2 →
          ∃ j : Fin 3, ({0, j.succ} : Finset (Fin 4)).image (v t) = U := by
        intro U hU hU2
        rw [discParts_image (h.strictMono t), mem_union, mem_image, mem_image] at hU
        obtain ⟨a, -, rfl⟩ | ⟨j, -, hj⟩ := hU
        · simp at hU2
        · exact ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := key hU hU2
      obtain ⟨j, rfl⟩ := key hW hW2
      rw [S.admissible t i j (hquad t i ▸ hwU) (hquad t j ▸ hwW)]
    · intro s hs t ht F hF hFs hFt a ha
      have hFK : F ∈ K.triangles := K.mem_triangles.2 ⟨s, hs, hFs, hF⟩
      rw [← h.image_face] at hFK
      obtain ⟨f, -, rfl⟩ := mem_image.1 hFK
      have hst : ∀ {u}, u ∈ K.tets → (univ.erase (T.side (f, false)).2).image
          (v (T.side (f, false)).1) ⊆ u → u = univ.image (v (T.side (f, false)).1) ∨
            u = univ.image (v (T.side (f, true)).1) := fun {u} hu hFu => by
        have hu' : u ∈ K.tetsAt _ := mem_filter.2 ⟨hu, hFu⟩
        rwa [h.tetsAt_eq hK (h.fst_side_ne f) hF (image_subset_image (subset_univ _))
          (h.image_side f ▸ image_subset_image (subset_univ _)), mem_insert, mem_singleton] at hu'
      rcases hst hs hFs with rfl | rfl <;> rcases hst ht hFt with rfl | rfl
      exacts [rfl, hface f a ha, (hface f a ha).symm, rfl]
  refine ⟨ofVector hK hw, isReduced_ofVector hK hw, ?_⟩
  have hmem : ∀ t, (∀ a, ({a} : Finset (Fin 4)).image (v t) ∈ discParts (univ.image (v t))) ∧
      ∀ j : Fin 3, ({0, j.succ} : Finset (Fin 4)).image (v t) ∈ discParts (univ.image (v t)) := by
    intro t
    rw [discParts_image (h.strictMono t)]
    exact ⟨fun a => mem_union_left _ (mem_image_of_mem _ (mem_univ a)),
      fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ j))⟩
  ext t a
  · exact (coord_ofVector hK hw (h.mem_tets t) ((hmem t).1 a)).trans (htri t a)
  · exact (coord_ofVector hK hw (h.mem_tets t) ((hmem t).2 a)).trans (hquad t a)

end IsGluing

/-- Two tetrahedra with a common triangle: the vertices on it are matched by a permutation that
also matches the opposite vertices. -/
theorem exists_perm_image {v w : Fin 4 → V} (hv : StrictMono v) {a b : Fin 4}
    (hab : (univ.erase a).image v = (univ.erase b).image w) :
    ∃ π : Equiv.Perm (Fin 4), π a = b ∧ ∀ c, c ≠ a → w (π c) = v c := by
  have key : ∀ c, ∃ d, (c = a → d = b) ∧ (c ≠ a → w d = v c ∧ d ≠ b) := by
    intro c
    by_cases hc : c = a
    · exact ⟨b, fun _ => rfl, fun h => absurd hc h⟩
    · have : v c ∈ (univ.erase b).image w := hab ▸ mem_image_of_mem v (mem_erase.2 ⟨hc, mem_univ c⟩)
      obtain ⟨d, hd, hdc⟩ := mem_image.1 this
      exact ⟨d, fun h => absurd h hc, fun _ => ⟨hdc, (mem_erase.1 hd).1⟩⟩
  choose g hg using key
  have hinj : Function.Injective g := by
    intro c d hcd
    by_cases hc : c = a <;> by_cases hd : d = a
    · rw [hc, hd]
    · exact absurd (hcd ▸ (hg c).1 hc) ((hg d).2 hd).2
    · exact absurd (hcd ▸ (hg d).1 hd) ((hg c).2 hc).2
    · exact hv.injective (by rw [← ((hg c).2 hc).1, ← ((hg d).2 hd).1, hcd])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), (hg a).1 rfl,
    fun c hc => ((hg c).2 hc).1⟩

/-- **Closed complexes are glued tetrahedra.** If every triangle lies in exactly two tetrahedra, the
complex is a triangulation by glued tetrahedra. -/
theorem exists_isGluing {V : Type} [LinearOrder V] {K : Canon.TetraComplex V}
    (hK : ∀ F ∈ K.triangles, (K.tetsAt F).card = 2) :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (v : T.Tet → Fin 4 → V),
      IsGluing T K v := by
  classical
  let v : K.tets → Fin 4 → V := fun s => s.1.orderEmbOfFin (K.card_of_mem s s.2)
  have hv : ∀ s, StrictMono (v s) := fun s => (s.1.orderEmbOfFin _).strictMono
  have hvs : ∀ s : K.tets, univ.image (v s) = s.1 := fun s => by
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ]
    exact range_orderEmbOfFin _ _
  let e : ∀ F : K.triangles, Bool ≃ K.tetsAt F.1 := fun F => Fintype.equivOfCardEq (by
    rw [Fintype.card_bool, Fintype.card_coe, hK F F.2])
  let tet : K.triangles → Bool → K.tets := fun F b => ⟨e F b, (mem_filter.1 (e F b).2).1⟩
  have hF3 : ∀ F : K.triangles, F.1.card = 3 := fun F => by
    obtain ⟨_, _, _, hF⟩ := K.mem_triangles.1 F.2
    exact hF
  have hapex : ∀ F b, ∃ a, F.1 = (univ.erase a).image (v (tet F b)) := fun F b =>
    exists_eq_image_erase (hv _) (hF3 F) (by rw [hvs]; exact (mem_filter.1 (e F b).2).2)
  choose apex hapex using hapex
  have hbij : Function.Bijective fun x : K.triangles × Bool => (tet x.1 x.2, apex x.1 x.2) := by
    constructor
    · rintro ⟨F, b⟩ ⟨G, c⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      dsimp only at h₁ h₂
      obtain rfl : F = G := Subtype.ext (by rw [hapex F b, hapex G c, h₁, h₂])
      have h₃ : (tet F b).1 = (tet F c).1 := congrArg Subtype.val h₁
      obtain rfl : b = c := (e F).injective (Subtype.ext h₃)
      rfl
    · rintro ⟨s, a⟩
      have hs : (univ.erase a).image (v s) ⊆ s := (image_subset_image (subset_univ _)).trans
        (hvs s).subset
      let F : K.triangles := ⟨(univ.erase a).image (v s), K.mem_triangles.2 ⟨s, s.2, hs, by
        rw [card_image_of_injective _ (hv s).injective, card_erase_of_mem (mem_univ a)]; simp⟩⟩
      obtain ⟨b, hb⟩ := (e F).surjective ⟨s, mem_filter.2 ⟨s.2, hs⟩⟩
      have hb' : (e F b).1 = s.1 := congrArg Subtype.val hb
      have hsb : tet F b = s := Subtype.ext hb'
      refine ⟨(F, b), Prod.ext hsb ?_⟩
      have h₁ := hapex F b
      rw [hsb] at h₁
      have h₂ : apex F b ∉ univ.erase a := by
        rw [image_injective (hv s).injective h₁]
        exact notMem_erase _ _
      simpa using h₂
  have hperm : ∀ F, ∃ π : Equiv.Perm (Fin 4), π (apex F false) = apex F true ∧
      ∀ c, c ≠ apex F false → v (tet F true) (π c) = v (tet F false) c := fun F =>
    exists_perm_image (hv _) (by rw [← hapex, ← hapex])
  choose π hπ using hperm
  refine ⟨TuraevViro.GluedSpace (Equiv.ofBijective _ hbij) π fun _ _ => False, inferInstance,
    { Tet := K.tets
      Face := K.triangles
      side := Equiv.ofBijective _ hbij
      perm := π
      perm_apex := fun F => (hπ F).1
      ideal := fun _ _ => False
      ideal_perm := fun _ _ _ => Iff.rfl
      homeo := Homeomorph.refl _ }, v, hv, ⟨fun s _ => ?_, fun s _ t _ h => ?_, fun s hs => ?_⟩,
    fun F => (hπ F).2⟩
  · exact mem_coe.2 ((congrArg (· ∈ K.tets) (hvs s)).mpr s.2)
  · exact Subtype.ext ((hvs s).symm.trans (h.trans (hvs t)))
  · exact ⟨⟨s, hs⟩, Set.mem_univ _, hvs _⟩

end Published2.Links.NormalPattern
