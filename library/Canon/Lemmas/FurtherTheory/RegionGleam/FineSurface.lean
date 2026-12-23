/-
Fine triangulations of surfaces with given vertices and a full boundary.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.Invariance
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SplitOrientation

/-!
# Fine triangulations of a surface

Every triangulated surface has fine subdivisions of a good shape. They arise by subdividing edges,
which keeps a surface a surface and its boundary in place.

* `FurtherTheory.RegionGleam.IsSurfaceComplex`: the complexes in question.
* `FurtherTheory.RegionGleam.IsSurfaceComplex.splitEdge`: subdividing an edge of a surface.
* `FurtherTheory.RegionGleam.IsSurfaceComplex.exists_full_boundary`: a full boundary.
* `FurtherTheory.RegionGleam.exists_fine_surface`: fine triangulations with given vertices.
-/

open Set Topology Geometry Geometry.SimplicialComplex HandleCalculus

namespace FurtherTheory.RegionGleam

/-- The complex `K` is a surface with boundary, as far as its triangles and its boundary show:
finitely many faces, each in a triangle, at most two triangles at an edge, and two boundary edges
at each boundary vertex. -/
structure IsSurfaceComplex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : SimplicialComplex ℝ V) : Prop where
  finite : K.faces.Finite
  exists_triangle : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3
  ncard_triangles : ∀ e ∈ K.faces, e.card = 2 →
    {t | t ∈ K.faces ∧ e ⊆ t ∧ t.card = 3}.ncard ≤ 2
  ncard_sides : ∀ v, {v} ∈ (K.boundary 2).faces →
    {e | e ∈ (K.boundary 2).faces ∧ v ∈ e ∧ e.card = 2}.ncard = 2

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : SimplicialComplex ℝ V}

/-- The faces of a surface have at most three points. -/
theorem IsSurfaceComplex.card_le (hK : IsSurfaceComplex K) :
    ∀ s ∈ K.faces, s.card ≤ 2 + 1 := fun s hs => by
  obtain ⟨t, -, hst, ht⟩ := hK.exists_triangle s hs
  exact (Finset.card_le_card hst).trans ht.le

/-- The faces of the boundary of a complex have at most two points. -/
theorem card_le_of_mem_boundary {s : Finset V} (hs : s ∈ (K.boundary 2).faces) : s.card ≤ 2 := by
  obtain ⟨-, u, -, hsu, hu, -⟩ := hs
  exact (Finset.card_le_card hsu).trans hu.le

variable [DecidableEq V] {a b : V} {θ : ℝ} {hab : a ≠ b} {h0 : 0 < θ} {h1 : θ < 1}

/-- Subdividing a pair of points that is no edge changes nothing. -/
theorem splitEdge_eq_self (h : ({a, b} : Finset V) ∉ K.faces) : K.splitEdge hab h0 h1 = K := by
  refine SimplicialComplex.ext (Set.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
  · rcases (mem_faces_splitEdge_iff hab h0 h1).1 hv with ⟨hv, -⟩ | ⟨t, -, ht, -⟩
    · exact hv
    · exact absurd (K.down_closed ht Finset.subset_union_right (Finset.insert_nonempty a {b})) h
  · exact (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨hv, fun h' =>
      h (K.down_closed hv h' (Finset.insert_nonempty a {b}))⟩)

/-- A point inside an edge is no vertex. -/
theorem lineMap_notMem_vertices (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1)
    (h : ({a, b} : Finset V) ∈ K.faces) : AffineMap.lineMap a b θ ∉ K.vertices := fun h' =>
  lineMap_notMem_of_edge_mem hab h0 h1 h h' (Finset.mem_singleton_self _)

/-- The boundary of a subdivided complex of dimension two is the subdivided boundary. -/
theorem boundary_splitEdge (hK : ∀ s ∈ K.faces, s.card ≤ 2 + 1) :
    (K.splitEdge hab h0 h1).boundary 2 = (K.boundary 2).splitEdge hab h0 h1 := by
  by_cases h : ({a, b} : Finset V) ∈ K.faces
  · exact SimplicialCochain.boundary_splitEdge (lineMap_notMem_vertices hab h0 h1 h) hK
  · rw [splitEdge_eq_self h, splitEdge_eq_self fun h' : _ ∈ (K.boundary 2).faces => h h'.1]

/-- Subdividing an edge of a closed polygon gives a closed polygon: two edges at each vertex. -/
theorem ncard_edges_splitEdge {B : SimplicialComplex ℝ V} (hB : ∀ s ∈ B.faces, s.card ≤ 2)
    (h2 : ∀ v, {v} ∈ B.faces → {e | e ∈ B.faces ∧ v ∈ e ∧ e.card = 2}.ncard = 2) {v : V}
    (hv : {v} ∈ (B.splitEdge hab h0 h1).faces) :
    {e | e ∈ (B.splitEdge hab h0 h1).faces ∧ v ∈ e ∧ e.card = 2}.ncard = 2 := by
  by_cases he : ({a, b} : Finset V) ∈ B.faces
  swap
  · rw [splitEdge_eq_self he] at hv ⊢
    exact h2 v hv
  have hp := lineMap_notMem_vertices hab h0 h1 he
  set p := AffineMap.lineMap a b θ with hpdef
  have hpB : ∀ s ∈ B.faces, p ∉ s := fun s hs => SimplicialCochain.notMem_of_notMem_vertices hp hs
  have hpa : p ≠ a := fun h => hpB _ he (by simp [h])
  have hpb : p ≠ b := fun h => hpB _ he (by simp [h])
  -- the edges at the new point
  have hend : ∀ x, ({p, x} : Finset V) ∈ (B.splitEdge hab h0 h1).faces → x ≠ p →
      x = a ∨ x = b := by
    intro x hx hxp
    rcases SimplicialCochain.mem_splitEdge_cases hp hx with ⟨h, -⟩ | ⟨-, -, h⟩
    · exact absurd (Finset.mem_insert_self _ _) h
    · rw [← hpdef, Finset.erase_insert (by simpa using hxp.symm)] at h
      by_contra hne
      push Not at hne
      have := hB _ h
      rw [Finset.card_union_of_disjoint (by simp [hne.1, hne.2]), Finset.card_pair hab] at this
      simp at this
  have hnew : ∀ x, x = a ∨ x = b → ({p, x} : Finset V) ∈ (B.splitEdge hab h0 h1).faces := by
    intro x hx
    refine (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inr ⟨{x}, fun h => ?_, ?_, rfl⟩)
    · have ha := Finset.mem_singleton.1 (h (Finset.mem_insert_self a {b}))
      have hb := Finset.mem_singleton.1
        (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      exact hab (ha.trans hb.symm)
    · convert he using 1
      rcases hx with rfl | rfl <;> ext y <;> simp
  by_cases hvp : v = p
  · subst hvp
    have : {e | e ∈ (B.splitEdge hab h0 h1).faces ∧ p ∈ e ∧ e.card = 2} = {{p, a}, {p, b}} := by
      ext e
      constructor
      · rintro ⟨he', hpe, hc⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.1
          (show (e.erase p).card = 1 by rw [Finset.card_erase_of_mem hpe, hc])
        have hxp : x ≠ p := fun h => by
          have : x ∈ e.erase p := hx ▸ Finset.mem_singleton_self x
          exact (Finset.mem_erase.1 this).1 h
        have hpx : e = {p, x} := by rw [← Finset.insert_erase hpe, hx]
        rcases hend x (hpx ▸ he') hxp with rfl | rfl
        · exact Or.inl hpx
        · exact Or.inr hpx
      · rintro (rfl | rfl)
        · exact ⟨hnew a (Or.inl rfl), Finset.mem_insert_self _ _, Finset.card_pair hpa⟩
        · exact ⟨hnew b (Or.inr rfl), Finset.mem_insert_self _ _, Finset.card_pair hpb⟩
    rw [this, Set.ncard_pair]
    intro h
    have : a ∈ ({p, b} : Finset V) := h ▸ by simp
    simp [hpa.symm, hab] at this
  · have hvB : {v} ∈ B.faces := by
      rcases SimplicialCochain.mem_splitEdge_cases hp hv with ⟨-, h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (Finset.mem_singleton.1 h).symm hvp
    refine Eq.trans ?_ (h2 v hvB)
    refine Set.ncard_congr (fun e _ => if p ∈ e then {a, b} else e) ?_ ?_ ?_
    · rintro e ⟨he', hve, hc⟩
      split_ifs with hpe
      · have hpv : e = {p, v} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hpe (Finset.singleton_subset_iff.2 hve))
          (by rw [hc, Finset.card_pair (Ne.symm hvp)])).symm
        refine ⟨he, ?_, Finset.card_pair hab⟩
        rcases hend v (hpv ▸ he') hvp with rfl | rfl <;> simp
      · rcases SimplicialCochain.mem_splitEdge_cases hp he' with ⟨-, h, -⟩ | ⟨h, -⟩
        · exact ⟨h, hve, hc⟩
        · exact absurd h hpe
    · rintro e e' ⟨he', hve, hc⟩ ⟨he'', hve', hc'⟩ heq
      have hab' : ∀ e : Finset V, e ∈ (B.splitEdge hab h0 h1).faces → p ∉ e → e ≠ {a, b} := by
        intro e h hpe heq
        rcases SimplicialCochain.mem_splitEdge_cases hp h with ⟨-, -, h⟩ | ⟨h, -⟩
        · exact h heq.symm.le
        · exact hpe h
      have hpv : ∀ e : Finset V, v ∈ e → e.card = 2 → p ∈ e → e = {p, v} := fun e hve hc hpe =>
        (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset hpe (Finset.singleton_subset_iff.2 hve))
          (by rw [hc, Finset.card_pair (Ne.symm hvp)])).symm
      beta_reduce at heq
      split_ifs at heq with h h' h'
      · rw [hpv e hve hc h, hpv e' hve' hc' h']
      · exact absurd heq.symm (hab' e' he'' h')
      · exact absurd heq (hab' e he' h)
      · exact heq
    · rintro e ⟨heB, hve, hc⟩
      by_cases h : ({a, b} : Finset V) ⊆ e
      · have heab : ({a, b} : Finset V) = e :=
          Finset.eq_of_subset_of_card_le h (by rw [hc, Finset.card_pair hab])
        subst heab
        refine ⟨{p, v}, ⟨hnew v (by simpa using hve), by simp, Finset.card_pair (Ne.symm hvp)⟩, ?_⟩
        simp
      · exact ⟨e, ⟨(mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨heB, h⟩), hve, hc⟩,
          if_neg (hpB e heB)⟩

/-- **Subdividing an edge of a surface gives a surface.** -/
theorem IsSurfaceComplex.splitEdge (hK : IsSurfaceComplex K) :
    IsSurfaceComplex (K.splitEdge hab h0 h1) := by
  by_cases he : ({a, b} : Finset V) ∈ K.faces
  swap
  · rwa [splitEdge_eq_self he]
  have hp := lineMap_notMem_vertices hab h0 h1 he
  have hpK : ∀ s ∈ K.faces, AffineMap.lineMap a b θ ∉ s :=
    fun s hs => SimplicialCochain.notMem_of_notMem_vertices hp hs
  refine ⟨finite_faces_splitEdge hK.finite hab h0 h1, fun s hs => ?_, fun e he' hc => ?_,
    fun v hv => ?_⟩
  · -- a triangle with an old triangle's half
    have half : ∀ u t : Finset V, t ∈ K.faces → t.card = 3 → {a, b} ⊆ t → u ⊆ t → ¬{a, b} ⊆ u →
        ∃ t' ∈ (K.splitEdge hab h0 h1).faces,
          insert (AffineMap.lineMap a b θ) u ⊆ t' ∧ t'.card = 3 := by
      intro u t ht hc hab' hut hu
      obtain ⟨y, hy, hyu⟩ : ∃ y ∈ ({a, b} : Finset V), y ∉ u := by
        by_contra h
        push Not at h
        exact hu h
      have hyt := hab' hy
      refine ⟨insert (AffineMap.lineMap a b θ) (t.erase y), (mem_faces_splitEdge_iff hab h0 h1).2
        (Or.inr ⟨t.erase y, fun h => Finset.notMem_erase y t (h hy), ?_, rfl⟩),
        Finset.insert_subset_insert _ fun x hx => Finset.mem_erase.2 ⟨?_, hut hx⟩, ?_⟩
      · convert ht using 1
        ext x
        have := @hab' x
        by_cases hxy : x = y
        · simp only [hxy, hyt, iff_true]
          exact Finset.mem_union_right _ hy
        · simp only [Finset.mem_union, Finset.mem_erase]
          tauto
      · rintro rfl
        exact hyu hx
      · rw [Finset.card_insert_of_notMem fun h => hpK t ht (Finset.mem_of_mem_erase h),
          Finset.card_erase_of_mem hyt, hc]
    rcases SimplicialCochain.mem_splitEdge_cases hp hs with ⟨-, hsK, hn⟩ | ⟨hps, hn, hsK⟩
    · obtain ⟨t, ht, hst, hc⟩ := hK.exists_triangle s hsK
      by_cases hab' : {a, b} ⊆ t
      · obtain ⟨t', ht', h, hc'⟩ := half s t ht hc hab' hst hn
        exact ⟨t', ht', (Finset.subset_insert _ _).trans h, hc'⟩
      · exact ⟨t, (mem_faces_splitEdge_iff hab h0 h1).2 (Or.inl ⟨ht, hab'⟩), hst, hc⟩
    · obtain ⟨t, ht, hst, hc⟩ := hK.exists_triangle _ hsK
      obtain ⟨t', ht', h, hc'⟩ := half _ t ht hc (Finset.subset_union_right.trans hst)
        (Finset.subset_union_left.trans hst) hn
      exact ⟨t', ht', by rwa [Finset.insert_erase hps] at h, hc'⟩
  · have hfin : ∀ e : Finset V, {t | t ∈ K.faces ∧ e ⊆ t ∧ t.card = 3}.Finite :=
      fun e => hK.finite.subset fun t ht => ht.1
    rcases SimplicialCochain.mem_splitEdge_cases hp he' with ⟨hpe, heK, hn⟩ | ⟨hpe, hn, heK⟩
    · -- the edge is an old one
      have key : ∀ t ∈ (K.splitEdge hab h0 h1).faces, e ⊆ t → t.card = 3 →
          AffineMap.lineMap a b θ ∈ t → t = insert (AffineMap.lineMap a b θ) e ∧
            e ∪ {a, b} ∈ K.faces ∧ (e ∪ {a, b}).card = 3 := by
        intro t ht het hct hpt
        rcases SimplicialCochain.mem_splitEdge_cases hp ht with ⟨h, -⟩ | ⟨-, hn', h'⟩
        · exact absurd hpt h
        have hte : t.erase (AffineMap.lineMap a b θ) = e := (Finset.eq_of_subset_of_card_le
          (fun x hx => Finset.mem_erase.2 ⟨fun h => hpe (by rwa [← h]), het hx⟩)
          (by rw [Finset.card_erase_of_mem hpt, hct, hc])).symm
        rw [hte] at hn' h'
        refine ⟨by rw [← hte, Finset.insert_erase hpt], h', ?_⟩
        have := hK.card_le _ h'
        rcases SimplicialCochain.card_union_ends hab hn' with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
      have key' : ∀ t ∈ (K.splitEdge hab h0 h1).faces, AffineMap.lineMap a b θ ∉ t →
          t ∈ K.faces ∧ ¬{a, b} ⊆ t := fun t ht hpt =>
        (SimplicialCochain.mem_splitEdge_iff_of_avoid hp hpt).1 ht
      refine (Set.ncard_le_ncard_of_injOn
        (fun t => if AffineMap.lineMap a b θ ∈ t then e ∪ {a, b} else t) ?_ ?_ (hfin e)).trans
        (hK.ncard_triangles e heK hc)
      · rintro t ⟨ht, het, hct⟩
        split_ifs with hpt
        · exact ⟨(key t ht het hct hpt).2.1, Finset.subset_union_left, (key t ht het hct hpt).2.2⟩
        · exact ⟨(key' t ht hpt).1, het, hct⟩
      · rintro t ⟨ht, het, hct⟩ t' ⟨ht', het', hct'⟩ heq
        beta_reduce at heq
        split_ifs at heq with h h' h'
        · rw [(key t ht het hct h).1, (key t' ht' het' hct' h').1]
        · exact absurd (heq ▸ Finset.subset_union_right) (key' t' ht' h').2
        · exact absurd (heq ▸ Finset.subset_union_right) (key' t ht h).2
        · exact heq
    · -- the edge has the new point
      have key : ∀ t ∈ (K.splitEdge hab h0 h1).faces, e ⊆ t → t.card = 3 →
          ¬{a, b} ⊆ t.erase (AffineMap.lineMap a b θ) ∧
            t.erase (AffineMap.lineMap a b θ) ∪ {a, b} ∈ K.faces ∧
            (a ∈ t.erase (AffineMap.lineMap a b θ) ∨ b ∈ t.erase (AffineMap.lineMap a b θ)) ∧
            (t.erase (AffineMap.lineMap a b θ) ∪ {a, b}).card = 3 := by
        intro t ht het hct
        rcases SimplicialCochain.mem_splitEdge_cases hp ht with ⟨h, -⟩ | ⟨-, hn', h'⟩
        · exact absurd (het hpe) h
        have hc' : (t.erase (AffineMap.lineMap a b θ)).card = 2 := by
          rw [Finset.card_erase_of_mem (het hpe), hct]
        have := hK.card_le _ h'
        rcases SimplicialCochain.card_union_ends hab hn' with ⟨hor, h⟩ | ⟨-, h⟩
        · exact ⟨hn', h', hor, by omega⟩
        · omega
      by_cases hend : a ∈ e ∨ b ∈ e
      · obtain ⟨x, y, hxy, hx⟩ : ∃ x y, (x = a ∧ y = b ∨ x = b ∧ y = a) ∧ x ∈ e := by
          rcases hend with h | h
          · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
          · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, h⟩
        have hxp : x ≠ AffineMap.lineMap a b θ := fun h => hpK _ he (by
          rw [← h]; rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
        have hinv : ∀ t ∈ (K.splitEdge hab h0 h1).faces, e ⊆ t → t.card = 3 →
            insert (AffineMap.lineMap a b θ)
              ((t.erase (AffineMap.lineMap a b θ) ∪ {a, b}).erase y) = t := by
          intro t ht het hct
          obtain ⟨hn', -, -, -⟩ := key t ht het hct
          have hx' : x ∈ t.erase (AffineMap.lineMap a b θ) := Finset.mem_erase.2 ⟨hxp, het hx⟩
          have hy' : y ∉ t.erase (AffineMap.lineMap a b θ) := fun hy' => hn' (by
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Finset.insert_subset_iff, hx', hy'])
          have : (t.erase (AffineMap.lineMap a b θ) ∪ {a, b}).erase y =
              t.erase (AffineMap.lineMap a b θ) := by
            ext z
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> grind
          rw [this, Finset.insert_erase (het hpe)]
        refine (Set.ncard_le_ncard_of_injOn
          (fun t => t.erase (AffineMap.lineMap a b θ) ∪ {a, b}) ?_ ?_ (hfin {a, b})).trans
          (hK.ncard_triangles {a, b} he (Finset.card_pair hab))
        · rintro t ⟨ht, het, hct⟩
          obtain ⟨-, h, -, h'⟩ := key t ht het hct
          exact ⟨h, Finset.subset_union_right, h'⟩
        · rintro t ⟨ht, het, hct⟩ t' ⟨ht', het', hct'⟩ heq
          beta_reduce at heq
          rw [← hinv t ht het hct, heq, hinv t' ht' het' hct']
      · push Not at hend
        refine (Set.ncard_le_ncard (t := {insert a e, insert b e}) ?_ (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
        rintro t ⟨ht, het, hct⟩
        obtain ⟨-, -, h, -⟩ := key t ht het hct
        have eq : ∀ x ∈ t, x ∉ e → t = insert x e := fun x hx hxe =>
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset hx het)
            (by rw [Finset.card_insert_of_notMem hxe, hc, hct])).symm
        exact h.imp (fun h => eq a (Finset.mem_of_mem_erase h) hend.1)
          fun h => eq b (Finset.mem_of_mem_erase h) hend.2
  · rw [boundary_splitEdge hK.card_le] at hv ⊢
    exact ncard_edges_splitEdge (fun s hs => card_le_of_mem_boundary hs) hK.ncard_sides hv

omit [DecidableEq V] in
/-- A finite set of defects that can be removed one by one can be removed altogether. -/
theorem exists_eq_empty_of_remove {P : SimplicialComplex ℝ V → Prop}
    {D : SimplicialComplex ℝ V → Set (Finset V)} (hfin : ∀ K, P K → (D K).Finite)
    (h : ∀ K, P K → ∀ t ∈ D K, ∃ K', P K' ∧ D K' ⊆ D K \ {t}) (hK : P K) :
    ∃ K', P K' ∧ D K' = ∅ := by
  obtain ⟨n, hn⟩ : ∃ n, (D K).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    rcases (D K).eq_empty_or_nonempty with h' | ⟨t, ht⟩
    · exact ⟨K, hK, h'⟩
    obtain ⟨K', hK', hsub⟩ := h K hK t ht
    refine ih _ ?_ hK' rfl
    rw [← hn]
    exact Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (hsub.trans Set.sdiff_subset)).2
      ⟨t, ht, fun h => (hsub h).2 rfl⟩) (hfin K hK)

/-- **The boundary of a surface becomes a full subcomplex by subdividing edges:** first a side of
each triangle with its sides in the boundary, then each inner edge with its ends in the
boundary. -/
theorem IsSurfaceComplex.exists_full_boundary (hK : IsSurfaceComplex K)
    {Q : SimplicialComplex ℝ V → Prop} (hQ : ∀ K, Q K → ∀ (a b : V) (θ : ℝ) (hab : a ≠ b)
      (h0 : 0 < θ) (h1 : θ < 1), Q (K.splitEdge hab h0 h1)) (hQK : Q K) :
    ∃ K', IsSurfaceComplex K' ∧ Q K' ∧ ∀ t ∈ K'.faces,
      (∀ y ∈ t, {y} ∈ (K'.boundary 2).faces) → t ∈ (K'.boundary 2).faces := by
  have h2 : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hBK : ∀ {K : SimplicialComplex ℝ V} {s}, s ∈ (K.boundary 2).faces → s ∈ K.faces :=
    fun h => h.1
  -- triangles with all sides in the boundary
  obtain ⟨K₁, ⟨hK₁, hQ₁⟩, h₁⟩ := exists_eq_empty_of_remove (K := K)
    (P := fun K => IsSurfaceComplex K ∧ Q K)
    (D := fun K => {t | t ∈ K.faces ∧ t.card = 3 ∧ ∀ e ⊆ t, e.card = 2 → e ∈ (K.boundary 2).faces})
    (fun K hK => hK.1.finite.subset fun t ht => ht.1) (fun K hK t ht => by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.2.1
      refine ⟨K.splitEdge hab h2.1 h2.2, ⟨hK.1.splitEdge, hQ K hK.2 a b _ hab h2.1 h2.2⟩, ?_⟩
      rintro t' ⟨ht', hc, hB⟩
      have habK : {a, b} ∈ K.faces := K.down_closed ht.1 (by simp [Finset.insert_subset_iff])
        (Finset.insert_nonempty a {b})
      have hp := lineMap_notMem_vertices hab h2.1 h2.2 habK
      have hpB : AffineMap.lineMap a b (1 / 2 : ℝ) ∉ (K.boundary 2).vertices := fun h => hp (hBK h)
      rw [boundary_splitEdge hK.1.card_le] at hB
      rcases SimplicialCochain.mem_splitEdge_cases hp ht' with ⟨hpt, htK, hn⟩ | ⟨hpt, hn, htK⟩
      · refine ⟨⟨htK, hc, fun e het hce => ?_⟩, ?_⟩
        · exact ((SimplicialCochain.mem_splitEdge_iff_of_avoid hpB fun h => hpt (het h)).1
            (hB e het hce)).1
        · rintro rfl
          exact hn (by simp [Finset.insert_subset_iff])
      · exfalso
        have hcu : (t'.erase (AffineMap.lineMap a b (1 / 2 : ℝ))).card = 2 := by
          rw [Finset.card_erase_of_mem hpt, hc]
        obtain ⟨z, hz, hzab⟩ : ∃ z ∈ t'.erase (AffineMap.lineMap a b (1 / 2 : ℝ)),
            z ∉ ({a, b} : Finset V) := by
          by_contra h
          push Not at h
          exact hn (Finset.eq_of_subset_of_card_le h (by rw [hcu, Finset.card_pair hab])).symm.le
        obtain ⟨hzp, hzt⟩ := Finset.mem_erase.1 hz
        have hpz := hB {AffineMap.lineMap a b (1 / 2 : ℝ), z}
          (Finset.insert_subset hpt (Finset.singleton_subset_iff.2 hzt))
          (Finset.card_pair hzp.symm)
        rcases SimplicialCochain.mem_splitEdge_cases hpB hpz with ⟨h, -⟩ | ⟨-, -, h⟩
        · exact h (Finset.mem_insert_self _ _)
        · rw [Finset.erase_insert (by simpa using hzp.symm)] at h
          have := card_le_of_mem_boundary h
          rw [Finset.card_union_of_disjoint (by simpa using hzab), Finset.card_pair hab] at this
          simp at this) ⟨hK, hQK⟩
  -- inner edges with both ends in the boundary
  obtain ⟨K₂, ⟨hK₂, hQ₂, h₂⟩, h₂'⟩ := exists_eq_empty_of_remove (K := K₁)
    (P := fun K => IsSurfaceComplex K ∧ Q K ∧ {t | t ∈ K.faces ∧ t.card = 3 ∧
      ∀ e ⊆ t, e.card = 2 → e ∈ (K.boundary 2).faces} = ∅)
    (D := fun K => {e | e ∈ K.faces ∧ e.card = 2 ∧ e ∉ (K.boundary 2).faces ∧
      ∀ y ∈ e, {y} ∈ (K.boundary 2).faces})
    (fun K hK => hK.1.finite.subset fun t ht => ht.1) (fun K hK t ht => by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht.2.1
      have hp := lineMap_notMem_vertices hab h2.1 h2.2 ht.1
      have hpB : AffineMap.lineMap a b (1 / 2 : ℝ) ∉ (K.boundary 2).vertices := fun h => hp (hBK h)
      have hB : (K.splitEdge hab h2.1 h2.2).boundary 2 = K.boundary 2 := by
        rw [boundary_splitEdge hK.1.card_le, splitEdge_eq_self ht.2.2.1]
      refine ⟨K.splitEdge hab h2.1 h2.2, ⟨hK.1.splitEdge, hQ K hK.2.1 a b _ hab h2.1 h2.2, ?_⟩, ?_⟩
      · refine Set.eq_empty_iff_forall_notMem.2 fun t' ⟨ht', hc, hB'⟩ => ?_
        rw [hB] at hB'
        rcases SimplicialCochain.mem_splitEdge_cases hp ht' with ⟨-, htK, -⟩ | ⟨hpt, -⟩
        · exact Set.eq_empty_iff_forall_notMem.1 hK.2.2 t' ⟨htK, hc, hB'⟩
        · obtain ⟨z, hz⟩ : (t'.erase (AffineMap.lineMap a b (1 / 2 : ℝ))).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hpt, hc]
            norm_num
          obtain ⟨hzp, hzt⟩ := Finset.mem_erase.1 hz
          exact SimplicialCochain.notMem_of_notMem_vertices hpB
            (hB' {AffineMap.lineMap a b (1 / 2 : ℝ), z}
              (Finset.insert_subset hpt (Finset.singleton_subset_iff.2 hzt))
              (Finset.card_pair hzp.symm)) (Finset.mem_insert_self _ _)
      · rintro e ⟨he, hc, heB, hy⟩
        rw [hB] at heB hy
        have hpe : AffineMap.lineMap a b (1 / 2 : ℝ) ∉ e := fun h => hpB (hy _ h)
        obtain ⟨heK, hn⟩ := (SimplicialCochain.mem_splitEdge_iff_of_avoid hp hpe).1 he
        exact ⟨⟨heK, hc, heB, hy⟩, fun h => hn h.symm.le⟩) ⟨hK₁, hQ₁, h₁⟩
  have hedge : ∀ e ∈ K₂.faces, e.card = 2 → (∀ y ∈ e, {y} ∈ (K₂.boundary 2).faces) →
      e ∈ (K₂.boundary 2).faces := fun e he hc hy => by
    by_contra h
    exact Set.eq_empty_iff_forall_notMem.1 h₂' e ⟨he, hc, h, hy⟩
  refine ⟨K₂, hK₂, hQ₂, fun t ht hy => ?_⟩
  have hc := hK₂.card_le t ht
  have hpos := Finset.card_pos.2 (K₂.nonempty_of_mem_faces ht)
  obtain hc | hc | hc : t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hc
    exact hy y (Finset.mem_singleton_self y)
  · exact hedge t ht hc hy
  · refine absurd ⟨ht, hc, fun e het hce => hedge e (K₂.down_closed ht het ?_) hce fun y h =>
      hy y (het h)⟩ (Set.eq_empty_iff_forall_notMem.1 h₂ t)
    exact Finset.card_pos.1 (by omega)

omit [DecidableEq V] in
/-- A point of the polyhedron at which the coordinates have constant signs on the faces is a
vertex. -/
theorem singleton_mem_faces_of_sign {k : ℕ} {K : SimplicialComplex ℝ (Fin k → ℝ)}
    {p : Fin k → ℝ} (hp : p ∈ K.space) (h : ∀ s ∈ K.faces, ∀ j,
      (∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), 0 ≤ x j - p j) ∨
        ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), x j - p j ≤ 0) : {p} ∈ K.faces := by
  obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
  obtain ⟨w, hw, hw1, hwp⟩ := Finset.mem_convexHull'.1 hps
  obtain ⟨v, hv, hwv⟩ : ∃ v ∈ s, w v ≠ 0 := by
    by_contra! h
    rw [Finset.sum_eq_zero h] at hw1
    exact zero_ne_one hw1
  suffices v = p by
    subst this
    exact K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  funext j
  have hsum : ∑ y ∈ s, w y * (y j - p j) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    rw [sub_eq_zero, ← hwp]
    simp
  have hmem : ∀ y ∈ s, y ∈ convexHull ℝ (s : Set (Fin k → ℝ)) := fun y hy =>
    subset_convexHull ℝ _ hy
  have : w v * (v j - p j) = 0 := by
    rcases h s hs j with h | h
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
        mul_nonneg (hw y hy) (h y (hmem y hy))).1 hsum v hv
    · exact (Finset.sum_eq_zero_iff_of_nonpos fun y hy =>
        mul_nonpos_of_nonneg_of_nonpos (hw y hy) (h y (hmem y hy))).1 hsum v hv
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hwv)

omit [DecidableEq V] in
/-- **Fine triangulations of a surface.** A triangulated surface has a subdivision with given inner
points as vertices, these apart from each other and from the boundary, with a full boundary, on
whose faces given affine functionals have constant signs, and so fine that the faces that meet the
star of a vertex lie in one set of a given cover. -/
theorem exists_fine_surface {k : ℕ} {C : SimplicialComplex ℝ (Fin k → ℝ)}
    (hC : IsSurfaceComplex C) {ι : Type*} {N : ι → Set (Fin k → ℝ)}
    (hN : ∀ x ∈ C.space, ∃ i, N i ∈ 𝓝[C.space] x) {A : Set ((Fin k → ℝ) →ᵃ[ℝ] ℝ)}
    (hA : A.Finite) {S : Finset (Fin k → ℝ)} (hS : ↑S ⊆ C.space \ (C.boundary 2).space) :
    ∃ K : SimplicialComplex ℝ (Fin k → ℝ), IsSurfaceComplex K ∧ K.space = C.space ∧
      (K.boundary 2).space = (C.boundary 2).space ∧ (∀ x ∈ S, {x} ∈ K.faces) ∧
      (∀ t ∈ K.faces, ∀ x ∈ t, x ∈ S → ∀ y ∈ t,
        (y ∈ S → y = x) ∧ y ∉ (C.boundary 2).space) ∧
      (∀ t ∈ K.faces, (∀ y ∈ t, y ∈ (C.boundary 2).space) → t ∈ (K.boundary 2).faces) ∧
      (∀ s ∈ K.faces, ∀ ℓ ∈ A, (∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), 0 ≤ ℓ x) ∨
        ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), ℓ x ≤ 0) ∧
      ∀ v, {v} ∈ K.faces → ∃ i, ∀ t ∈ K.faces, v ∈ t → ∀ w ∈ t, ∀ s ∈ K.faces, w ∈ s →
        convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ N i := by
  classical
  have hcpt : IsCompact C.space := SimplicialCochain.isCompact_space hC.finite
  have hbdry : IsClosed (C.boundary 2).space := (SimplicialCochain.isCompact_space
    (hC.finite.subset fun s (hs : s ∈ (C.boundary 2).faces) => hs.1)).isClosed
  -- a number that makes sets small enough
  have hU : ∀ x ∈ C.space, ∃ U ∈ 𝓝[C.space] x, (∃ i, U ⊆ N i) ∧
      ∀ x ∈ U, x ∈ S → ∀ y ∈ U, (y ∈ S → y = x) ∧ y ∉ (C.boundary 2).space := by
    intro x hx
    obtain ⟨i, hi⟩ := hN x hx
    by_cases hxS : x ∈ S
    · refine ⟨N i ∩ (((S.erase x : Finset _) : Set (Fin k → ℝ))ᶜ ∩ (C.boundary 2).spaceᶜ),
        Filter.inter_mem hi (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
          ((S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
          (hbdry.isOpen_compl.mem_nhds (hS hxS).2))), ⟨i, Set.inter_subset_left⟩, ?_⟩
      have hone : ∀ y ∈ N i ∩ (((S.erase x : Finset _) : Set (Fin k → ℝ))ᶜ ∩
          (C.boundary 2).spaceᶜ), y ∈ S → y = x := fun y hy hyS => by
        by_contra h
        exact hy.2.1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h, hyS⟩))
      exact fun z hz hzS y hy => ⟨fun hyS => (hone y hy hyS).trans (hone z hz hzS).symm, hy.2.2⟩
    · refine ⟨N i ∩ (S : Set (Fin k → ℝ))ᶜ, Filter.inter_mem hi (mem_nhdsWithin_of_mem_nhds
        (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hxS)), ⟨i, Set.inter_subset_left⟩, ?_⟩
      exact fun z hz hzS => absurd hzS hz.2
  choose! U hU hUN hUS using hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhdsWithin' hcpt
    fun x hx => hU x hx
  -- subdivisions of edges keep the surface and refine its faces
  let Q : SimplicialComplex ℝ (Fin k → ℝ) → SimplicialComplex ℝ (Fin k → ℝ) → Prop := fun K₀ K =>
    IsSurfaceComplex K ∧ K.space = C.space ∧ (K.boundary 2).space = (C.boundary 2).space ∧
      ∀ σ ∈ K.faces, ∃ s ∈ K₀.faces,
        convexHull ℝ (σ : Set (Fin k → ℝ)) ⊆ convexHull ℝ (s : Set (Fin k → ℝ))
  have hQ : ∀ K₀ K, Q K₀ K → ∀ (a b : Fin k → ℝ) (θ : ℝ) (hab : a ≠ b) (h0 : 0 < θ) (h1 : θ < 1),
      Q K₀ (K.splitEdge hab h0 h1) := by
    intro K₀ K ⟨h, hsp, hB, href⟩ a b θ hab h0 h1
    refine ⟨h.splitEdge, (space_splitEdge hab h0 h1).trans hsp, ?_, fun σ hσ => ?_⟩
    · rw [boundary_splitEdge h.card_le, space_splitEdge, hB]
    · obtain ⟨τ, hτ, hστ⟩ := exists_convexHull_subset_of_mem_faces_splitEdge hab h0 h1 hσ
      obtain ⟨s, hs, hτs⟩ := href τ hτ
      exact ⟨s, hs, hστ.trans hτs⟩
  obtain ⟨K₁, hQ₁, hK₁, -, -, hsmall⟩ := SimplicialCochain.exists_small_subdivision (Q C) (hQ C)
    hC.finite ⟨hC, rfl, rfl, fun σ hσ => ⟨σ, hσ, subset_rfl⟩⟩ (half_pos hδ)
  obtain ⟨K₂, hQ₂, hK₂, -, -, hsign⟩ := exists_sign_subdivision_of_invariant (Q K₁) (hQ K₁) K₁ hK₁
    ⟨hQ₁.1, hQ₁.2.1, hQ₁.2.2.1, fun σ hσ => ⟨σ, hσ, subset_rfl⟩⟩
    (L := A ∪ (fun q : Fin k × (Fin k → ℝ) =>
      (LinearMap.proj q.1 : (Fin k → ℝ) →ₗ[ℝ] ℝ).toAffineMap -
        AffineMap.const ℝ (Fin k → ℝ) (q.2 q.1)) '' (Set.univ ×ˢ S))
    (hA.union ((Set.finite_univ.prod S.finite_toSet).image _))
  have hS₂ : ∀ x ∈ S, {x} ∈ K₂.faces := fun x hx =>
    singleton_mem_faces_of_sign (hQ₂.2.1 ▸ (hS hx).1) fun s hs j => by
      simpa using hsign s hs _ (Or.inr ⟨(j, x), ⟨Set.mem_univ _, hx⟩, rfl⟩)
  obtain ⟨K, hK, ⟨⟨-, hsp, hB, href⟩, hSK⟩, hfull⟩ := hQ₂.1.exists_full_boundary
    (Q := fun K => Q K₂ K ∧ ∀ x ∈ S, {x} ∈ K.faces)
    (fun K h a b θ hab h0 h1 => ⟨hQ K₂ K h.1 a b θ hab h0 h1,
      fun x hx => singleton_mem_faces_splitEdge hab h0 h1 (h.2 x hx)⟩)
    ⟨⟨hQ₂.1, hQ₂.2.1, hQ₂.2.2.1, fun σ hσ => ⟨σ, hσ, subset_rfl⟩⟩, hS₂⟩
  have hdist : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set (Fin k → ℝ)), ∀ y ∈ s,
      dist x y < δ / 2 := by
    intro s hs x hx y hy
    obtain ⟨s₂, hs₂, h₂⟩ := href s hs
    obtain ⟨s₁, hs₁, h₁⟩ := hQ₂.2.2.2 s₂ hs₂
    obtain ⟨x', hx', y', hy', h⟩ := convexHull_exists_dist_ge2 (h₁ (h₂ hx))
      (h₁ (h₂ (subset_convexHull ℝ _ hy)))
    exact h.trans_lt (hsmall s₁ hs₁ x' hx' y' hy')
  have hmem : ∀ s ∈ K.faces, convexHull ℝ (s : Set (Fin k → ℝ)) ⊆ C.space := fun s hs =>
    hsp ▸ K.convexHull_subset_space hs
  have hvert : ∀ s ∈ K.faces, ∀ x ∈ s, x ∈ C.space := fun s hs x hx =>
    hmem s hs (subset_convexHull ℝ _ hx)
  refine ⟨K, hK, hsp, hB, hSK, fun t ht x hx hxS y hy => ?_, fun t ht hy => ?_, fun s hs ℓ hℓ => ?_,
    fun v hv => ?_⟩
  · obtain ⟨z, hz⟩ := hδU x (hvert t ht x hx)
    refine hUS z z.2 x (hz ⟨?_, hvert t ht x hx⟩) hxS y (hz ⟨?_, hvert t ht y hy⟩)
    · exact (dist_self x).trans_lt hδ
    · exact (hdist t ht x (subset_convexHull ℝ _ hx) y hy).trans (half_lt_self hδ)
  · refine hfull t ht fun y hyt => ?_
    have hyK : {y} ∈ K.faces := K.down_closed ht (Finset.singleton_subset_iff.2 hyt)
      (Finset.singleton_nonempty y)
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 (hB ▸ hy y hyt)
    exact (K.boundary 2).down_closed hs (Finset.singleton_subset_iff.2
      ((vertex_mem_convexHull_iff hyK hs.1).1 hys)) (Finset.singleton_nonempty y)
  · obtain ⟨s₂, hs₂, h₂⟩ := href s hs
    exact (hsign s₂ hs₂ ℓ (Or.inl hℓ)).imp (fun h x hx => h x (h₂ hx)) fun h x hx => h x (h₂ hx)
  · have hvC := hvert _ hv v (Finset.mem_singleton_self v)
    obtain ⟨z, hz⟩ := hδU v hvC
    obtain ⟨i, hi⟩ := hUN z z.2
    refine ⟨i, fun t ht hvt w hwt s hs hws x hx => hi (hz ⟨?_, hmem s hs hx⟩)⟩
    have h := hdist s hs x hx w hws
    have h' := hdist t ht w (subset_convexHull ℝ _ hwt) v hvt
    have := dist_triangle v w x
    rw [dist_comm v w, dist_comm w x] at this
    exact show dist v x < δ by linarith

end FurtherTheory.RegionGleam
