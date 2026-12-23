/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Pattern
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.Purity
import Canon.Lemmas.Triangulation.SurfaceStar

/-!
# The triangles of a triangulated surface make a pattern

## Main results

* `FurtherTheorems.GraphHQFT.exists_surfacePattern`: a closed oriented surface has a pattern of
  triangles.
-/

open Set Function
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (SurfacePattern)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {T : TriangulationB X}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- A triangle is an edge and the opposite vertex. -/
theorem insert_face (a : T.Simplex 2 × Fin 3) :
    insert (a.1.vertex a.2) (a.1.face a.2).1 = a.1.1 :=
  Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ _)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- An edge of a triangle is known by itself and the opposite vertex. -/
theorem edge_ext {a b : T.Simplex 2 × Fin 3} (h : a.1.face a.2 = b.1.face b.2)
    (h' : a.1.vertex a.2 = b.1.vertex b.2) : a = b := by
  have e : a.1 = b.1 := Subtype.ext (by rw [← insert_face a, ← insert_face b, h, h'])
  obtain ⟨s, i⟩ := a
  obtain ⟨s', j⟩ := b
  obtain rfl : s = s' := e
  exact Prod.ext rfl (s.face_injective h)

/-- The triangle on the other side of an edge. -/
theorem exists_mate (a : T.Simplex 2 × Fin 3) : ∃ b : T.Simplex 2 × Fin 3, b ≠ a ∧
    b.1.face b.2 = a.1.face a.2 ∧ ∀ c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 →
      c = a ∨ c = b := by
  obtain ⟨v, w, hvw, ht⟩ := Finset.card_eq_two.1 (a.1.face a.2).2.2
  have hte : ({v, w} : Finset (Fin T.numVertices)) ∈ T.faces := ht ▸ (a.1.face a.2).2.1
  obtain ⟨x, y, hxy, h⟩ := T.exists_two_cofaces hvw hte
  -- the opposite vertices
  have hop : ∀ c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 →
      c.1.vertex c.2 = x ∨ c.1.vertex c.2 = y := fun c hc => by
    have hn : c.1.vertex c.2 ∉ (c.1.face c.2).1 := Finset.notMem_erase _ _
    rw [hc, ht, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    refine (h _).1 ⟨hn.1, hn.2, ?_⟩
    rw [← ht, ← hc, insert_face]
    exact c.1.2.1
  have hex : ∀ u, u = x ∨ u = y → ∃ c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 ∧
      c.1.vertex c.2 = u := fun u hu => by
    obtain ⟨hv, hw, hf⟩ := (h u).2 hu
    let s : T.Simplex 2 := ⟨{u, v, w}, hf, Finset.card_eq_three.2 ⟨u, v, w, hv, hw, hvw, rfl⟩⟩
    obtain ⟨i, hi⟩ : ∃ i, s.vertex i = u := by
      have := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸
        (Finset.mem_coe.2 (Finset.mem_insert_self u {v, w}))
      exact this
    refine ⟨(s, i), Subtype.ext ?_, hi⟩
    show s.1.erase (s.vertex i) = _
    rw [hi, ht]
    exact Finset.erase_insert (by simp [hv, hw])
  rcases hop a rfl with hx | hy
  · obtain ⟨b, hb, hb'⟩ := hex y (.inr rfl)
    refine ⟨b, fun e => hxy (hx.symm.trans ((congrArg (fun c : T.Simplex 2 × Fin 3 =>
      c.1.vertex c.2) e).symm.trans hb')), hb, fun c hc => ?_⟩
    rcases hop c hc with e | e
    exacts [.inl (edge_ext hc (e.trans hx.symm)), .inr (edge_ext (hc.trans hb.symm)
      (e.trans hb'.symm))]
  · obtain ⟨b, hb, hb'⟩ := hex x (.inl rfl)
    refine ⟨b, fun e => hxy (hb'.symm.trans ((congrArg (fun c : T.Simplex 2 × Fin 3 =>
      c.1.vertex c.2) e).trans hy)), hb, fun c hc => ?_⟩
    rcases hop c hc with e | e
    exacts [.inr (edge_ext (hc.trans hb.symm) (e.trans hb'.symm)), .inl (edge_ext hc
      (e.trans hy.symm))]

section Glue

variable {mate : T.Simplex 2 × Fin 3 → T.Simplex 2 × Fin 3}

/-- A point of an edge and the same point on the triangle across. -/
def CrossStep (mate : T.Simplex 2 × Fin 3 → T.Simplex 2 × Fin 3)
    (z z' : T.Simplex 2 × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k q, z.2 = stdSimplex.map (Fin.succAbove k) q ∧
    z' = ((mate (z.1, k)).1, stdSimplex.map (mate (z.1, k)).2.succAbove q)

variable
  (honly : ∀ a c : T.Simplex 2 × Fin 3, c.1.face c.2 = a.1.face a.2 → c = a ∨ c = mate a)

include honly

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Equal points of an edge of two triangles. -/
theorem eqvGen_of_face_eq {s s' : T.Simplex 2} {k k' : Fin 3} (hk : s'.face k' = s.face k)
    {x x' : stdSimplex ℝ (Fin 3)} (hx : x k = 0) (h : s.toSingular x = s'.toSingular x') :
    EqvGen (CrossStep mate) (s, x) (s', x') := by
  rcases honly (s, k) (s', k') hk with e | e
  · obtain rfl := congrArg Prod.fst e
    rw [s'.isEmbedding_toSingular.injective h]
    exact .refl _
  · obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq k x hx
    refine .rel _ _ ⟨k, q, rfl, ?_⟩
    rw [← e]
    refine Prod.ext rfl (s'.isEmbedding_toSingular.injective ?_)
    rw [← h, s.toSingular_map_succAbove, s'.toSingular_map_succAbove, hk]

/-- **Equal points are joined across edges.** -/
theorem eqvGen_of_toSingular_eq {s s' : T.Simplex 2} {x x' : stdSimplex ℝ (Fin 3)}
    (h : s.toSingular x = s'.toSingular x') : EqvGen (CrossStep mate) (s, x) (s', x') := by
  classical
  -- the vertices of the first triangle that bound the point are on the second
  have hmem : ∀ l, x l ≠ 0 → s.vertex l ∈ s'.1 := fun l hl => by
    by_contra hv
    have h₂ := congrFun (TriangulationB.Simplex.map_vertex_eq_of_toSingular_eq h) (s.vertex l)
    rw [s.map_vertex_apply] at h₂
    exact hl (h₂.trans ((AbstractSimplicialComplex.map_mem_closedFace s'.vertex
      (Finset.orderEmbOfFin_mem _ _) x').2 _ hv))
  by_cases hall : ∀ k, x k ≠ 0
  · obtain rfl := TriangulationB.Simplex.eq_of_toSingular_eq hall h.symm
    rw [s'.isEmbedding_toSingular.injective h]
    exact .refl _
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  by_cases hedge : ∀ l, l ≠ k → x l ≠ 0
  · obtain ⟨k', hk'⟩ := TriangulationB.Simplex.exists_face_eq (t := s.face k) (s := s') fun v hv =>
      by
      obtain ⟨hv, hvs⟩ := Finset.mem_erase.1 hv
      obtain ⟨l, rfl⟩ : ∃ l, s.vertex l = v := by
        have := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 hvs)
        exact this
      exact hmem l (hedge l fun e => hv (congrArg s.vertex e))
    exact eqvGen_of_face_eq honly hk' hk h
  -- the point is a vertex
  push Not at hedge
  obtain ⟨l, hl, hxl⟩ := hedge
  obtain ⟨m, hm⟩ : ∃ m, ∀ j, j ≠ m → x j = 0 := by
    have : ∀ k l : Fin 3, l ≠ k → ∃ m, ∀ j, j ≠ m → j = k ∨ j = l := by decide
    obtain ⟨m, hm⟩ := this k l hl
    exact ⟨m, fun j hj => (hm j hj).elim (fun e => e ▸ hk) fun e => e ▸ hxl⟩
  have hxm : x m ≠ 0 := fun e => by
    have h₁ := stdSimplex.sum_eq_one x
    rw [Finset.sum_eq_zero fun j _ => (em (j = m)).elim (fun e' => e' ▸ e) (hm j)] at h₁
    exact zero_ne_one h₁
  set w := s.vertex m
  set p := s.toSingular x with hp
  have hvert : ∀ (r : T.Simplex 2), ∀ v ∈ r.1, ∃ i, r.vertex i = v := fun r v hv => by
    have := (Finset.range_orderEmbOfFin r.1 r.2.2) ▸ (Finset.mem_coe.2 hv)
    exact this
  have hzero : ∀ (r : T.Simplex 2) (y : stdSimplex ℝ (Fin 3)), r.toSingular y = p →
      ∀ i, r.vertex i ≠ w → y i = 0 := fun r y hy i hi => by
    have h₁ := congrFun (TriangulationB.Simplex.map_vertex_eq_of_toSingular_eq (hy.trans hp))
      (r.vertex i)
    rw [r.map_vertex_apply] at h₁
    rw [h₁]
    by_cases his : r.vertex i ∈ s.1
    · obtain ⟨j, hj⟩ := hvert s _ his
      rw [← hj, s.map_vertex_apply]
      exact hm j fun e => hi (by rw [← hj, e])
    · exact (AbstractSimplicialComplex.map_mem_closedFace s.vertex
        (Finset.orderEmbOfFin_mem _ _) x).2 _ his
  -- the classes of the point on a triangle
  let F : Finset (Fin T.numVertices) → Set (Quot (CrossStep mate)) := fun r =>
    {c | ∃ z : T.Simplex 2 × stdSimplex ℝ (Fin 3), Quot.mk _ z = c ∧ z.1.1 = r ∧
      z.1.toSingular z.2 = p}
  have hF : ∀ v, v ≠ w → ∀ a b, ({a, v, w} : Finset (Fin T.numVertices)) ∈ T.faces →
      a ≠ v → a ≠ w → ({b, v, w} : Finset (Fin T.numVertices)) ∈ T.faces → b ≠ v → b ≠ w →
      F {a, v, w} ⊆ F {b, v, w} := by
    rintro v hv a b - hav haw hb hbv hbw _ ⟨⟨r, y⟩, rfl, hr, hy⟩
    simp only at hr hy
    let r' : T.Simplex 2 := ⟨{b, v, w}, hb, Finset.card_eq_three.2 ⟨b, v, w, hbv, hbw, hv, rfl⟩⟩
    obtain ⟨i, hi⟩ := hvert r a (by rw [hr]; simp)
    obtain ⟨i', hi'⟩ := hvert r' b (Finset.mem_insert_self _ _)
    have hii : r'.face i' = r.face i := by
      refine Subtype.ext ?_
      show r'.1.erase (r'.vertex i') = r.1.erase (r.vertex i)
      rw [hi, hi', hr]
      exact (Finset.erase_insert (by simp [hbv, hbw])).trans
        (Finset.erase_insert (by simp [hav, haw])).symm
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq i y (hzero r y hy i (by rwa [hi]))
    have hq : r'.toSingular (stdSimplex.map i'.succAbove q) = p := by
      rw [← hy, r.toSingular_map_succAbove, r'.toSingular_map_succAbove, hii]
    exact ⟨(r', stdSimplex.map i'.succAbove q), (Quot.eqvGen_sound (eqvGen_of_face_eq honly hii
      (stdSimplex.map_succAbove_apply_self i q) (hy.trans hq.symm))).symm, rfl, hq⟩
  have hFs := T.eq_of_forall_edge_eq w F
    (fun v hv a b ha hav haw hb hbv hbw => (hF v hv a b ha hav haw hb hbv hbw).antisymm
      (hF v hv b a hb hbv hbw ha hav haw)) s.2.1 s.2.2 (Finset.orderEmbOfFin_mem _ _ _) s'.2.1
    s'.2.2 (hmem m hxm)
  obtain ⟨⟨r, y⟩, hz, hr, hy⟩ : Quot.mk (CrossStep mate) (s, x) ∈ F s'.1 :=
    hFs ▸ ⟨(s, x), rfl, rfl, rfl⟩
  obtain rfl : r = s' := Subtype.ext hr
  obtain rfl : y = x' := r.isEmbedding_toSingular.injective (hy.trans h)
  exact (Quot.eqvGen_exact hz).symm

end Glue

/-- **A closed oriented surface has a pattern of triangles.** -/
theorem exists_surfacePattern (S : BordismB.ClosedOrientedManifold 2) :
    Nonempty (SurfacePattern S) := by
  classical
  obtain ⟨T, hT⟩ := FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 2) S.carrier
  obtain ⟨σ, -, hσ⟩ := hT.exists_signs_cancel S.orientation (d := 1) finrank_euclideanSpace_fin
  choose mate hne hface honly using exists_mate (T := T)
  let e : Fin (Fintype.card (T.Simplex 2)) ≃ T.Simplex 2 := (Fintype.equivFin _).symm
  have hmm : ∀ a, mate (mate a) = a := fun a =>
    (honly a _ ((hface (mate a)).trans (hface a))).resolve_right (hne (mate a))
  refine ⟨{
    card := Fintype.card (T.Simplex 2)
    tri := fun i => (e i).toSingular
    positive := fun i => decide (σ (e i) = 1)
    mate := fun a => (e.symm (mate (e a.1, a.2)).1, (mate (e a.1, a.2)).2)
    mate_mate := fun a => by simp [hmm]
    mate_ne := fun a h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact hne (e a.1, a.2) (Prod.ext (e.symm_apply_eq.1 h₁) h₂)
    tri_edge := fun a q => by
      rw [Equiv.apply_symm_apply, (e a.1).toSingular_map_succAbove,
        TriangulationB.Simplex.toSingular_map_succAbove, hface]
    direction := fun a => ?_
    glued := fun z z' h => ?_
    surjective := fun p => ?_
    vertex_injective := fun i l l' h => ?_ }⟩
  · set b := mate (e a.1, a.2) with hb
    have h := hσ ((e a.1).face a.2) stdSimplex.barycenter
      (fun i => inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      BoundarylessManifold.isInteriorPoint
    rw [← Fintype.sum_prod_type' fun (s : T.Simplex 2) (i : Fin 3) =>
        if s.face i = (e a.1).face a.2 then (-1 : ℤ) ^ (i : ℕ) * ((σ s : ℤˣ) : ℤ) else 0,
      Finset.sum_eq_add (e a.1, a.2) b (hne _).symm (fun c _ hc => if_neg fun e' =>
        (honly (e a.1, a.2) c e').elim hc.1 hc.2) (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, if_pos (hface _)] at h
    simp only [Equiv.apply_symm_apply]
    have key : ∀ (i j : Fin 3) (u v : ℤˣ), (-1 : ℤ) ^ (i : ℕ) * (u : ℤ) + (-1) ^ (j : ℕ) * v = 0 →
        (decide (u = 1) == decide (i = 1)) = !(decide (v = 1) == decide (j = 1)) := by decide
    exact key _ _ _ _ h
  · have key : ∀ y y', EqvGen (CrossStep mate) y y' → EqvGen (fun z z' =>
        ∃ k q, z.2 = stdSimplex.map (Fin.succAbove k) q ∧
          z' = (e.symm (mate (e z.1, k)).1, stdSimplex.map (mate (e z.1, k)).2.succAbove q))
        (e.symm y.1, y.2) (e.symm y'.1, y'.2) := by
      intro y y' hy
      induction hy with
      | rel y y' hyy =>
        obtain ⟨k, q, hq, rfl⟩ := hyy
        exact .rel _ _ ⟨k, q, hq, by simp⟩
      | refl y => exact .refl _
      | symm y y' _ ih => exact ih.symm _ _
      | trans y y' y'' _ _ ih ih' => exact ih.trans _ _ _ ih'
    have := key _ _ (eqvGen_of_toSingular_eq honly h)
    simpa using this
  · obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective p
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    obtain ⟨t, ht, hc, hst⟩ := hT.exists_top_containing hs
    rw [finrank_euclideanSpace_fin] at hc
    obtain ⟨x, hx⟩ := TriangulationB.Simplex.mem_range_toSingular (⟨t, ht, hc⟩ : T.Simplex 2)
      (y := y) ⟨hys.1, fun i hi => hys.2 i fun h => hi (hst h)⟩
    exact ⟨e.symm ⟨t, ht, hc⟩, x, by rw [Equiv.apply_symm_apply, hx]⟩
  · have h' := congrFun (congrArg Subtype.val ((e i).isEmbedding_toSingular.injective h)) l'
    by_contra hne'
    simp [Ne.symm hne'] at h'

end FurtherTheorems.GraphHQFT

end
