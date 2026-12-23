/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue
import Canon.Lemmas.HQFT.StateSum.Relative.Collar
import Canon.Lemmas.SimplicialComplex.CollarEmbedding
import Canon.Lemmas.Triangulation.Purity

/-!
# The state sum of a collar is a finite sum

The weights of the collar of a marked surface at the edges and triangles of its two ends are
those of the colourings, elsewhere those of the degrees of the feet; every triangle with a
centre lies in a tetrahedron, so the terms of its state sum have finite support.

* `HQFT.StateSum.Reps.finite_support_positionalTerm`,
  `HQFT.StateSum.Reps.lt_rank_of_positionalTerm_ne_zero`: terms of representatives.
* `HQFT.StateSum.Mark.exists_triangle_superset`: a marked surface is pure.
* `HQFT.StateSum.Mark.finite_support_collarTerm`: the finite support.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V : Type*} [LinearOrder U] [LinearOrder V] {L : PreAbstractSimplicialComplex U}
  {A : Set (Finset V)} {ι : U → V}

/-- An ordered edge of a cone cylinder lies in the bottom, in the top or ends at a centre. -/
theorem ordEdge_collar_cases (e : (collar L A singleton ι).OrdEdge) :
    (∃ u v, u < v ∧ {u, v} ∈ L.faces ∧ e.1 = (bottom u, bottom v)) ∨
      (∃ u v, u < v ∧ {u, v} ∈ A ∧ e.1 = (top u, top v)) ∨ ∃ σ, e.1.2 = centre σ := by
  obtain ⟨⟨x, y⟩, hxy, hm⟩ := e
  obtain ⟨-, -, hB, -, -, hdown⟩ := hm
  rcases y with v' | u' | σ'
  · rcases x with v | u | σ
    · exact Or.inr (Or.inl ⟨v, v', top_lt_top.1 hxy, hdown _
        (fun z hz => mem_topPart.2 (by simp at hz ⊢; exact hz)) ⟨v, by simp⟩, rfl⟩)
    · exact absurd hxy (top_lt_bottom _ _).not_gt
    · exact absurd hxy (top_lt_centre _ _).not_gt
  · have hB' := hB.resolve_left fun h => Finset.notMem_empty u' (h ▸ mem_bottomPart.2 (by simp))
    rcases x with v | u | σ
    · exact absurd hB'.1 fun h => Finset.notMem_empty v (h ▸ mem_topPart.2 (by simp))
    · refine Or.inl ⟨u, u', bottom_lt_bottom.1 hxy, mem_faces_of_subset hB'.2
        (fun z hz => mem_bottomPart.2 (by simp at hz ⊢; exact hz)) ⟨u, by simp⟩, rfl⟩
    · exact absurd hxy (bottom_lt_centre _ _).not_gt
  · exact Or.inr (Or.inr ⟨σ', rfl⟩)

/-- An ordered triangle of a cone cylinder lies in the bottom, in the top or ends at a centre. -/
theorem ordTriangle_collar_cases (t : (collar L A singleton ι).OrdTriangle) :
    (∃ a b c, a < b ∧ b < c ∧ {a, b, c} ∈ L.faces ∧ t.1 = (bottom a, bottom b, bottom c)) ∨
      (∃ a b c, a < b ∧ b < c ∧ {a, b, c} ∈ A ∧ t.1 = (top a, top b, top c)) ∨
        ∃ σ, t.1.2.2 = centre σ := by
  obtain ⟨⟨x, y, z⟩, hxy, hyz, hm⟩ := t
  obtain ⟨-, -, hB, -, -, hdown⟩ := hm
  rcases z with v | u | σ
  rotate_left 2
  · exact Or.inr (Or.inr ⟨σ, rfl⟩)
  · rcases y with v₂ | u₂ | σ₂
    · rcases x with v₁ | u₁ | σ₁
      · refine Or.inr (Or.inl ⟨v₁, v₂, v, top_lt_top.1 hxy, top_lt_top.1 hyz, hdown _
          (fun w hw => mem_topPart.2 (by simp at hw ⊢; exact hw)) ⟨v₁, by simp⟩, rfl⟩)
      · exact absurd hxy (top_lt_bottom _ _).not_gt
      · exact absurd hxy (top_lt_centre _ _).not_gt
    · exact absurd hyz (top_lt_bottom _ _).not_gt
    · exact absurd hyz (top_lt_centre _ _).not_gt
  · have hB' := hB.resolve_left fun h => Finset.notMem_empty u (h ▸ mem_bottomPart.2 (by simp))
    have htop : ∀ v, (top v : CollarVertex U V) = x ∨ top v = y → False := fun v hv =>
      Finset.notMem_empty v (hB'.1 ▸ mem_topPart.2 (by rcases hv with h | h <;> simp [h]))
    rcases y with v₂ | u₂ | σ₂
    · exact (htop v₂ (Or.inr rfl)).elim
    · rcases x with v₁ | u₁ | σ₁
      · exact (htop v₁ (Or.inl rfl)).elim
      · refine Or.inl ⟨u₁, u₂, u, bottom_lt_bottom.1 hxy, bottom_lt_bottom.1 hyz,
          mem_faces_of_subset hB'.2 (fun w hw => mem_bottomPart.2 (by simp at hw ⊢; exact hw))
            ⟨u₁, by simp⟩, rfl⟩
      · exact absurd hxy (bottom_lt_centre _ _).not_gt
    · exact absurd hyz (bottom_lt_centre _ _).not_gt

/-- Over a pure surface an ordered triangle of the cylinder that ends at a centre is a face of a
tetrahedron. -/
theorem exists_ordTetrahedron_of_centre (hL : ∀ s ∈ L.faces, ∃ Z ∈ L.faces, s ⊆ Z ∧ Z.card = 3)
    (t : (collar L L.faces singleton id).OrdTriangle) {σ : {σ : Finset U // σ.Nonempty}}
    (hσ : t.1.2.2 = centre σ) :
    ∃ τ : (collar L L.faces singleton id).OrdTetrahedron,
      t = τ.face0 ∨ t = τ.face1 ∨ t = τ.face2 ∨ t = τ.face3 := by
  have h3 : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (CollarVertex U U)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, t.2.1.ne, (t.2.1.trans t.2.2.1).ne, t.2.2.1.ne, rfl⟩
  obtain ⟨r, hr, h4, hsub⟩ :=
    exists_card_four_of_mem_collar hL t.2.2.2 h3 ⟨σ, mem_centrePart.2 (by simp [hσ])⟩
  exact exists_ordTetrahedron_of_subset t hr h4 hsub

/-- The feet of the vertices of a simplex of the cylinder over the bottom itself lie in one
simplex of the bottom. -/
theorem exists_foot_mem_of_mem_collar {t : Finset (CollarVertex U U)}
    (ht : t ∈ (collar L L.faces singleton id).faces) :
    ∃ σ ∈ L.faces, ∀ x ∈ t, x.foot ∈ σ := by
  obtain ⟨σ, hσ, hb, htop, hc⟩ := exists_subset_of_mem_collar ht
  refine ⟨σ, hσ, fun x hx => ?_⟩
  rcases x with v | u | τ
  · simpa [CollarVertex.foot] using htop (mem_topPart.2 hx)
  · exact hb (mem_bottomPart.2 hx)
  · exact hc τ (mem_centrePart.2 hx) (Finset.min'_mem _ _)

end PreAbstractSimplicialComplex

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ)

section Terms

variable {V : Type*} [LT V] [DecidableEq V] {K : PreAbstractSimplicialComplex V} [K.IsOrdered]
  {de : V → V → R.Label → k} {wt : V → V → V → ℕ → k} {P : Set (Fin 4 → V)}

/-- A state of a nonzero term on a face of a tetrahedron is below the rank of its edges. -/
theorem Reps.lt_rank_of_positionalTerm_ne_zero (hfin : K.faces.Finite)
    {p : (K.OrdEdge → R.Label) × (K.OrdTriangle → ℕ)}
    (hp : _root_.StateSum.positionalTerm R.gp R.gn ∅ de wt K P p ≠ 0) {t : K.OrdTriangle}
    (ht : ∃ σ : K.OrdTetrahedron, t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3) :
    p.2 t < R.rank (p.1 t.edge0) (p.1 t.edge1) (p.1 t.edge2) := by
  obtain ⟨σ, hσ⟩ := ht
  have hb := R.lt_rank_of_ne_zero (a := p.1 σ.face3.edge2) (b := p.1 σ.face3.edge1)
    (c := p.1 σ.face3.edge0) (d := p.1 σ.face0.edge0) (e := p.1 σ.face0.edge1)
    (f := p.1 σ.face1.edge1) (i₀ := p.2 σ.face0) (i₁ := p.2 σ.face1) (i₂ := p.2 σ.face2)
    (i₃ := p.2 σ.face3) (by
      have := (_root_.StateSum.apply_ne_zero_of_positionalTerm hfin hp).1 σ
        fun _ => Set.notMem_empty _
      unfold _root_.StateSum.tetScalar at this
      split_ifs at this
      exacts [Or.inl this, Or.inr this])
  rcases hσ with rfl | rfl | rfl | rfl
  exacts [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

/-- A term of representatives has finite support when the labels of every edge have one degree
and every triangle is in a tetrahedron or has a bounded weight. -/
theorem Reps.finite_support_positionalTerm (hfin : K.faces.Finite) (δ : V → V → G)
    (hde : ∀ (e : K.OrdEdge) (j : R.Label), de e.1.1 e.1.2 j ≠ 0 → j.1 = δ e.1.1 e.1.2)
    (hwt : ∀ t : K.OrdTriangle, (∃ N, ∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i ≠ 0 → i < N) ∨
      ∃ σ : K.OrdTetrahedron, t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3) :
    (Function.support (_root_.StateSum.positionalTerm R.gp R.gn ∅ de wt K P)).Finite := by
  classical
  have := finite_ordEdge hfin
  have := finite_ordTriangle hfin
  let := Fintype.ofFinite K.OrdTriangle
  have hJ : (⋃ e : K.OrdEdge,
      Set.range (Sigma.mk (β := fun g => Fin (R.n g)) (δ e.1.1 e.1.2))).Finite :=
    Set.finite_iUnion fun _ => Set.finite_range _
  have hN : ∀ t : K.OrdTriangle, ∃ N, (∀ i, wt t.1.1 t.1.2.1 t.1.2.2 i ≠ 0 → i < N) ∨
      ∃ σ : K.OrdTetrahedron, t = σ.face0 ∨ t = σ.face1 ∨ t = σ.face2 ∨ t = σ.face3 := fun t =>
    (hwt t).elim (fun ⟨N, h⟩ => ⟨N, Or.inl h⟩) fun h => ⟨0, Or.inr h⟩
  choose N hN using hN
  let B := Finset.sup (hJ.toFinset ×ˢ hJ.toFinset ×ˢ hJ.toFinset)
    fun p => R.rank p.1 p.2.1 p.2.2
  have hB : ∀ {p q r}, p ∈ hJ.toFinset → q ∈ hJ.toFinset → r ∈ hJ.toFinset →
      R.rank p q r ≤ B := fun {p q r} hp hq hr =>
    Finset.le_sup (f := fun p : R.Label × R.Label × R.Label => R.rank p.1 p.2.1 p.2.2)
      (b := (p, q, r)) (by simp only [Finset.mem_product]; exact ⟨hp, hq, hr⟩)
  refine _root_.StateSum.finite_support_positionalTerm hfin hJ
    (Set.finite_Iio (max B (Finset.univ.sup N)))
    (fun e j hj => Set.mem_iUnion.2 ⟨e, ?_⟩)
    (fun a b c d e f ha hb hc hd he hf i₀ i₁ i₂ i₃ hne => ?_) fun t => ?_
  · obtain ⟨g, i⟩ := j
    obtain rfl : g = _ := hde e _ hj
    exact ⟨i, rfl⟩
  · rw [← hJ.mem_toFinset] at ha hb hc hd he hf
    obtain ⟨h0, h1, h2, h3⟩ := R.lt_rank_of_ne_zero hne
    exact ⟨lt_max_of_lt_left (h0.trans_le (hB hd he hc)),
      lt_max_of_lt_left (h1.trans_le (hB hd hf hb)),
      lt_max_of_lt_left (h2.trans_le (hB he hf ha)),
      lt_max_of_lt_left (h3.trans_le (hB hc hb ha))⟩
  · refine (hN t).imp (fun h i hi => lt_max_of_lt_right ((h i hi).trans_le ?_))
      fun ⟨σ, hσ⟩ => ⟨σ, fun _ => Set.notMem_empty _, hσ⟩
    exact Finset.le_sup (Finset.mem_univ t)

end Terms

namespace Mark

variable {M : XManifold.{u} X x 2} (m : Mark x M)

/-- Every simplex of a marked surface lies in a triangle. -/
theorem exists_triangle_superset {s : Finset (Fin m.T.numVertices)} (hs : s ∈ m.T.faces) :
    ∃ Z ∈ m.T.faces, s ⊆ Z ∧ Z.card = 3 := by
  obtain ⟨Z, hZ, hcard, hsub⟩ := m.isOfClass.exists_top_containing hs
  exact ⟨Z, hZ, hsub, hcard.trans (by rw [finrank_euclideanSpace_fin])⟩

variable (c₀ c₁ : m.Col φ R)

open Classical in
theorem collarEdgeWeight_bottom (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.collarEdgeWeight φ R c₀ c₁ (CollarVertex.bottom e.1.1) (CollarVertex.bottom e.1.2) =
      fun j => if j = m.label φ R c₀.1 e then 1 else 0 := by
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ e
  simp only [Prod.mk.injEq, CollarVertex.bottom.injEq] at h
  exact Prod.ext h.1 h.2

open Classical in
theorem collarEdgeWeight_top (e : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    m.collarEdgeWeight φ R c₀ c₁ (CollarVertex.top e.1.1) (CollarVertex.top e.1.2) =
      fun j => if j = m.label φ R c₁.1 e then R.weight j else 0 := by
  refine (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans ?_
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ e
  simp only [Prod.mk.injEq, CollarVertex.top.injEq] at h
  exact Prod.ext h.1 h.2

open Classical in
theorem collarEdgeWeight_centre
    (a : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices))
    (σ : {σ : Finset (Fin m.T.numVertices) // σ.Nonempty}) :
    m.collarEdgeWeight φ R c₀ c₁ a (CollarVertex.centre σ) =
      fun j => if j.1 = m.collarDeg φ a (CollarVertex.centre σ) then R.weight j else 0 :=
  (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h)

open Classical in
theorem collarTriangleWeight_bottom
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    m.collarTriangleWeight φ R c₀ c₁ (CollarVertex.bottom t.1.1) (CollarVertex.bottom t.1.2.1)
        (CollarVertex.bottom t.1.2.2) = fun i => if i = (c₀.2 t : ℕ) then 1 else 0 := by
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ t
  simp only [Prod.mk.injEq, CollarVertex.bottom.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

open Classical in
theorem collarTriangleWeight_top
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    m.collarTriangleWeight φ R c₀ c₁ (CollarVertex.top t.1.1) (CollarVertex.top t.1.2.1)
        (CollarVertex.top t.1.2.2) = fun i => if i = (c₁.2 t : ℕ) then 1 else 0 := by
  refine (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans ?_
  refine Function.Injective.extend_apply (fun a b h => Subtype.ext ?_) _ _ t
  simp only [Prod.mk.injEq, CollarVertex.top.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem collarTriangleWeight_centre
    (a b : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices))
    (σ : {σ : Finset (Fin m.T.numVertices) // σ.Nonempty}) :
    m.collarTriangleWeight φ R c₀ c₁ a b (CollarVertex.centre σ) = fun _ => 1 :=
  (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h).trans
    (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp at h)

/-- A label with nonzero weight on an edge of the collar has the degree of the edge. -/
theorem fst_eq_collarDeg_of_ne_zero (e : m.collarComplex.OrdEdge) {j : R.Label}
    (hj : m.collarEdgeWeight φ R c₀ c₁ e.1.1 e.1.2 j ≠ 0) :
    j.1 = m.collarDeg φ e.1.1 e.1.2 := by
  classical
  rcases ordEdge_collar_cases e with ⟨u, v, huv, hf, he⟩ | ⟨u, v, huv, hf, he⟩ | ⟨σ, hσ⟩
  · rw [he] at hj ⊢
    rw [collarEdgeWeight_bottom φ R m c₀ c₁ ⟨(u, v), huv, hf⟩] at hj
    rw [(ite_ne_right_iff.1 hj).1]
    simp [Mark.label, Mark.collarDeg, CollarVertex.foot, huv.ne]
  · rw [he] at hj ⊢
    rw [collarEdgeWeight_top φ R m c₀ c₁ ⟨(u, v), huv, hf⟩] at hj
    rw [(ite_ne_right_iff.1 hj).1]
    simp [Mark.label, Mark.collarDeg, CollarVertex.foot, huv.ne]
  · rw [hσ, collarEdgeWeight_centre] at hj
    rw [hσ]
    exact (ite_ne_right_iff.1 hj).1

/-- The terms of the value of a collar have finite support. -/
theorem finite_support_collarTerm
    (P : Set (Fin 4 → CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices))) :
    (Function.support (_root_.StateSum.positionalTerm R.gp R.gn ∅
      (m.collarEdgeWeight φ R c₀ c₁) (m.collarTriangleWeight φ R c₀ c₁) m.collarComplex
      P)).Finite := by
  classical
  refine R.finite_support_positionalTerm (Set.toFinite _) (m.collarDeg φ)
    (fun e j hj => m.fst_eq_collarDeg_of_ne_zero φ R c₀ c₁ e hj) fun t => ?_
  rcases ordTriangle_collar_cases t with
    ⟨a, b, c, hab, hbc, hf, ht⟩ | ⟨a, b, c, hab, hbc, hf, ht⟩ | ⟨σ, hσ⟩
  · refine Or.inl ⟨(c₀.2 ⟨(a, b, c), hab, hbc, hf⟩ : ℕ) + 1, fun i hi => ?_⟩
    rw [ht] at hi
    rw [collarTriangleWeight_bottom φ R m c₀ c₁ ⟨(a, b, c), hab, hbc, hf⟩] at hi
    rw [(ite_ne_right_iff.1 hi).1]
    exact Nat.lt_succ_self _
  · refine Or.inl ⟨(c₁.2 ⟨(a, b, c), hab, hbc, hf⟩ : ℕ) + 1, fun i hi => ?_⟩
    rw [ht] at hi
    rw [collarTriangleWeight_top φ R m c₀ c₁ ⟨(a, b, c), hab, hbc, hf⟩] at hi
    rw [(ite_ne_right_iff.1 hi).1]
    exact Nat.lt_succ_self _
  · exact Or.inr (exists_ordTetrahedron_of_centre (fun _ hs => m.exists_triangle_superset hs) t hσ)

end Mark

end HQFT.StateSum

end
