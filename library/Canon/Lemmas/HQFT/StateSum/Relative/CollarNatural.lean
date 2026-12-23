/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Relative.CollarSupport
import Canon.Lemmas.HQFT.StateSum.Relative.NegativeTriangles

/-!
# Collars of marks along isomorphisms

An embedding of marks that keeps the degrees embeds the collars and keeps
their weights.  So the value of the collar follows isomorphisms of marks
(`HQFT.StateSum.Mark.Iso.collarValue_submatrix`).
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex CollarVertex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*} {V W : Type*} [LT V] [LT W] [DecidableEq V]
  [DecidableEq W] {K : PreAbstractSimplicialComplex V} {M : PreAbstractSimplicialComplex W}
  [K.IsOrdered] [M.IsOrdered] {f : V → W}

/-- An embedding that reaches every face keeps the positional sum. -/
theorem positionalSum_eq_of_surjective (hf : IsOrdEmbedding f K M)
    (hsurj : ∀ s ∈ M.faces, ∃ t ∈ K.faces, t.image f = s) {gp gn : TetWeights k J I₀}
    {P : Set (Fin 4 → V)} {P' : Set (Fin 4 → W)} {de : V → V → J → k} {de' : W → W → J → k}
    {wt : V → V → V → I₀ → k} {wt' : W → W → W → I₀ → k}
    (hP : ∀ σ : K.OrdTetrahedron, f ∘ σ.toFun ∈ P' ↔ σ.toFun ∈ P)
    (hde : ∀ e : K.OrdEdge, de' (f e.1.1) (f e.1.2) = de e.1.1 e.1.2)
    (hwt : ∀ t : K.OrdTriangle,
      wt' (f t.1.1) (f t.1.2.1) (f t.1.2.2) = wt t.1.1 t.1.2.1 t.1.2.2) :
    positionalSum gp gn ∅ de' wt' M P' = positionalSum gp gn ∅ de wt K P := by
  let eE : K.OrdEdge ≃ M.OrdEdge := Equiv.ofBijective _ ⟨OrdEdge.push_injective hf, fun e => by
    obtain ⟨t, ht, hts⟩ := hsurj _ e.2.2
    exact hf.exists_push_edge e ht hts⟩
  let eT : K.OrdTriangle ≃ M.OrdTriangle :=
    Equiv.ofBijective _ ⟨OrdTriangle.push_injective hf, fun e => by
      obtain ⟨t, ht, hts⟩ := hsurj _ e.2.2.2
      exact hf.exists_push_triangle e ht hts⟩
  let eΘ : K.OrdTetrahedron ≃ M.OrdTetrahedron :=
    Equiv.ofBijective _ ⟨OrdTetrahedron.push_injective hf, fun e => by
      obtain ⟨t, ht, hts⟩ := hsurj _ e.2.2.2.2
      exact hf.exists_push_tetrahedron e ht hts⟩
  simp only [positionalSum, Set.mem_empty_iff_false, exists_false, if_false]
  rw [← finsum_comp_equiv (eE.arrowCongr (Equiv.refl J))]
  refine finsum_congr fun ℓ => ?_
  rw [← finsum_comp_equiv (eT.arrowCongr (Equiv.refl I₀))]
  congr 1
  · refine finsum_congr fun s => ?_
    congr 1
    · rw [← finprod_comp_equiv eΘ]
      refine finprod_congr fun σ => (tetScalar_push hf (hP σ) _ _).trans ?_
      congr 1 <;> funext a
      · exact congrArg ℓ (eE.symm_apply_apply a)
      · exact congrArg s (eT.symm_apply_apply a)
    · rw [← finprod_comp_equiv eT]
      refine finprod_congr fun t => ?_
      rw [← hwt t]
      exact congrArg _ (congrArg s (eT.symm_apply_apply t))
  · rw [← finprod_comp_equiv eE]
    refine finprod_congr fun e => ?_
    rw [← hde e]
    exact congrArg _ (congrArg ℓ (eE.symm_apply_apply e))

end StateSum

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {M N : XManifold.{u} X x 2}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ} {m : Mark x M} {m' : Mark x N}
  {g : Fin m.T.numVertices → Fin m'.T.numVertices}

/-- The feet of an edge of a collar span a face of the mark, and so does each. -/
theorem Mark.foot_mem {a b : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)}
    (h : {a, b} ∈ m.collarComplex.faces) : {a.foot, b.foot} ∈ m.T.faces := by
  obtain ⟨σ, hσ, hfoot⟩ := exists_foot_mem_of_mem_collar h
  exact m.T.down_closed σ hσ _
    (Finset.insert_subset (hfoot a (by simp)) (Finset.singleton_subset_iff.2 (hfoot b (by simp))))
    (Finset.insert_nonempty _ _)

section Embedding

variable (hg : IsOrdEmbedding g m.T.complex.toPreAbstractSimplicialComplex
    m'.T.complex.toPreAbstractSimplicialComplex)

include hg

/-- The collar of a mark is embedded in that of a larger one. -/
theorem Mark.isOrdEmbedding_collar :
    IsOrdEmbedding (CollarVertex.map g g) m.collarComplex m'.collarComplex :=
  hg.collarMap hg.injective hg.mem (fun _ => rfl) hg.lt

/-- The foot follows an embedding. -/
theorem Mark.foot_map {a : CollarVertex (Fin m.T.numVertices) (Fin m.T.numVertices)}
    (ha : {a} ∈ m.collarComplex.faces) : (CollarVertex.map g g a).foot = g a.foot := by
  rcases a with v | v | τ
  · rfl
  · rfl
  · have hτ := (ha.2.1 τ (mem_centrePart.2 (Finset.mem_singleton_self _))).1
    change (τ.1.image g).min' _ = g (τ.1.min' τ.2)
    refine ((Finset.min'_eq_iff _ _ _).2
      ⟨Finset.mem_image_of_mem g (Finset.min'_mem _ _), fun y hy => ?_⟩)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    rcases (Finset.min'_le τ.1 z hz).eq_or_lt with h | h
    · rw [h]
    · exact (hg.lt _ _ h (mem_faces_of_subset hτ
        (Finset.insert_subset (Finset.min'_mem _ _) (Finset.singleton_subset_iff.2 hz))
        (Finset.insert_nonempty _ _))).le

variable (hdeg : ∀ u v, {u, v} ∈ m.T.faces → m'.deg φ (g u) (g v) = m.deg φ u v)

include hdeg

/-- The degrees of the edges of a collar follow an embedding. -/
theorem Mark.collarDeg_map (e : m.collarComplex.OrdEdge) :
    m'.collarDeg φ (CollarVertex.map g g e.1.1) (CollarVertex.map g g e.1.2) =
      m.collarDeg φ e.1.1 e.1.2 := by
  have h1 := mem_faces_of_subset e.2.2
    (show {e.1.1} ⊆ ({e.1.1, e.1.2} : Finset _) by simp) (Finset.singleton_nonempty _)
  have h2 := mem_faces_of_subset e.2.2
    (show {e.1.2} ⊆ ({e.1.1, e.1.2} : Finset _) by simp) (Finset.singleton_nonempty _)
  simp only [Mark.collarDeg, Mark.foot_map hg h1, Mark.foot_map hg h2, hg.injective.eq_iff,
    hdeg _ _ (Mark.foot_mem e.2.2)]

/-- The weights of the edges of a collar follow an embedding, the colourings being restricted. -/
theorem Mark.collarEdgeWeight_map (c₀ c₁ : m'.Col φ R) (e : m.collarComplex.OrdEdge) :
    m'.collarEdgeWeight φ R c₀ c₁ (CollarVertex.map g g e.1.1) (CollarVertex.map g g e.1.2) =
      m.collarEdgeWeight φ R
        (Mark.restrictCol hg (fun e => hdeg _ _ e.2.2) c₀)
        (Mark.restrictCol hg (fun e => hdeg _ _ e.2.2) c₁) e.1.1 e.1.2 := by
  classical
  rcases ordEdge_collar_cases e with ⟨u, v, huv, hf, he⟩ | ⟨u, v, huv, hf, he⟩ | ⟨σ, hσ⟩
  · rw [he]
    let a : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge := ⟨(u, v), huv, hf⟩
    refine (m'.collarEdgeWeight_bottom φ R c₀ c₁ (OrdEdge.push hg a)).trans
      (Eq.trans ?_ (m.collarEdgeWeight_bottom φ R _ _ a).symm)
    simp only [Mark.restrictCol_label]
  · rw [he]
    let a : m.T.complex.toPreAbstractSimplicialComplex.OrdEdge := ⟨(u, v), huv, hf⟩
    refine (m'.collarEdgeWeight_top φ R c₀ c₁ (OrdEdge.push hg a)).trans
      (Eq.trans ?_ (m.collarEdgeWeight_top φ R _ _ a).symm)
    simp only [Mark.restrictCol_label]
  · have hd := Mark.collarDeg_map hg hdeg e
    simp only [hσ, CollarVertex.map] at hd ⊢
    simp only [Mark.collarEdgeWeight_centre, hd]

/-- The weights of the triangles of a collar follow an embedding, the colourings being
restricted. -/
theorem Mark.collarTriangleWeight_map (c₀ c₁ : m'.Col φ R) (t : m.collarComplex.OrdTriangle) :
    m'.collarTriangleWeight φ R c₀ c₁ (CollarVertex.map g g t.1.1)
        (CollarVertex.map g g t.1.2.1) (CollarVertex.map g g t.1.2.2) =
      m.collarTriangleWeight φ R
        (Mark.restrictCol hg (fun e => hdeg _ _ e.2.2) c₀)
        (Mark.restrictCol hg (fun e => hdeg _ _ e.2.2) c₁) t.1.1 t.1.2.1 t.1.2.2 := by
  classical
  rcases ordTriangle_collar_cases t with
    ⟨a, b, c, hab, hbc, hf, ht⟩ | ⟨a, b, c, hab, hbc, hf, ht⟩ | ⟨σ, hσ⟩
  · rw [ht]
    let d : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := ⟨(a, b, c), hab, hbc, hf⟩
    refine (m'.collarTriangleWeight_bottom φ R c₀ c₁ (OrdTriangle.push hg d)).trans
      (Eq.trans ?_ (m.collarTriangleWeight_bottom φ R _ _ d).symm)
    simp only [Mark.restrictCol_triangle]
    congr!
  · rw [ht]
    let d : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := ⟨(a, b, c), hab, hbc, hf⟩
    refine (m'.collarTriangleWeight_top φ R c₀ c₁ (OrdTriangle.push hg d)).trans
      (Eq.trans ?_ (m.collarTriangleWeight_top φ R _ _ d).symm)
    simp only [Mark.restrictCol_triangle]
    congr!
  · simp only [hσ, CollarVertex.map, Mark.collarTriangleWeight_centre]

omit hdeg in
/-- A face of the larger collar over a face in the image comes from the smaller collar. -/
theorem Mark.exists_image_eq_collar
    {t : Finset (CollarVertex (Fin m'.T.numVertices) (Fin m'.T.numVertices))}
    (ht : t ∈ m'.collarComplex.faces) {σ : Finset (Fin m.T.numVertices)} (hσ : σ ∈ m.T.faces)
    (hb : bottomPart t ⊆ σ.image g) (htop : topPart t ⊆ σ.image g)
    (hc : ∀ τ ∈ centrePart t, τ.1 ⊆ σ.image g) :
    ∃ s ∈ m.collarComplex.faces, s.image (CollarVertex.map g g) = t :=
  exists_image_eq_of_mem_collar hg.injective hg.injective (fun _ => rfl) hσ
    (fun s hs hne => m.T.down_closed σ hσ s (by simpa using hs) hne) ht hb (by simpa using htop) hc

end Embedding

variable {f : M.XHomeomorph N}

/-- **The value of the collar follows isomorphisms of marks.** -/
theorem Mark.Iso.collarValue_submatrix (i : Mark.Iso f m m') :
    (m'.collarValue φ R).submatrix (i.colEquiv φ R) (i.colEquiv φ R) = m.collarValue φ R := by
  classical
  have hdeg : ∀ u v, {u, v} ∈ m.T.faces → m'.deg φ (i.e u) (i.e v) = m.deg φ u v :=
    fun u v h => i.deg_eq φ h
  have hcol : ∀ c, Mark.restrictCol i.isOrdEmbedding (fun e => hdeg _ _ e.2.2)
      (i.colEquiv φ R c) = c := fun c => (i.colEquiv φ R).left_inv c
  have hback : ∀ {s : Finset (Fin m'.T.numVertices)}, s ∈ m'.T.faces →
      s.image i.e.symm ∈ m.T.faces := fun {s} h =>
    (i.mem_iff _).1 (by rwa [Finset.image_image, Equiv.self_comp_symm, Finset.image_id])
  have hfaces : m'.T.complex.faces.ncard = m.T.complex.faces.ncard := by
    have : m'.T.complex.faces = Finset.image i.e '' m.T.complex.faces := Set.ext fun s =>
      ⟨fun hs => ⟨s.image i.e.symm, hback hs, by
        rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]⟩,
        fun ⟨t, ht, e⟩ => e ▸ (i.mem_iff t).2 ht⟩
    rw [this, Set.ncard_image_of_injective _ (Finset.image_injective i.e.injective)]
  have hn : m'.T.numVertices = m.T.numVertices := by
    simpa using (Fintype.card_congr i.e).symm
  funext c₁ c₀
  simp only [Matrix.submatrix_apply, Mark.collarValue, hn, hfaces]
  congr 1
  refine (_root_.StateSum.positionalSum_eq_of_surjective
    (Mark.isOrdEmbedding_collar i.isOrdEmbedding) (fun t ht => ?_) (fun σ => ?_)
    (fun e => ?_) fun t => ?_).trans rfl
  · obtain ⟨σ, hσ, hb, htop, hc⟩ := exists_subset_of_mem_collar ht
    have hσ' : (σ.image i.e.symm).image i.e = σ := by
      rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    exact Mark.exists_image_eq_collar i.isOrdEmbedding ht (hback hσ)
      (hσ'.symm ▸ hb) (hσ'.symm ▸ by simpa using htop) (fun τ hτ => hσ'.symm ▸ hc τ hτ)
  · refine (map_comp_mem_collarOrderings_iff (ι := id) i.e.injective i.e.injective
      (fun _ => rfl) _ _).trans ?_
    rw [show {r | i.e ∘ r ∈ m'.negativeTriangles} = m.negativeTriangles from
      Set.ext i.mem_negativeTriangles_iff]
  · rw [Mark.collarEdgeWeight_map i.isOrdEmbedding hdeg, hcol, hcol]
  · rw [Mark.collarTriangleWeight_map i.isOrdEmbedding hdeg, hcol, hcol]

end HQFT.StateSum

end
