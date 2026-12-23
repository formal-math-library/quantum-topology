/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.HQFT.StateSum.Relative.Collar
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# The negative triangles of marks along maps of surfaces

An orientation preserving injective map that carries one marked surface into another, vertex by
vertex and keeping the order on every edge, keeps the negative triangles.  So do isomorphisms
of marks and the inclusions of the pieces of a disjoint union.
-/

open PreAbstractSimplicialComplex
open scoped Manifold ContDiff

universe u v'

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{u} X x 2}

/-- A map that keeps the orientations and the triangulations keeps the negative triangles. -/
theorem Mark.mem_negativeTriangles_comp_iff {m : Mark x M} {m' : Mark x N} {j : M.M → N.M}
    (hj : ContMDiff (𝓡 2) (𝓡 2) 1 j) (hinj : Function.Injective j)
    (hpres : M.orientation.IsPreserving N.orientation j)
    {g : Fin m.T.numVertices → Fin m'.T.numVertices}
    (hg : IsOrdEmbedding g m.T.complex.toPreAbstractSimplicialComplex
      m'.T.complex.toPreAbstractSimplicialComplex)
    (hrefl : ∀ t : Finset (Fin m.T.numVertices), t.image g ∈ m'.T.faces → t ∈ m.T.faces)
    (happly : ∀ (y : m.T.complex.stdRealization) (y' : m'.T.complex.stdRealization),
      (∀ v, (y' : Fin m'.T.numVertices → ℝ) (g v) = (y : Fin m.T.numVertices → ℝ) v) →
        m'.T.toHomeomorph y' = j (m.T.toHomeomorph y))
    (p : Fin 3 → Fin m.T.numVertices) :
    g ∘ p ∈ m'.negativeTriangles ↔ p ∈ m.negativeTriangles := by
  -- the image of a triangle
  let img : m.T.Simplex 2 → m'.T.Simplex 2 := fun s =>
    ⟨s.1.image g, hg.mem _ s.2.1, by rw [Finset.card_image_of_injective _ hg.injective, s.2.2]⟩
  have hv : ∀ s, g ∘ s.vertex = (img s).vertex := fun s =>
    Finset.orderEmbOfFin_unique (img s).2.2
      (fun a => Finset.mem_image_of_mem g (Finset.orderEmbOfFin_mem _ _ a))
      fun a b hab => hg.lt _ _ (s.vertex.strictMono hab)
        (mem_faces_of_subset s.2.1 (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
          (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)))
          (Finset.insert_nonempty _ _))
  have hsign : ∀ (ε : m.T.Simplex 2 → ℤˣ) (ε' : m'.T.Simplex 2 → ℤˣ),
      Manifold.IsFundamentalCycle M.orientation.toOrientation (m.T.signedChain ε) →
      Manifold.IsFundamentalCycle N.orientation.toOrientation (m'.T.signedChain ε') →
        ∀ s, ε' (img s) = ε s := fun ε ε' hε hε' s =>
    m.isOfClass.sign_eq_of_injective m'.isOfClass hε hε' hj hinj
      (fun y _ => (M.orientation.preservesAt_toOrientation_iff N.orientation y).2 (hpres y))
      fun t => happly _ _ fun v => by
        show (stdSimplex.map (img s).vertex t : Fin m'.T.numVertices → ℝ) (g v) =
          (stdSimplex.map s.vertex t : Fin m.T.numVertices → ℝ) v
        rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
          FunOnFinite.linearMap_apply_apply]
        refine Finset.sum_congr (Finset.filter_congr fun a _ => ?_) fun _ _ => rfl
        rw [← congrFun (hv s) a, Function.comp_apply, hg.injective.eq_iff]
  constructor
  · rintro ⟨ε', hε', s', π, hp, hπ⟩
    obtain ⟨ε, hε⟩ := m.isOfClass.exists_signedChain_isFundamentalCycle
      M.orientation.toOrientation finrank_euclideanSpace_fin
    have hs : (Finset.univ.image p).image g = s'.1 := by
      rw [Finset.image_image, hp, ← Finset.image_image, Finset.image_univ_equiv]
      exact Finset.image_orderEmbOfFin_univ _ _
    have hmem : Finset.univ.image p ∈ m.T.faces := hrefl _ (hs.symm ▸ s'.2.1)
    let s : m.T.Simplex 2 := ⟨Finset.univ.image p, hmem, by
      rw [← Finset.card_image_of_injective _ hg.injective, hs]
      exact s'.2.2⟩
    have himg : img s = s' := Subtype.ext hs
    refine ⟨ε, hε, s, π, hg.injective.comp_left ?_, ?_⟩
    · show g ∘ p = g ∘ (s.vertex ∘ π)
      rw [hp, ← himg, ← hv, Function.comp_assoc]
    · rw [hπ, ← himg, hsign ε ε' hε hε' s]
  · rintro ⟨ε, hε, s, π, rfl, hπ⟩
    obtain ⟨ε', hε'⟩ := m'.isOfClass.exists_signedChain_isFundamentalCycle
      N.orientation.toOrientation finrank_euclideanSpace_fin
    exact ⟨ε', hε', img s, π, by rw [← Function.comp_assoc, hv],
      by rw [hπ, hsign ε ε' hε hε' s]⟩

/-- An isomorphism of marks keeps the negative triangles. -/
theorem Mark.Iso.mem_negativeTriangles_iff {f : M.XHomeomorph N} {m : Mark x M} {m' : Mark x N}
    (i : Mark.Iso f m m') (p : Fin 3 → Fin m.T.numVertices) :
    i.e ∘ p ∈ m'.negativeTriangles ↔ p ∈ m.negativeTriangles :=
  Mark.mem_negativeTriangles_comp_iff (f.toDiffeomorph.contMDiff.of_le (by simp))
    f.toDiffeomorph.injective f.isPreserving i.isOrdEmbedding (fun t => (i.mem_iff t).1) i.apply p

variable (D : M.DisjointUnion N L) (m : Mark x M) (m' : Mark x N)

/-- The first piece of a disjoint union keeps the negative triangles. -/
theorem Mark.unionInl_mem_negativeTriangles_iff (p : Fin 3 → Fin m.T.numVertices) :
    m.unionInl D m' ∘ p ∈ (m.union D m').negativeTriangles ↔ p ∈ m.negativeTriangles :=
  Mark.mem_negativeTriangles_comp_iff (D.isLocalDiffeomorph_i.contMDiff.of_le (by simp))
    D.injective_i D.isPreserving_i (m.isOrdEmbedding_unionInl D m')
    (fun t ht => by
      rcases (m.mem_union_faces D m').1 ht with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
      · rwa [← Finset.image_injective (m.strictMono_unionInl D m').injective hst]
      · obtain ⟨b, hb⟩ := m'.T.nonempty_of_mem s hs
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1
          (hst ▸ Finset.mem_image_of_mem _ hb : m.unionInr D m' b ∈ t.image (m.unionInl D m'))
        exact absurd ha (m.unionInl_ne_unionInr D m' a b))
    (unionTriangulation_apply_inl D m m') p

/-- The second piece of a disjoint union keeps the negative triangles. -/
theorem Mark.unionInr_mem_negativeTriangles_iff (p : Fin 3 → Fin m'.T.numVertices) :
    m.unionInr D m' ∘ p ∈ (m.union D m').negativeTriangles ↔ p ∈ m'.negativeTriangles :=
  Mark.mem_negativeTriangles_comp_iff (D.isLocalDiffeomorph_j.contMDiff.of_le (by simp))
    D.injective_j D.isPreserving_j (m.isOrdEmbedding_unionInr D m')
    (fun t ht => by
      rcases (m.mem_union_faces D m').1 ht with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
      · obtain ⟨a, ha⟩ := m.T.nonempty_of_mem s hs
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1
          (hst ▸ Finset.mem_image_of_mem _ ha : m.unionInl D m' a ∈ t.image (m.unionInr D m'))
        exact absurd hb.symm (m.unionInl_ne_unionInr D m' a b)
      · rwa [← Finset.image_injective (m.strictMono_unionInr D m').injective hst])
    (unionTriangulation_apply_inr D m m') p

end HQFT.StateSum
