/-
The tetrahedra and four-simplices of one slab of the prism.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismStages

/-!
# The simplices of the slab of a vertex

The slab between the levels `v` and `v + 1` consists of the two levels and of the simplices with
both copies of the vertex `v`. So its tetrahedra outside the levels are those over the triangles
at `v`, and its four-simplices are those over the tetrahedra at `v`, each at the position of `v`.

## Main definitions and results

* `LatticeConjectures.slabUpright`: the tetrahedra of the slab over the triangles at the vertex.
* `LatticeConjectures.mem_range_or_exists_slabUpright_eq`: the others lie in one of the levels.
* `LatticeConjectures.slabFourSimplexEquiv`: the four-simplices of the slab.
-/

open PreAbstractSimplicialComplex TriangulationB

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The vertices of a triangle in their order. -/
def triangleVertex (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    Fin 3 → Fin T.numVertices :=
  ![t.1.1, t.1.2.1, t.1.2.2]

/-- A simplex of a triangle and position contains both copies of the vertex there. -/
theorem both_mem_uprightTetrahedronVerts
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) (i : Fin 3) :
    let p := uprightTetrahedronVerts T t i
    Fin.castAdd T.numVertices (triangleVertex t i) ∈
        ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset _) ∧
      Fin.natAdd T.numVertices (triangleVertex t i) ∈
        ({p.1, p.2.1, p.2.2.1, p.2.2.2} : Finset _) := by
  fin_cases i <;> simp [uprightTetrahedronVerts, triangleVertex]

/-- A four-simplex of a tetrahedron and position contains both copies of the vertex there. -/
theorem both_mem_prismFourSimplexVerts
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) (i : Fin 4) :
    let p := prismFourSimplexVerts T τ i
    Fin.castAdd T.numVertices (τ.toFun i) ∈
        ({p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2} : Finset _) ∧
      Fin.natAdd T.numVertices (τ.toFun i) ∈
        ({p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2} : Finset _) := by
  fin_cases i <;> simp [prismFourSimplexVerts, OrdTetrahedron.toFun]

variable {v : Fin T.numVertices}

/-- A simplex of the prism with both copies of a vertex has no bottom vertex above it and no top
vertex below it, so it lies in the slab of the vertex. -/
theorem mem_prismSlab_of_both_mem {s : Finset (Fin (T.numVertices + T.numVertices))}
    (hs : s ∈ T.prismFaces) (hb : Fin.castAdd T.numVertices v ∈ s)
    (ht : Fin.natAdd T.numVertices v ∈ s) : s ∈ (prismSlab T v (v + 1)).faces :=
  ⟨hs, fun a ha => Nat.lt_succ_of_le (hs.2 v a ht ha), fun a ha => hs.2 a v ha hb⟩

/-- A simplex of a slab with both copies of some vertex has them at the vertex of the slab. -/
theorem eq_of_both_mem {s : Finset (Fin (T.numVertices + T.numVertices))}
    (hs : s ∈ (prismSlab T v (v + 1)).faces) {u : Fin T.numVertices}
    (hb : Fin.castAdd T.numVertices u ∈ s) (ht : Fin.natAdd T.numVertices u ∈ s) : u = v :=
  le_antisymm (Fin.le_def.2 (Nat.le_of_lt_succ (hs.2.1 u hb))) (Fin.le_def.2 (hs.2.2 u ht))

/-- A simplex of a slab lies in one of its levels or has both copies of the vertex of the
slab. -/
theorem exists_map_sectionEmb_eq_or_both_mem {s : Finset (Fin (T.numVertices + T.numVertices))}
    (hs : s ∈ (prismSlab T v (v + 1)).faces) :
    (∃ t ∈ T.complex.toPreAbstractSimplicialComplex.faces,
      t.map (sectionEmb T v).toEmbedding = s) ∨
    (∃ t ∈ T.complex.toPreAbstractSimplicialComplex.faces,
      t.map (sectionEmb T ((v : ℕ) + 1)).toEmbedding = s) ∨
    Fin.castAdd T.numVertices v ∈ s ∧ Fin.natAdd T.numVertices v ∈ s := by
  by_cases hb : Fin.castAdd T.numVertices v ∈ s
  · by_cases ht : Fin.natAdd T.numVertices v ∈ s
    · exact Or.inr (Or.inr ⟨hb, ht⟩)
    · refine Or.inr (Or.inl (exists_map_sectionEmb_eq hs.1 hs.2.1 fun a ha => ?_))
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hs.2.2 a ha) fun e => ht (Fin.ext e ▸ ha))
  · refine Or.inl (exists_map_sectionEmb_eq hs.1 (fun a ha => ?_) hs.2.2)
    exact lt_of_le_of_ne (Nat.le_of_lt_succ (hs.2.1 a ha)) fun e => hb (Fin.ext e ▸ ha)

/-- A level contains no simplex with both copies of one vertex. -/
theorem not_both_mem_map_sectionEmb {j : ℕ} {t : Finset (Fin T.numVertices)}
    {u : Fin T.numVertices}
    (hb : Fin.castAdd T.numVertices u ∈ t.map (sectionEmb T j).toEmbedding)
    (ht : Fin.natAdd T.numVertices u ∈ t.map (sectionEmb T j).toEmbedding) : False :=
  (castAdd_mem_map_sectionEmb hb).2.not_ge (natAdd_mem_map_sectionEmb ht).2

section Tetrahedra

/-- The tetrahedron of the slab over a triangle at the vertex. -/
def slabUpright
    (p : {p : T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 3 //
      triangleVertex p.1 p.2 = v}) : (prismSlab T v (v + 1)).OrdTetrahedron :=
  ⟨uprightTetrahedronVerts T p.1.1 p.1.2, (uprightTetrahedronVerts_spec T _ _).1,
    (uprightTetrahedronVerts_spec T _ _).2.1, (uprightTetrahedronVerts_spec T _ _).2.2.1,
    mem_prismSlab_of_both_mem (uprightTetrahedronVerts_spec T _ _).2.2.2
      (by simpa only [p.2] using (both_mem_uprightTetrahedronVerts p.1.1 p.1.2).1)
      (by simpa only [p.2] using (both_mem_uprightTetrahedronVerts p.1.1 p.1.2).2)⟩

/-- Different triangles give different tetrahedra of the slab. -/
theorem slabUpright_injective : Function.Injective (slabUpright (T := T) (v := v)) :=
  fun p q h => Subtype.ext (Sum.inr_injective (prismTetrahedron_injective T
    (a₁ := .inr p.1) (a₂ := .inr q.1)
    (Subtype.ext (congrArg (fun σ : (prismSlab T v (v + 1)).OrdTetrahedron => σ.1) h))))

/-- A tetrahedron over a triangle at the vertex lies in no level. -/
theorem slabUpright_notMem_range
    (p : {p : T.complex.toPreAbstractSimplicialComplex.OrdTriangle × Fin 3 //
      triangleVertex p.1 p.2 = v}) {j : ℕ}
    (hj : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces,
      s.map (sectionEmb T j).toEmbedding ∈ (prismSlab T v (v + 1)).faces) :
    slabUpright p ∉ Set.range (tetrahedronMap (sectionEmb T j) hj) := by
  rintro ⟨τ, h⟩
  have hb := both_mem_uprightTetrahedronVerts p.1.1 p.1.2
  rw [show uprightTetrahedronVerts T p.1.1 p.1.2 = (tetrahedronMap (sectionEmb T j) hj τ).1 from
    (congrArg Subtype.val h).symm] at hb
  refine not_both_mem_map_sectionEmb (j := j) (t := {τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2})
    (u := triangleVertex p.1.1 p.1.2) ?_ ?_ <;>
    simp only [Finset.map_insert, Finset.map_singleton]
  exacts [hb.1, hb.2]

/-- The tetrahedra of the slab are those of its two levels and those over the triangles at its
vertex. -/
theorem mem_range_or_exists_slabUpright_eq (σ : (prismSlab T v (v + 1)).OrdTetrahedron) :
    σ ∈ Set.range (tetrahedronMap (sectionEmb T v)
        (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v))) ∨
      σ ∈ Set.range (tetrahedronMap (sectionEmb T ((v : ℕ) + 1))
        (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl)) ∨
      ∃ p, slabUpright p = σ := by
  rcases exists_map_sectionEmb_eq_or_both_mem σ.2.2.2.2 with
    ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨hb, ht⟩
  · exact Or.inl (mem_range_tetrahedronMap _ _ ht σ h)
  · exact Or.inr (Or.inl (mem_range_tetrahedronMap _ _ ht σ h))
  · refine Or.inr (Or.inr ?_)
    obtain ⟨⟨τ, j⟩ | ⟨t, i⟩, hp⟩ :=
      exists_prismTetrahedron_eq T σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1
    · have h1 := congrArg Prod.fst hp
      have h2 := congrArg (fun q => q.2.1) hp
      have h3 := congrArg (fun q => q.2.2.1) hp
      have h4 := congrArg (fun q => q.2.2.2) hp
      simp only [prismTetrahedron, CraneYetter.mapTetrahedron] at h1 h2 h3 h4
      rw [← h1, ← h2, ← h3, ← h4] at hb ht
      exact (not_both_mem_map_sectionEmb (j := tetrahedronCut T τ j)
        (t := {τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2})
        (by rw [Finset.map_insert, Finset.map_insert, Finset.map_insert, Finset.map_singleton]
            exact hb)
        (by rw [Finset.map_insert, Finset.map_insert, Finset.map_insert, Finset.map_singleton]
            exact ht)).elim
    · have hu := both_mem_uprightTetrahedronVerts t i
      rw [show uprightTetrahedronVerts T t i = σ.1 from hp] at hu
      exact ⟨⟨(t, i), eq_of_both_mem σ.2.2.2.2 hu.1 hu.2⟩, Subtype.ext hp⟩

end Tetrahedra

section FourSimplices

/-- The four-simplex of the slab over a tetrahedron at the vertex. -/
def slabFourSimplex
    (p : {p : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 4 //
      p.1.toFun p.2 = v}) : (prismSlab T v (v + 1)).OrdFourSimplex :=
  ⟨prismFourSimplexVerts T p.1.1 p.1.2, (prismFourSimplexVerts_spec T _ _).1,
    (prismFourSimplexVerts_spec T _ _).2.1, (prismFourSimplexVerts_spec T _ _).2.2.1,
    (prismFourSimplexVerts_spec T _ _).2.2.2.1,
    mem_prismSlab_of_both_mem (prismFourSimplexVerts_spec T _ _).2.2.2.2
      (by simpa only [p.2] using (both_mem_prismFourSimplexVerts p.1.1 p.1.2).1)
      (by simpa only [p.2] using (both_mem_prismFourSimplexVerts p.1.1 p.1.2).2)⟩

/-- Different tetrahedra give different four-simplices of the slab. -/
theorem slabFourSimplex_injective : Function.Injective (slabFourSimplex (T := T) (v := v)) :=
  fun _ _ h => Subtype.ext (prismFourSimplex_injective
    (Subtype.ext (congrArg (fun ξ : (prismSlab T v (v + 1)).OrdFourSimplex => ξ.1) h)))

/-- Every four-simplex of the slab stands over a tetrahedron at its vertex. -/
theorem slabFourSimplex_surjective (hT : ∀ s ∈ T.faces, s.card ≤ 4) :
    Function.Surjective (slabFourSimplex (T := T) (v := v)) := by
  intro ξ
  obtain ⟨⟨τ, i⟩, hp⟩ := prismFourSimplex_surjective hT
    ⟨ξ.1, ξ.2.1, ξ.2.2.1, ξ.2.2.2.1, ξ.2.2.2.2.1, ξ.2.2.2.2.2.1⟩
  have hp' : prismFourSimplexVerts T τ i = ξ.1 := congrArg Subtype.val hp
  have hu := both_mem_prismFourSimplexVerts τ i
  rw [hp'] at hu
  exact ⟨⟨(τ, i), eq_of_both_mem ξ.2.2.2.2.2 hu.1 hu.2⟩, Subtype.ext hp'⟩

/-- The four-simplices of the slab are those over the tetrahedra at its vertex. -/
noncomputable def slabFourSimplexEquiv (hT : ∀ s ∈ T.faces, s.card ≤ 4) :
    {p : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 4 //
      p.1.toFun p.2 = v} ≃ (prismSlab T v (v + 1)).OrdFourSimplex :=
  Equiv.ofBijective _ ⟨slabFourSimplex_injective, slabFourSimplex_surjective hT⟩

/-- The product over the four-simplices of the slab, split by the place of the vertex among the
vertices of the tetrahedron. -/
theorem finprod_slabFourSimplex {α : Type*} [CommMonoid α] (hT : ∀ s ∈ T.faces, s.card ≤ 4)
    (f : (prismSlab T v (v + 1)).OrdFourSimplex → α) :
    ∏ᶠ ξ, f ξ =
      (∏ᶠ σ : {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // τ.toFun 0 = v},
          f (slabFourSimplex ⟨(σ.1, 0), σ.2⟩)) *
        (∏ᶠ σ : {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // τ.toFun 1 = v},
          f (slabFourSimplex ⟨(σ.1, 1), σ.2⟩)) *
        (∏ᶠ σ : {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // τ.toFun 2 = v},
          f (slabFourSimplex ⟨(σ.1, 2), σ.2⟩)) *
        ∏ᶠ σ : {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // τ.toFun 3 = v},
          f (slabFourSimplex ⟨(σ.1, 3), σ.2⟩) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  let e : (Σ i : Fin 4, {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron //
      τ.toFun i = v}) ≃ {p : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron × Fin 4 //
      p.1.toFun p.2 = v} :=
    { toFun := fun x => ⟨(x.2.1, x.1), x.2.2⟩
      invFun := fun p => ⟨p.1.2, p.1.1, p.2⟩ }
  rw [← finprod_comp_equiv (e.trans (slabFourSimplexEquiv hT))]
  let _ := fun i : Fin 4 => Fintype.ofFinite
    {τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // τ.toFun i = v}
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sigma, Fin.prod_univ_four]
  rfl

end FourSimplices

end LatticeConjectures
