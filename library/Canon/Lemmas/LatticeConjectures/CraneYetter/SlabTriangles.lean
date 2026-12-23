/-
The triangles of one slab of the prism.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismTriangles
import Canon.Lemmas.LatticeConjectures.CraneYetter.SlabSimplices
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The triangles of the slab of a vertex

The two levels of the slab of a vertex `v` share the simplices that avoid `v`. The triangles of
the slab outside the upper level are the copies in the lower level of the triangles at `v` and one
triangle over each edge at `v`, which carries a loop label in the state sum.

## Main definitions and results

* `LatticeConjectures.slabLoop`: the triangle over an edge at the vertex.
* `LatticeConjectures.bijective_slabTriangle`: the triangles outside the upper level.
* `LatticeConjectures.finprod_slab_triangles`: a product over the triangles of the slab.
-/

open PreAbstractSimplicialComplex TriangulationB

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {v : Fin T.numVertices}

/-- Adjacent sections agree off the vertex between them. -/
theorem sectionEmb_succ_eq {a : Fin T.numVertices} (h : a ≠ v) :
    sectionEmb T ((v : ℕ) + 1) a = sectionEmb T v a := by
  have h' : (a : ℕ) ≠ v := fun e => h (Fin.ext e)
  exact if_congr (by omega) rfl rfl

/-- The vertices of the triangle of the slab over an edge at the vertex. -/
def slabLoopVerts (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge)
    (v : Fin T.numVertices) :
    Fin (T.numVertices + T.numVertices) × Fin (T.numVertices + T.numVertices) ×
      Fin (T.numVertices + T.numVertices) :=
  prismTriangleVerts T (.inr (e, decide (e.1.2 = v)))

/-- Both copies of the vertex lie in the triangle over an edge at it. -/
theorem both_mem_slabLoopVerts {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (h : e.1.1 = v ∨ e.1.2 = v) :
    let p := slabLoopVerts e v
    Fin.castAdd T.numVertices v ∈ ({p.1, p.2.1, p.2.2} : Finset _) ∧
      Fin.natAdd T.numVertices v ∈ ({p.1, p.2.1, p.2.2} : Finset _) := by
  by_cases hv : e.1.2 = v
  · simp [slabLoopVerts, hv, prismTriangleVerts]
  · obtain rfl := h.resolve_right hv
    simp [slabLoopVerts, hv, prismTriangleVerts]

variable (v) in
/-- The triangle of the slab over an edge at its vertex: `a⁰a¹b¹` for the lower end of the edge
and `a⁰b⁰b¹` for the upper end. -/
def slabLoop (e : {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge //
    e.1.1 = v ∨ e.1.2 = v}) : (prismSlab T v (v + 1)).OrdTriangle :=
  ⟨slabLoopVerts e.1 v, (prismTriangleVerts_spec T _).1, (prismTriangleVerts_spec T _).2.1,
    mem_prismSlab_of_both_mem (prismTriangleVerts_spec T _).2.2
      (both_mem_slabLoopVerts e.2).1 (both_mem_slabLoopVerts e.2).2⟩

/-- At the lower end of an edge the triangle over it is `a⁰a¹b¹`. -/
theorem slabLoop_of_left
    (e : {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge // e.1.1 = v ∨ e.1.2 = v})
    (h : e.1.1.1 = v) : (slabLoop v e).1 = prismTriangleVerts T (.inr (e.1, false)) :=
  congrArg (fun b => prismTriangleVerts T (.inr (e.1, b)))
    (decide_eq_false fun h' => e.1.2.1.ne (h.trans h'.symm))

/-- At the upper end of an edge the triangle over it is `a⁰b⁰b¹`. -/
theorem slabLoop_of_right
    (e : {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge // e.1.1 = v ∨ e.1.2 = v})
    (h : e.1.1.2 = v) : (slabLoop v e).1 = prismTriangleVerts T (.inr (e.1, true)) :=
  congrArg (fun b => prismTriangleVerts T (.inr (e.1, b))) (decide_eq_true h)

/-- Different edges give different triangles of the slab. -/
theorem slabLoop_injective : Function.Injective (slabLoop (T := T) v) := fun _ _ h =>
  Subtype.ext (Prod.mk.inj (Sum.inr_injective (prismTriangleVerts_injective T
    (congrArg Subtype.val h)))).1

/-- A triangle over an edge at the vertex lies in no level. -/
theorem slabLoop_notMem_range
    (e : {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge // e.1.1 = v ∨ e.1.2 = v}) {j : ℕ}
    (hj : ∀ s ∈ T.complex.toPreAbstractSimplicialComplex.faces,
      s.map (sectionEmb T j).toEmbedding ∈ (prismSlab T v (v + 1)).faces) :
    slabLoop v e ∉ Set.range (triangleMap (sectionEmb T j) hj) := by
  rintro ⟨t, h⟩
  have hb := both_mem_slabLoopVerts (v := v) e.2
  rw [show slabLoopVerts e.1 v = (triangleMap (sectionEmb T j) hj t).1 from
    (congrArg Subtype.val h).symm] at hb
  refine not_both_mem_map_sectionEmb (j := j) (t := {t.1.1, t.1.2.1, t.1.2.2}) (u := v) ?_ ?_ <;>
    simp only [Finset.map_insert, Finset.map_singleton]
  exacts [hb.1, hb.2]

variable (v) in
/-- A triangle at the vertex, in the lower level of the slab. -/
def slabLower (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle //
    ∃ i, triangleVertex t i = v}) : (prismSlab T v (v + 1)).OrdTriangle :=
  triangleMap (sectionEmb T ((v : ℕ) + 1))
    (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl) t.1

/-- The two levels of a triangle off the vertex are one triangle of the slab. -/
theorem triangleMap_succ_eq (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
    (h : ∀ i, triangleVertex t i ≠ v) :
    triangleMap (K := prismSlab T v (v + 1)) (sectionEmb T ((v : ℕ) + 1))
        (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl) t =
      triangleMap (sectionEmb T v) (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v)) t :=
  Subtype.ext (Prod.ext (sectionEmb_succ_eq (h 0))
    (Prod.ext (sectionEmb_succ_eq (h 1)) (sectionEmb_succ_eq (h 2))))

/-- The two levels of a tetrahedron off the vertex are one tetrahedron of the slab. -/
theorem tetrahedronMap_succ_eq (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (h : ∀ i, τ.toFun i ≠ v) :
    tetrahedronMap (K := prismSlab T v (v + 1)) (sectionEmb T ((v : ℕ) + 1))
        (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl) τ =
      tetrahedronMap (sectionEmb T v) (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v)) τ :=
  Subtype.ext (Prod.ext (sectionEmb_succ_eq (h 0))
    (Prod.ext (sectionEmb_succ_eq (h 1))
      (Prod.ext (sectionEmb_succ_eq (h 2)) (sectionEmb_succ_eq (h 3)))))

/-- A copy of a triangle at the vertex in the lower level is not in the upper level. -/
theorem slabLower_notMem_range
    (t : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle //
      ∃ i, triangleVertex t i = v}) :
    slabLower v t ∉ Set.range (triangleMap (sectionEmb T v)
      (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v))) := by
  obtain ⟨t, i, hi⟩ := t
  rintro ⟨u, hu⟩
  have hu' : ∀ i, sectionEmb T v (triangleVertex u i) =
      sectionEmb T ((v : ℕ) + 1) (triangleVertex t i) := fun i => by
    have h := congrArg Subtype.val hu
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg (fun p => p.2.1) h, congrArg (fun p => p.2.2) h]
  have e := hu' i
  rw [hi, sectionEmb_of_lt T (Nat.lt_succ_self _), sectionEmb_apply] at e
  split at e
  · rename_i hlt
    rw [Fin.castAdd_injective _ _ e] at hlt
    exact lt_irrefl _ hlt
  · exact (castAdd_lt_natAdd _ _).ne e.symm

variable (v) in
/-- The triangles of the slab outside its upper level, by index. -/
def slabTriangle : {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle //
      ∃ i, triangleVertex t i = v} ⊕
    {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge // e.1.1 = v ∨ e.1.2 = v} →
    {σ : (prismSlab T v (v + 1)).OrdTriangle // σ ∉ Set.range (triangleMap (sectionEmb T v)
      (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v)))} :=
  Sum.elim (fun t => ⟨slabLower v t, slabLower_notMem_range t⟩)
    fun e => ⟨slabLoop v e, slabLoop_notMem_range e _⟩

/-- A triangle of the slab lies in a level or stands over an edge at the vertex. -/
theorem mem_range_or_exists_slabLoop_eq (σ : (prismSlab T v (v + 1)).OrdTriangle) :
    σ ∈ Set.range (triangleMap (sectionEmb T v)
        (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v))) ∨
      σ ∈ Set.range (triangleMap (sectionEmb T ((v : ℕ) + 1))
        (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl)) ∨
      ∃ e, slabLoop v e = σ := by
  rcases exists_map_sectionEmb_eq_or_both_mem σ.2.2.2 with ⟨t, ht, h⟩ | ⟨t, ht, h⟩ | ⟨hb, ht⟩
  · exact Or.inl (mem_range_triangleMap _ _ ht σ h)
  · exact Or.inr (Or.inl (mem_range_triangleMap _ _ ht σ h))
  · refine Or.inr (Or.inr ?_)
    obtain ⟨p, hp⟩ := prismTriangle_surjective T ⟨σ.1, σ.2.1, σ.2.2.1, σ.2.2.2.1⟩
    have hp' : prismTriangleVerts T p = σ.1 := congrArg Subtype.val hp
    rw [← hp'] at hb ht
    obtain ⟨t, j⟩ | ⟨e, b⟩ := p
    · exfalso
      have h₁ : (t.1.1 : ℕ) < t.1.2.1 := t.2.1
      have h₂ : (t.1.2.1 : ℕ) < t.1.2.2 := t.2.2.1
      have h₃ := v.isLt
      fin_cases j <;> simp [prismTriangleVerts, Fin.ext_iff] at hb ht <;> omega
    · have hlt : (e.1.1 : ℕ) < e.1.2 := e.2.1
      have h₃ := v.isLt
      have he₂ := e.1.2.isLt
      cases b <;> simp [prismTriangleVerts, Fin.ext_iff] at hb ht
      · have hv : e.1.1 = v := Fin.ext (by omega)
        exact ⟨⟨e, Or.inl hv⟩, Subtype.ext ((slabLoop_of_left _ hv).trans hp')⟩
      · have hv : e.1.2 = v := Fin.ext (by omega)
        exact ⟨⟨e, Or.inr hv⟩, Subtype.ext ((slabLoop_of_right _ hv).trans hp')⟩

/-- The triangles of the slab outside its upper level are the lower copies of the triangles at
the vertex and one triangle over each edge at it. -/
theorem bijective_slabTriangle : Function.Bijective (slabTriangle (T := T) v) := by
  refine ⟨fun p q h => ?_, fun σ => ?_⟩
  · have h' := congrArg Subtype.val h
    rcases p with t | e <;> rcases q with t' | e'
    · exact congrArg Sum.inl (Subtype.ext (triangleMap_injective (sectionEmb T ((v : ℕ) + 1))
        (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl) h'))
    · exact absurd ⟨t.1, h'⟩
        (slabLoop_notMem_range e' (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl))
    · exact absurd ⟨t'.1, h'.symm⟩
        (slabLoop_notMem_range e (map_sectionEmb_mem_prismSlab (Nat.le_succ v) le_rfl))
    · exact congrArg Sum.inr (slabLoop_injective h')
  · rcases mem_range_or_exists_slabLoop_eq σ.1 with h | ⟨t, h⟩ | ⟨e, h⟩
    · exact absurd h σ.2
    · by_cases ht : ∃ i, triangleVertex t i = v
      · exact ⟨.inl ⟨t, ht⟩, Subtype.ext h⟩
      · exact absurd ⟨t, (triangleMap_succ_eq t (not_exists.1 ht)).symm.trans h⟩ σ.2
    · exact ⟨.inr e, Subtype.ext h⟩

open Classical in
/-- A product over the triangles of the slab that leaves out the upper level is the product over
the triangles at the vertex, in the lower level, times the product over the loop triangles. -/
theorem finprod_slab_triangles {M : Type*} [CommMonoid M]
    (g : (prismSlab T v (v + 1)).OrdTriangle → M) :
    ∏ᶠ σ, (if σ ∈ Set.range (triangleMap (sectionEmb T v)
        (map_sectionEmb_mem_prismSlab le_rfl (Nat.le_succ v))) then 1 else g σ) =
      (∏ᶠ t, g (slabLower v t)) * ∏ᶠ e, g (slabLoop v e) := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have := Fintype.ofFinite (prismSlab T v (v + 1)).OrdTriangle
  have := Fintype.ofFinite {t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle //
    ∃ i, triangleVertex t i = v}
  have := Fintype.ofFinite {e : T.complex.toPreAbstractSimplicialComplex.OrdEdge //
    e.1.1 = v ∨ e.1.2 = v}
  simp only [finprod_eq_prod_of_fintype]
  refine Eq.trans (Finset.prod_congr rfl fun σ _ => (ite_not _ _ _).symm) ?_
  rw [← Finset.prod_filter, Finset.prod_subtype (M := M) _ fun σ =>
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))]
  rw [← bijective_slabTriangle.prod_comp fun σ => g σ.1, Fintype.prod_sum_type]
  rfl

end LatticeConjectures
