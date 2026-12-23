/-
Composing and uniting collapses of polyhedra.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Extension

/-!
# The calculus of collapses of polyhedra

* `HandleCalculus.polyhedronCollapses_refl`: a compact polyhedron collapses onto itself.
* `HandleCalculus.exists_stable_collapse`: a collapse of polyhedra can be made to refine any
  triangulation of the start and to end at any fine enough triangulation of the end.
* `HandleCalculus.polyhedronCollapses_trans`: transitivity.
* `HandleCalculus.polyhedronCollapses_union`: a collapse inside a union.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A collapse of complexes shrinks the polyhedron. -/
theorem space_subset_of_reflTransGen_collapse {S L : SimplicialComplex ℝ E}
    (h : Relation.ReflTransGen IsElementaryCollapse S L) : L.space ⊆ S.space := fun _ hx => by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact S.convexHull_subset_space (faces_subset_of_reflTransGen h hs) hxs

/-- A collapse of polyhedra ends inside the polyhedron it starts from. -/
theorem subset_of_polyhedronCollapses {P Q : Set E} (h : PolyhedronCollapses P Q) : Q ⊆ P := by
  obtain ⟨S, L, -, rfl, rfl, hcol⟩ := h
  exact space_subset_of_reflTransGen_collapse hcol

/-- A collapse of polyhedra ends at the polyhedron of a finite complex. -/
theorem exists_triangulation_of_polyhedronCollapses {P Q : Set E} (h : PolyhedronCollapses P Q) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧ L.space = Q := by
  obtain ⟨S, L, hS, -, hL, hcol⟩ := h
  exact ⟨L, finite_of_reflTransGen hcol hS, hL⟩

/-- The polyhedron of a finite complex collapses onto itself. -/
theorem polyhedronCollapses_refl (T : SimplicialComplex ℝ E) (hT : T.faces.Finite) :
    PolyhedronCollapses T.space T.space :=
  ⟨T, T, hT, rfl, rfl, Relation.ReflTransGen.refl⟩

/-- **Stability of collapses.** If `P` collapses onto `Q`, every finite triangulation `T` of `P`
has a triangulation `S₀` of `Q` every finite subdivision of which is the end of a simplicial
collapse of a subdivision of `T`. -/
theorem exists_stable_collapse {P Q : Set E} (h : PolyhedronCollapses P Q)
    (T : SimplicialComplex ℝ E) (hT : T.faces.Finite) (hTP : T.space = P) :
    ∃ S₀ : SimplicialComplex ℝ E, S₀.faces.Finite ∧ S₀.space = Q ∧
      ∀ R : SimplicialComplex ℝ E, R.faces.Finite → R.space = Q →
        (∀ s ∈ R.faces, ∃ t ∈ S₀.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) →
        ∃ T' : SimplicialComplex ℝ E, T'.faces.Finite ∧ T'.space = P ∧
          (∀ s ∈ T'.faces, ∃ t ∈ T.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
          R.faces ⊆ T'.faces ∧ Relation.ReflTransGen IsElementaryCollapse T' R := by
  obtain ⟨S, L, hS, hSP, hLQ, hcol⟩ := h
  obtain ⟨S', L', hS', hsp, hsp', hcol', -, hrefT⟩ :=
    exists_collapse_refinement hS hcol hT (hSP.trans hTP.symm).le
  refine ⟨L', finite_of_reflTransGen hcol' hS', hsp'.trans hLQ, fun R hR hRQ href => ?_⟩
  obtain ⟨T', hT', hspT, hrefS, hsub, hcolT⟩ :=
    exists_extension hcol' R hR (hRQ.trans (hsp'.trans hLQ).symm) href
  refine ⟨T', hT', hspT.trans (hsp.trans hSP), fun s hs => ?_, hsub, hcolT⟩
  obtain ⟨t, ht, hst⟩ := hrefS s hs
  obtain ⟨u, hu, htu⟩ := hrefT t ht
  exact ⟨u, hu, hst.trans htu⟩

/-- **Transitivity** of collapses of polyhedra. -/
theorem polyhedronCollapses_trans {P Q R : Set E} (h₁ : PolyhedronCollapses P Q)
    (h₂ : PolyhedronCollapses Q R) : PolyhedronCollapses P R := by
  obtain ⟨S, -, hS, hSP, -, -⟩ := id h₁
  obtain ⟨S₀, hS₀, hS₀Q, hext⟩ := exists_stable_collapse h₁ S hS hSP
  obtain ⟨U₀, hU₀, hU₀R, hext₂⟩ := exists_stable_collapse h₂ S₀ hS₀ hS₀Q
  obtain ⟨T₂, hT₂, hT₂Q, href, -, hcol₂⟩ := hext₂ U₀ hU₀ hU₀R fun s hs => ⟨s, hs, subset_rfl⟩
  obtain ⟨T', hT', hT'P, -, -, hcol⟩ := hext T₂ hT₂ hT₂Q href
  exact ⟨T', U₀, hT', hT'P, hU₀R, hcol.trans hcol₂⟩

/-- A collapse of `Q` onto `R` collapses the union with a polyhedron that meets `Q` inside `R`. -/
theorem polyhedronCollapses_union {Q R : Set E} (h : PolyhedronCollapses Q R)
    (TA : SimplicialComplex ℝ E) (hTA : TA.faces.Finite) (hQA : Q ∩ TA.space ⊆ R) :
    PolyhedronCollapses (Q ∪ TA.space) (R ∪ TA.space) := by
  classical
  obtain ⟨S, -, hS, hSQ, -, -⟩ := id h
  obtain ⟨S₀, hS₀, hS₀R, hext⟩ := exists_stable_collapse h S hS hSQ
  obtain ⟨M, A, hM, hMsp, hA⟩ := exists_common_triangulation
    (fun b : Bool => if b then S₀ else TA) fun b => by cases b <;> simpa
  have hMsp' : M.space = R ∪ TA.space := by
    rw [hMsp, ← hS₀R, Set.union_eq_iUnion]
    exact iUnion_congr fun b => by cases b <;> rfl
  obtain ⟨hA₀, hA₀sp, hA₀ref, hA₀full⟩ := hA true
  simp only [if_true] at hA₀sp hA₀ref hA₀full
  obtain ⟨T', hT', hT'Q, -, hsub, hcol⟩ :=
    hext (A true) (hM.subset hA₀) (hA₀sp.trans hS₀R) hA₀ref
  have hRQ := subset_of_polyhedronCollapses h
  obtain ⟨U, hUf, hUsp⟩ := exists_union hsub hA₀ (by
    rw [hT'Q, hMsp', hA₀sp, hS₀R]
    rintro x ⟨hxQ, hxR | hxA⟩
    · exact hxR
    · exact hQA ⟨hxQ, hxA⟩)
  refine ⟨U, M, hUf ▸ hT'.union hM, ?_, hMsp',
    reflTransGen_union hcol U hUf (fun s hs => hA₀full s hs.2 ?_) hA₀⟩
  · rw [hUsp, hT'Q, hMsp', ← union_assoc, union_eq_self_of_subset_right hRQ]
  · intro x hx
    rw [hS₀R]
    have hxQ : x ∈ Q := hT'Q ▸ T'.convexHull_subset_space hs.1 hx
    rcases (hMsp' ▸ M.convexHull_subset_space hs.2 hx : x ∈ R ∪ TA.space) with e | e
    · exact e
    · exact hQA ⟨hxQ, e⟩

end HandleCalculus
