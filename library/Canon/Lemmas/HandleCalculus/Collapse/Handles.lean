/-
The collapse of a handlebody onto a polyhedron of dimension two.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Cube
import Canon.Lemmas.HandleCalculus.Collapse.Image

/-!
# Collapses of handlebodies

A handle collapses onto its attaching region and core.  Below a handle the attaching sphere
leaves a trail of one dimension more when the rest is collapsed, so a polyhedron built from
handles of index at most two, attached in any order, collapses onto one of dimension at most two.

* `HandleCalculus.exists_image_triangulation`: images under PL embeddings keep the bound on the
  numbers of vertices of faces.
* `HandleCalculus.exists_collapse_of_hasHandleDecomposition`: the collapse.
* `HandleCalculus.exists_reflTransGen_collapse_of_hasHandleDecomposition`: its simplicial form.
-/

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

/-- The image of a polyhedron under a PL embedding has a triangulation whose faces have no more
vertices than those of the given one. -/
theorem exists_image_triangulation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Set E} {f : E → F} (hf : IsPLEmbeddingOn X f)
    (T : SimplicialComplex ℝ E) (hT : T.faces.Finite) (hTX : T.space ⊆ X) {c : ℕ}
    (hc : ∀ s ∈ T.faces, s.card ≤ c) :
    ∃ T' : SimplicialComplex ℝ F, T'.faces.Finite ∧ T'.space = f '' T.space ∧
      ∀ s ∈ T'.faces, s.card ≤ c := by
  classical
  obtain ⟨hinj, T₀, hT₀X, -, T₁, hT₁, hT₁T, haff⟩ := hf
  obtain ⟨S', A, -, hS', -, href, hA⟩ := exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) T hT trivial (fun _ : Unit => T₁) fun _ => hT₁
  obtain ⟨hAS, hAsp, hAT₁, -⟩ := hA ()
  have hsp : (A ()).space = T.space :=
    hAsp.trans (inter_eq_left.2 (by rw [hT₁T, hT₀X]; exact hTX))
  obtain ⟨img, himg, -⟩ := exists_imageComplex (A ()) f (hinj.mono (hsp.le.trans hTX))
    fun s hs => by
      obtain ⟨t, ht, hst⟩ := hAT₁ s hs
      obtain ⟨g, hg⟩ := haff t ht
      exact ⟨g, fun x hx => hg ⟨x, hT₁T ▸ T₁.convexHull_subset_space ht (hst hx)⟩ (hst hx)⟩
  refine ⟨img (A ()), ?_, ?_, fun s hs => ?_⟩
  · rw [(himg _ subset_rfl).1]
    exact (hS'.subset hAS).image _
  · rw [(himg _ subset_rfl).2, hsp]
  · rw [(himg _ subset_rfl).1] at hs
    obtain ⟨a, ha, rfl⟩ := hs
    obtain ⟨t, ht, hat⟩ := href a (hAS ha)
    exact Finset.card_image_le.trans
      ((card_le_of_convexHull_subset ((A ()).indep ha) hat).trans (hc t ht))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

omit [DecidableEq E] in
/-- One handle of index at most two keeps the existence of a collapse onto a polyhedron of
dimension at most two. -/
theorem exists_collapse_of_isHandleStep {n i : ℕ} (hi : i ≤ 2) {A B : SimplicialComplex ℝ E}
    (hA : A.faces.Finite) (h : IsHandleStep n i A B)
    (hK : ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧
      PolyhedronCollapses A.space K.space) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧
      PolyhedronCollapses B.space K.space := by
  obtain ⟨hin, e, he, hB, hAB, -⟩ := h
  obtain ⟨K, hK, hK3, hAK⟩ := hK
  have hslab : slab n i ⊆ Icc (-1 : Fin n → ℝ) 1 := fun p hp => hp.1
  have hatt : attachingRegion n i ⊆ Icc (-1 : Fin n → ℝ) 1 := fun p hp => hp.1
  -- the handle collapses onto its attaching region and core
  have h1 := polyhedronCollapses_union
    (polyhedronCollapses_image he subset_rfl (polyhedronCollapses_cube hin)) A hA fun x hx => by
      have : x ∈ e '' attachingRegion n i := hAB ▸ ⟨hx.2, hx.1⟩
      exact image_mono subset_union_right this
  rw [union_comm (e '' Icc (-1) 1), hB, image_union, union_assoc, union_eq_self_of_subset_left
    (show e '' attachingRegion n i ⊆ A.space from hAB ▸ inter_subset_left), union_comm] at h1
  -- the attaching sphere leaves a trail
  obtain ⟨T₁, hT₁, hT₁sp, hT₁c⟩ := exists_sphere_triangulation (n := n) (le_refl i)
  obtain ⟨TY, hTY, hYsp, hY2⟩ := exists_image_triangulation he T₁ hT₁
    (hT₁sp.le.trans (inter_subset_right.trans hatt)) fun s hs => (hT₁c s hs).trans hi
  have hYA : TY.space ⊆ A.space := by
    rw [hYsp, hT₁sp]
    exact (image_mono inter_subset_right).trans (hAB ▸ inter_subset_left)
  obtain ⟨TZ, hTZ, hZ3, hYZ, -, h2⟩ := exists_trail hAK TY hTY (d := 1) hY2 hYA
  -- put back the core
  obtain ⟨T₂, hT₂, hT₂sp, hT₂c⟩ := exists_slab_triangulation n i
  obtain ⟨TC, hTC, hCsp, hC3⟩ := exists_image_triangulation he T₂ hT₂ (hT₂sp.le.trans hslab)
    fun s hs => (hT₂c s hs).trans (Nat.succ_le_succ hi)
  have h3 := polyhedronCollapses_union h2 TC hTC fun x hx => by
    rw [hCsp, hT₂sp] at hx
    obtain ⟨hxA, p, hp, rfl⟩ := hx
    obtain ⟨q, hq, hqp⟩ : e p ∈ e '' attachingRegion n i :=
      hAB ▸ ⟨hxA, mem_image_of_mem e (hslab hp)⟩
    obtain rfl : q = p := he.1 (hatt hq) (hslab hp) hqp
    exact Or.inr (hYZ (hYsp ▸ hT₁sp ▸ ⟨q, ⟨hp, hq⟩, rfl⟩))
  rw [hCsp, hT₂sp] at h3
  obtain ⟨U₁, hU₁, hU₁sp, hU₁c⟩ := exists_union_triangulation_card_le hK hTZ hK3 hZ3
  obtain ⟨U, hU, hUsp, hUc⟩ := exists_union_triangulation_card_le hU₁ hTC hU₁c hC3
  refine ⟨U, hU, hUc, ?_⟩
  rw [hUsp, hU₁sp, hCsp, hT₂sp]
  exact polyhedronCollapses_trans h1 h3

/-- **Handlebodies collapse onto polyhedra of dimension two.** A polyhedron with a handle
decomposition with indices at most two collapses onto a polyhedron of dimension at most two. -/
theorem exists_collapse_of_hasHandleDecomposition {W : SimplicialComplex ℝ E} {n : ℕ} {I : Set ℕ}
    (hW : HasHandleDecomposition W n I) (hI : ∀ i ∈ I, i ≤ 2) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧
      PolyhedronCollapses W.space K.space := by
  obtain ⟨m, S, h0, hlast, hman, hstep⟩ := hW
  have key : ∀ j : Fin (m + 1), ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      (∀ s ∈ K.faces, s.card ≤ 3) ∧ PolyhedronCollapses (S j).space K.space := by
    intro j
    induction j using Fin.induction with
    | zero =>
      refine ⟨⊥, by simp [faces_bot], fun s hs => absurd hs (Set.notMem_empty s), ?_⟩
      rw [h0]
      have := polyhedronCollapses_refl (⊥ : SimplicialComplex ℝ E) (by simp [faces_bot])
      rwa [space_bot] at this ⊢
    | succ j ih =>
      obtain ⟨i, hi, hs⟩ := hstep j
      exact exists_collapse_of_isHandleStep (hI i hi) (hman _).1 hs ih
  exact hlast ▸ key (Fin.last m)

/-- A polyhedron with a handle decomposition with indices at most two has a triangulation which
collapses simplicially onto a subcomplex all of whose faces have at most three vertices. -/
theorem exists_reflTransGen_collapse_of_hasHandleDecomposition {W : SimplicialComplex ℝ E}
    {n : ℕ} {I : Set ℕ} (hW : HasHandleDecomposition W n I) (hI : ∀ i ∈ I, i ≤ 2) :
    ∃ S L : SimplicialComplex ℝ E, S.faces.Finite ∧ S.space = W.space ∧
      (∀ s ∈ L.faces, s.card ≤ 3) ∧ Relation.ReflTransGen IsElementaryCollapse S L := by
  obtain ⟨K, hK, hK3, hcol⟩ := exists_collapse_of_hasHandleDecomposition hW hI
  obtain ⟨S, -, hS, hSW, -, -⟩ := id hcol
  obtain ⟨S₀, hS₀, hS₀K, hext⟩ := exists_stable_collapse hcol S hS hSW
  -- a subdivision of both triangulations of the end
  obtain ⟨R, A, -, hR, -, href, hA⟩ := exists_adapted_subdivision (fun _ => True)
    (fun _ _ _ _ _ _ _ _ => trivial) K hK trivial (fun _ : Unit => S₀) fun _ => hS₀
  obtain ⟨hAR, hAsp, hAS₀, -⟩ := hA ()
  obtain ⟨T, hT, hTW, -, -, hcolT⟩ := hext (A ()) (hR.subset hAR)
    (by rw [hAsp, hS₀K, inter_self]) hAS₀
  refine ⟨T, A (), hT, hTW, fun s hs => ?_, hcolT⟩
  obtain ⟨t, ht, hst⟩ := href s (hAR hs)
  exact (card_le_of_convexHull_subset ((A ()).indep hs) hst).trans (hK3 t ht)

end HandleCalculus
