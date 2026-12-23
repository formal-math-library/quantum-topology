import Canon.Lemmas.Links2.Proofs.TriangleSurface.Boundary
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Acyclic
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Acyclic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Acyclic sets of triangles have no first homology modulo 2

A finite set of triangles is acyclic in the sense of the proofs, `Canon.TriangleSurface.IsAcyclic`,
when every chain of edges without boundary is the boundary of a chain of triangles, with
coefficients modulo 2. This holds exactly when the first simplicial homology modulo 2 of the complex
that the triangles generate vanishes.

## Main results

* `Published2.Links.TriangleSurface.isAcyclic_iff_isZero_homology`: for every set of triangles.
* `Published2.Links.TriangleSurface.isAcyclic_iff_exactAt`: for every simplicial complex with these
  triangles and their edges.
-/

universe u

open Finset AbstractSimplicialComplex CategoryTheory

namespace Published2.Links.TriangleSurface

variable {α : Type u} [LinearOrder α] {K : AbstractSimplicialComplex α} {q : ℕ}

/-- The coefficients of the chain `∑ z(s) s`. -/
theorem chain_apply {Z : Finset (Finset α)} (hZ : ∀ s ∈ Z, s ∈ K ∧ s.card = q + 1)
    (z : Finset α → ZMod 2) (s : K.Simplex q) :
    chain hZ z s = if s.vertices ∈ Z then z s.vertices else 0 := by
  classical
  rw [chain, Finsupp.finsetSum_apply]
  split_ifs with h
  · rw [sum_eq_single ⟨s.vertices, h⟩]
    · exact Finsupp.single_eq_same
    · exact fun t _ ht => Finsupp.single_eq_of_ne fun e =>
        ht (Subtype.ext (congrArg Simplex.vertices e).symm)
    · exact fun h => (h (mem_univ _)).elim
  · exact sum_eq_zero fun t _ => Finsupp.single_eq_of_ne fun e => h (by rw [e]; exact t.2)

/-- When `Z` contains all `q`-simplices, every chain is of the form `∑ z(s) s`. -/
theorem exists_chain_eq {Z : Finset (Finset α)} (hZ : ∀ s ∈ Z, s ∈ K ∧ s.card = q + 1)
    (hall : ∀ s ∈ K, s.card = q + 1 → s ∈ Z) (c : K.Simplex q →₀ ZMod 2) :
    ∃ z, chain hZ z = c := by
  classical
  refine ⟨fun s => if h : s ∈ K ∧ s.card = q + 1 then c ⟨s, h.1, h.2⟩ else 0, ?_⟩
  ext s
  rw [chain_apply, if_pos (hall _ s.mem s.card_eq), dif_pos ⟨s.mem, s.card_eq⟩]

variable {T : Finset (Finset α)}

/-- Let `K` be a simplicial complex whose triangles are the members of `T` and whose edges are the
edges of these.  Then `T` is acyclic exactly when the simplicial chain complex of `K` with
coefficients modulo 2 is exact in degree 1. -/
theorem isAcyclic_iff_exactAt (hT : ∀ t, t ∈ T ↔ t ∈ K ∧ t.card = 3)
    (hE : ∀ e, e ∈ Canon.TriangleSurface.edges T ↔ e ∈ K ∧ e.card = 2) :
    Canon.TriangleSurface.IsAcyclic T ↔ (K.simplicialChainComplex (ZMod 2)).ExactAt 1 := by
  have hT' := fun t => (hT t).1
  have hE' := fun e => (hE e).1
  have hd : ∀ q, ((K.simplicialChainComplex (ZMod 2)).d (q + 1) q).hom =
      simplicialBoundaryMap K (ZMod 2) q := fun q =>
    congrArg ModuleCat.Hom.hom (ChainComplex.of_d
      (fun q => ModuleCat.of (ZMod 2) (K.Simplex q →₀ ZMod 2))
      (fun q => ModuleCat.ofHom (simplicialBoundaryMap K (ZMod 2) q)) q)
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp), ShortComplex.moduleCat_exact_iff]
  have key : (∀ x : K.Simplex 1 →₀ ZMod 2, simplicialBoundaryMap K (ZMod 2) 0 x = 0 →
      ∃ y, simplicialBoundaryMap K (ZMod 2) 1 y = x) ↔ Canon.TriangleSurface.IsAcyclic T := by
    have hcycle : ∀ c : Finset α → ZMod 2,
        simplicialBoundaryMap K (ZMod 2) 0 (chain hE' c) = 0 ↔
          ∀ v, Canon.TriangleSurface.edgeSum (Canon.TriangleSurface.edges T) c v = 0 := by
      intro c
      refine ⟨fun h v => ?_, fun h => Finsupp.ext fun v => ?_⟩
      · rw [edgeSum_eq_simplicialBoundaryMap hE' c v, h, Finsupp.zero_apply]
      · obtain ⟨v, hv, hcard⟩ := v
        obtain ⟨v, rfl⟩ := card_eq_one.1 hcard
        exact (edgeSum_eq_simplicialBoundaryMap hE' c v).symm.trans (h v)
    have hbound : ∀ c R : Finset α → ZMod 2,
        simplicialBoundaryMap K (ZMod 2) 1 (chain hT' R) = chain hE' c ↔
          ∀ e ∈ Canon.TriangleSurface.edges T, Canon.TriangleSurface.coboundary T R e = c e := by
      intro c R
      refine ⟨fun h e he => ?_, fun h => Finsupp.ext fun e => ?_⟩
      · have := coboundary_eq_simplicialBoundaryMap hT' R ⟨e, (hE' e he).1, (hE' e he).2⟩
        rw [h, chain_apply, if_pos he] at this
        exact this
      · have he := (hE e.vertices).2 ⟨e.mem, e.card_eq⟩
        rw [← coboundary_eq_simplicialBoundaryMap hT' R e, chain_apply, if_pos he, h _ he]
    constructor
    · intro h c hc
      obtain ⟨y, hy⟩ := h (chain hE' c) ((hcycle c).2 hc)
      obtain ⟨R, rfl⟩ := exists_chain_eq hT' (fun t h h' => (hT t).2 ⟨h, h'⟩) y
      exact ⟨R, (hbound c R).1 hy⟩
    · intro h x hx
      obtain ⟨c, rfl⟩ := exists_chain_eq hE' (fun e h h' => (hE e).2 ⟨h, h'⟩) x
      obtain ⟨R, hR⟩ := h c ((hcycle c).1 hx)
      exact ⟨chain hT' R, (hbound c R).2 hR⟩
  rw [← key, ← hd, ← hd]
  rfl

/-- A finite set `T` of triangles is acyclic exactly when the first simplicial homology with
coefficients modulo 2 of the complex that `T` generates vanishes.  (The elements of `α` that are no
vertices of `T` are isolated vertices of this complex.) -/
theorem isAcyclic_iff_isZero_homology (hT : ∀ t ∈ T, t.card = 3) :
    Canon.TriangleSurface.IsAcyclic T ↔
      Limits.IsZero (((complex T).addSingletons.simplicialChainComplex (ZMod 2)).homology 1) := by
  have key : ∀ s : Finset α, s.card ≠ 1 → (s ∈ (complex T).addSingletons ↔ s ∈ complex T) := by
    intro s hs
    refine ⟨fun h => h.resolve_right ?_, .inl⟩
    rintro ⟨v, rfl⟩
    exact hs (card_singleton v)
  rw [isAcyclic_iff_exactAt (K := (complex T).addSingletons) (fun t => ?_) fun e => ?_,
    HomologicalComplex.exactAt_iff_isZero_homology]
  · constructor
    · intro h
      have h3 := hT t h
      exact ⟨(key t (by omega)).2 ((mem_complex_iff_mem hT (by norm_num) h3).2 h), h3⟩
    · rintro ⟨h, h3⟩
      exact (mem_complex_iff_mem hT (by norm_num) h3).1 ((key t (by omega)).1 h)
  · constructor
    · intro h
      have h2 := (Canon.TriangleSurface.mem_edges.1 h).1
      exact ⟨(key e (by omega)).2 ((mem_complex_iff_mem_edges h2).2 h), h2⟩
    · rintro ⟨h, h2⟩
      exact (mem_complex_iff_mem_edges h2).1 ((key e (by omega)).1 h)

/-- The same for the copy `Port.TriangleSurface.IsAcyclic` of this notion. -/
theorem port_isAcyclic_iff_isZero_homology (hT : ∀ t ∈ T, t.card = 3) :
    Port.TriangleSurface.IsAcyclic T ↔
      Limits.IsZero (((complex T).addSingletons.simplicialChainComplex (ZMod 2)).homology 1) :=
  isAcyclic_iff_isZero_homology hT

end Published2.Links.TriangleSurface
