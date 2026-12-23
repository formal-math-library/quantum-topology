/-
The ranked state sum under renamings of a complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality

/-!
# Renamings of complexes

A renaming between two complexes matches their tetrahedra, faces, edges and vertices and relists
the vertices of every tetrahedron evenly. It leaves the ranked state sum unchanged when the ranks
and the colourings correspond.

## Main definitions and results

* `SpineCalculus.TetComplex.Renaming`: a renaming.
* `SpineCalculus.TetComplex.Renaming.rankedSum_eq`: the invariance of the ranked state sum.
-/

open scoped Classical

namespace SpineCalculus

namespace TetComplex

/-- A renaming of the tetrahedra, faces, edges and vertices of a complex with even relistings of
the vertices of the tetrahedra. -/
structure Renaming (K K' : TetComplex) where
  /-- The tetrahedra. -/
  tet : K.Tet ≃ K'.Tet
  /-- The relisting of the vertices of each tetrahedron. -/
  relist : K.Tet → Equiv.Perm (Fin 4)
  /-- It keeps the listings positive. -/
  sign_relist : ∀ t, Equiv.Perm.sign (relist t) = 1
  /-- The faces. -/
  face : K.Face ≃ K'.Face
  /-- The edges. -/
  edge : K.Edge ≃ K'.Edge
  /-- The vertices. -/
  vertex : K.Vertex ≃ K'.Vertex
  /-- The vertices of the tetrahedra correspond. -/
  vertex_eq : ∀ t a, K'.vertex (tet t) (relist t a) = vertex (K.vertex t a)
  /-- Their edges correspond. -/
  edge_eq : ∀ t a b, a ≠ b → K'.edge (tet t) (relist t a) (relist t b) = edge (K.edge t a b)
  /-- Their faces correspond. -/
  faceOf_eq : ∀ t a, K'.faceOf (tet t) (relist t a) = face (K.faceOf t a)
  /-- The links correspond. -/
  mem_link : ∀ e, edge e ∈ K'.link ↔ e ∈ K.link

variable {G : Type*} [AddCommGroup G] {X : Set G} {k : Type*} [Field k] {Λ : Type*} [DecidableEq Λ]
  (S : SymbolSystem G X k Λ) {K K' : TetComplex} (R : Renaming K K') {rk : K.Vertex ↪ ℕ}
  {rk' : K'.Vertex ↪ ℕ} (hrk : ∀ v, rk' (R.vertex v) = rk v)
include hrk

/-- Corresponding ranks are ordered alike on corresponding tetrahedra. -/
theorem Renaming.mono (t : K.Tet) (a b : Fin 4) (h : rk (K.vertex t a) < rk (K.vertex t b)) :
    rk' (K'.vertex (R.tet t) (R.relist t a)) < rk' (K'.vertex (R.tet t) (R.relist t b)) := by
  rwa [R.vertex_eq, R.vertex_eq, hrk, hrk]

/-- A renaming keeps the scalar symbol of a tetrahedron. -/
theorem Renaming.tetSymbol_eq (c : K.Edge → Λ) (r : K.Face → ℕ) (t : K.Tet) :
    K'.tetSymbol rk' S (c ∘ R.edge.symm) (r ∘ R.face.symm) (R.tet t) = K.tetSymbol rk S c r t :=
  tetSymbol_congr rk rk' S (R.sign_relist t) (R.mono hrk t)
    (fun a b hab => by simp [R.edge_eq t a b hab]) fun a => by simp [R.faceOf_eq]

/-- A renaming keeps the number of indices of a face. -/
theorem Renaming.faceMult_eq (c : K.Edge → Λ) (f : K.Face) :
    K'.faceMult rk' S (c ∘ R.edge.symm) (R.face f) = K.faceMult rk S c f := by
  obtain ⟨t, a, rfl⟩ : ∃ t a, K.faceOf t a = f :=
    ⟨_, _, K.faceOf_side (f, false)⟩
  rw [← R.faceOf_eq, ← K'.sideMult_eq_faceMult, ← K.sideMult_eq_faceMult]
  exact sideMult_congr rk rk' S (R.mono hrk t) a fun x y _ _ hxy => by
    simp [R.edge_eq t x y hxy]

/-- A renaming carries the top end of an edge to the top end. -/
theorem Renaming.topEnd_eq (e : K.Edge) :
    K'.topEnd rk' (R.edge e) = R.vertex (K.topEnd rk e) ∧ K.topEnd rk e ∈ K.ends e := by
  obtain ⟨t, a, b, hab, rfl⟩ := K.exists_edge_eq e
  rw [← R.edge_eq t a b hab]
  rcases le_total (rk (K.vertex t a)) (rk (K.vertex t b)) with h | h
  · rw [K.topEnd_eq rk (K.ends_edge t a b hab) h,
      K'.topEnd_eq rk' (K'.ends_edge _ _ _ ((R.relist t).injective.ne hab))
        (by rwa [R.vertex_eq, R.vertex_eq, hrk, hrk]), R.vertex_eq, K.ends_edge t a b hab]
    exact ⟨rfl, Sym2.mem_mk_right _ _⟩
  · rw [K.topEnd_eq rk ((K.ends_edge t a b hab).trans Sym2.eq_swap) h,
      K'.topEnd_eq rk' ((K'.ends_edge _ _ _ ((R.relist t).injective.ne hab)).trans Sym2.eq_swap)
        (by rwa [R.vertex_eq, R.vertex_eq, hrk, hrk]), R.vertex_eq, K.ends_edge t a b hab]
    exact ⟨rfl, Sym2.mem_mk_left _ _⟩

omit hrk in
/-- A renaming keeps the weight of a label on an edge. -/
theorem Renaming.labelWeight_eq (e : K.Edge) (x : Λ) :
    K'.labelWeight S (R.edge e) x = K.labelWeight S e x := by
  simp [labelWeight, R.mem_link]

/-- **A renaming keeps the ranked state sum.** -/
theorem Renaming.rankedSum_eq (Φ : K.Colouring G) (Φ' : K'.Colouring G)
    (hΦ : ∀ e v, v ∈ K.ends e → Φ'.value (R.edge e) (R.vertex v) = Φ.value e v) :
    K'.rankedSum rk' S Φ' = K.rankedSum rk S Φ := by
  have hs : ∀ (K : TetComplex) (rk : K.Vertex ↪ ℕ) (Φ : K.Colouring G), K.rankedSum rk S Φ =
      ∑ c ∈ Fintype.piFinset (K.edgeLabels rk S Φ), (∏ e, K.labelWeight S e (c e)) *
        ∑ r ∈ Fintype.piFinset fun f => Finset.range (K.faceMult rk S c f),
          ∏ t, K.tetSymbol rk S c r t := fun _ _ _ => rfl
  rw [hs, hs]
  have hl : ∀ e, K'.edgeLabels rk' S Φ' (R.edge e) = K.edgeLabels rk S Φ e := fun e => by
    rw [edgeLabels, edgeLabels, (R.topEnd_eq hrk e).1, hΦ e _ (R.topEnd_eq hrk e).2]
  refine Finset.sum_nbij' (fun c => c ∘ R.edge) (fun c => c ∘ R.edge.symm)
    (fun c hc => ?_) (fun c hc => ?_) (fun c _ => by funext; simp) (fun c _ => by funext; simp)
    fun c _ => ?_
  · simp only [Fintype.mem_piFinset, Function.comp_apply] at hc ⊢
    exact fun e => by rw [← hl]; exact hc _
  · simp only [Fintype.mem_piFinset, Function.comp_apply] at hc ⊢
    intro e'
    obtain ⟨e, rfl⟩ := R.edge.surjective e'
    rw [hl, Equiv.symm_apply_apply]
    exact hc e
  · obtain ⟨c, rfl⟩ : ∃ d : K.Edge → Λ, c = d ∘ R.edge.symm := ⟨c ∘ R.edge, by funext; simp⟩
    have hc' : (c ∘ R.edge.symm) ∘ R.edge = c := by funext; simp
    simp only [hc']
    congr 1
    · refine (Fintype.prod_equiv R.edge _ _ fun e => ?_).symm
      simp [R.labelWeight_eq S]
    · refine Finset.sum_nbij' (fun r => r ∘ R.face) (fun r => r ∘ R.face.symm)
        (fun r hr => ?_) (fun r hr => ?_) (fun r _ => by funext; simp) (fun r _ => by funext; simp)
        fun r _ => ?_
      · simp only [Fintype.mem_piFinset, Finset.mem_range, Function.comp_apply] at hr ⊢
        exact fun f => by rw [← R.faceMult_eq S hrk c f]; exact hr _
      · simp only [Fintype.mem_piFinset, Finset.mem_range, Function.comp_apply] at hr ⊢
        intro f'
        obtain ⟨f, rfl⟩ := R.face.surjective f'
        rw [R.faceMult_eq S hrk c f, Equiv.symm_apply_apply]
        exact hr f
      · refine (Fintype.prod_equiv R.tet _ _ fun t => ?_).symm
        rw [← R.tetSymbol_eq S hrk c (r ∘ R.face) t]
        congr 1
        funext f
        simp

end TetComplex

end SpineCalculus
