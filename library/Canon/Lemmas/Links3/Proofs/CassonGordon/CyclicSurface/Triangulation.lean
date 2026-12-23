/-
The Fermat surface as an oriented triangulation.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Degree
import Canon.Lemmas.Links3.Proofs.CassonGordon.CyclicSurface.EdgeCocycle
import Canon.Triangulation.Simplex

/-!
# The oriented triangulation of the Fermat surface

The simplicial complex of the Fermat surface triangulates the surface.  Its vertices are numbered
by the colours first, and the triangles of the two levels have opposite signs.

## Main definitions

* `Published3.Links.CyclicSurface.triangulation`: the triangulation.
* `Published3.Links.CyclicSurface.triangleEquiv`: its triangles.
* `Published3.Links.CyclicSurface.orientation`: its orientation.
-/

open Knot.CassonGordon Knot.CassonGordon.CyclicSurface AbstractSimplicialComplex

noncomputable section

namespace Published3.Links.CyclicSurface

variable {N : ℕ} [NeZero N]

/-- The numbering of the vertices of the surface, by the colours first. -/
def vertexIndex : Fin 3 × ZMod N ≃ Fin (3 * N) :=
  ((Equiv.refl _).prodCongr (ZMod.finEquiv N).symm.toEquiv).trans finProdFinEquiv

/-- A vertex of a smaller colour comes first. -/
theorem vertexIndex_lt {v w : Fin 3 × ZMod N} (h : v.1 < w.1) : vertexIndex v < vertexIndex w := by
  show ((ZMod.finEquiv N).symm v.2 : ℕ) + N * v.1 < ((ZMod.finEquiv N).symm w.2 : ℕ) + N * w.1
  have h1 := ((ZMod.finEquiv N).symm v.2).isLt
  have h2 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at h2
  omega

/-- The vertices of a triangle, by their numbers. -/
def indexFinset (t : Triangle N) : Finset (Fin (3 * N)) :=
  (vertexFinset t).map vertexIndex.toEmbedding

/-- A number belongs to a vertex of a triangle exactly when the vertex is the one of its colour. -/
theorem mem_indexFinset {t : Triangle N} {v : Fin 3 × ZMod N} :
    vertexIndex v ∈ indexFinset t ↔ t.vertex v.1 = v.2 := by
  rw [indexFinset, ← mem_vertexFinset]
  exact Finset.mem_map' _

/-- The simplicial complex of the surface on the numbers of the vertices. -/
def indexComplex (N : ℕ) [NeZero N] : AbstractSimplicialComplex (Fin (3 * N)) where
  faces := {s | s.map vertexIndex.symm.toEmbedding ∈ surfaceComplex N}
  isRelLowerSet_faces := fun s hs =>
    ⟨Finset.map_nonempty.1 hs.1, fun _ h hn => ⟨hn.map, hs.2.imp fun t ht =>
      (Finset.map_subset_map.2 h).trans ht⟩⟩
  singleton_mem v := by
    show Finset.map _ _ ∈ surfaceComplex N
    rw [Finset.map_singleton]
    exact (surfaceComplex N).singleton_mem _

/-- The simplices are the nonempty sets of vertices of the triangles. -/
theorem mem_indexComplex {s : Finset (Fin (3 * N))} :
    s ∈ indexComplex N ↔ s.Nonempty ∧ ∃ t : Triangle N, s ⊆ indexFinset t := by
  show (s.map vertexIndex.symm.toEmbedding).Nonempty ∧
    (∃ t : Triangle N, s.map vertexIndex.symm.toEmbedding ⊆ vertexFinset t) ↔ _
  rw [Finset.map_nonempty]
  refine and_congr_right fun _ => exists_congr fun t => ?_
  rw [Finset.map_subset_iff_subset_preimage]
  refine forall₂_congr fun i _ => ?_
  rw [Finset.mem_preimage]
  exact (Finset.mem_map_equiv (f := vertexIndex)).symm

/-- The triangles are simplices. -/
theorem indexFinset_mem (t : Triangle N) : indexFinset t ∈ indexComplex N :=
  mem_indexComplex.2 ⟨⟨_, (mem_indexFinset (v := (0, t.vertex 0))).2 rfl⟩, t, subset_rfl⟩

/-- The coordinates of a point of the realisation, by the colours and numbers of the vertices. -/
theorem exists_eq_of_mem_stdRealization {x : Fin (3 * N) → ℝ}
    (hx : x ∈ (indexComplex N).stdRealization) :
    ∃ (t : Triangle N) (l : stdSimplex ℝ (Fin 3)),
      (fun k a => x (vertexIndex (k, a))) = fun k a => if a = t.vertex k then l.1 k else 0 := by
  simp only [stdRealization, Set.mem_iUnion] at hx
  obtain ⟨s, hs, hx, h0⟩ := hx
  obtain ⟨-, t, ht⟩ := mem_indexComplex.1 hs
  have hv : ∀ k a, a ≠ t.vertex k → x (vertexIndex (k, a)) = 0 := fun k a ha =>
    h0 _ fun h => ha (mem_indexFinset.1 (ht h)).symm
  refine ⟨t, ⟨fun k => x (vertexIndex (k, t.vertex k)), fun k => hx.1 _, ?_⟩, ?_⟩
  · rw [← hx.2, ← Equiv.sum_comp vertexIndex, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ =>
      (Finset.sum_eq_single _ (fun a _ ha => hv k a ha) (by simp)).symm
  · funext k a
    split_ifs with h
    · rw [h]
    · exact hv k a h

/-- The weights of a point of the surface are a point of the realisation. -/
theorem mem_stdRealization (p : CyclicSurface N) :
    (fun i => p.1 (vertexIndex.symm i).1 (vertexIndex.symm i).2) ∈
      (indexComplex N).stdRealization := by
  obtain ⟨q, t, l, rfl⟩ := p
  simp only [stdRealization, Set.mem_iUnion]
  refine ⟨indexFinset t, indexFinset_mem t, ⟨fun i => ?_, ?_⟩, fun i hi => if_neg fun h => hi ?_⟩
  · simp only
    split_ifs
    exacts [l.2.1 _, le_rfl]
  · rw [← Equiv.sum_comp vertexIndex, Fintype.sum_prod_type, ← l.2.2]
    simp
  · rw [← vertexIndex.apply_symm_apply i]
    exact mem_indexFinset.2 h.symm

/-- **The triangulation of the Fermat surface** by its simplicial complex. -/
def triangulation (N : ℕ) [NeZero N] : TriangulationB (CyclicSurface N) :=
  TriangulationB.ofHomeomorph (indexComplex N)
    { toFun := fun x => ⟨fun k a => x.1 (vertexIndex (k, a)), exists_eq_of_mem_stdRealization x.2⟩
      invFun := fun p => ⟨_, mem_stdRealization p⟩
      left_inv := fun x => Subtype.ext (funext fun i => by simp)
      right_inv := fun p => Subtype.ext (funext fun k => funext fun a => by simp)
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun k => continuous_pi fun a => ?_) _
        exact (continuous_apply _).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val) }

/-- A triangle has three vertices. -/
theorem card_indexFinset (t : Triangle N) : (indexFinset t).card = 3 := by
  rw [indexFinset, Finset.card_map, vertexFinset, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- A triangle of the surface as a simplex of the triangulation. -/
def triangleFace (t : Triangle N) : (triangulation N).Simplex 2 :=
  ⟨indexFinset t, indexFinset_mem t, card_indexFinset t⟩

/-- The vertices of a triangle come in the order of the colours. -/
theorem vertex_triangleFace (t : Triangle N) (k : Fin 3) :
    (triangleFace t).vertex k = vertexIndex (k, t.vertex k) := by
  have h := Finset.orderEmbOfFin_unique (s := indexFinset t) (card_indexFinset t)
    (f := fun k => vertexIndex (k, t.vertex k)) (fun k => mem_indexFinset.2 rfl)
    fun i j hij => vertexIndex_lt hij
  exact (congrFun h k).symm

/-- Distinct triangles are distinct simplices, and there are no others. -/
theorem triangleFace_bijective [Fact (1 < N)] : Function.Bijective (triangleFace (N := N)) := by
  constructor
  · intro t t' h
    have hv : ∀ k, t.vertex k = t'.vertex k := fun k => by
      have := congrArg (fun s => s.vertex k) h
      rw [vertex_triangleFace, vertex_triangleFace] at this
      exact congrArg Prod.snd (vertexIndex.injective this)
    refine Triangle.ext_vertex (hv 0) (hv 1) ?_
    have hl : t.level = t'.level := by
      rw [← Triangle.sum_vertex, ← Triangle.sum_vertex, Finset.sum_congr rfl fun k _ => hv k]
    by_contra hne
    rcases t with ⟨q, a⟩
    rcases t' with ⟨q', b⟩
    cases a <;> cases b <;> simp [Triangle.level] at hl hne
  · rintro ⟨s, hs, hc⟩
    obtain ⟨-, t, ht⟩ := mem_indexComplex.1 hs
    exact ⟨t, Subtype.ext (Finset.eq_of_subset_of_card_le ht
      ((card_indexFinset t).trans hc.symm).le).symm⟩

/-- The edge of a triangle that is left when the vertex of the colour `k` is removed. -/
theorem erase_indexFinset (t : Triangle N) {i j k : Fin 3} (h : ∀ l, l = i ∨ l = j ∨ l = k)
    (hi : i ≠ k) (hj : j ≠ k) :
    (indexFinset t).erase (vertexIndex (k, t.vertex k)) =
      {vertexIndex (i, t.vertex i), vertexIndex (j, t.vertex j)} := by
  ext m
  obtain ⟨⟨l, a⟩, rfl⟩ := vertexIndex.surjective m
  rw [Finset.mem_erase, mem_indexFinset, Finset.mem_insert, Finset.mem_singleton,
    vertexIndex.injective.ne_iff, vertexIndex.injective.eq_iff, vertexIndex.injective.eq_iff]
  simp only [ne_eq, Prod.mk.injEq]
  rcases h l with rfl | rfl | rfl
  · simp only [hi, false_and, not_false_eq_true, true_and, eq_comm]
    exact ⟨Or.inl, fun h => h.elim id fun h => h.1 ▸ h.2⟩
  · simp only [hj, false_and, not_false_eq_true, true_and, eq_comm]
    exact ⟨Or.inr, fun h => h.elim (fun h => h.1 ▸ h.2) id⟩
  · simp [hi.symm, hj.symm, eq_comm]

/-- The incidence of the edges of a triangle with a set of vertices, with signs. -/
theorem sum_erase_indexFinset (t : Triangle N) (f : Finset (Fin (3 * N))) :
    ((∑ k : Fin 3, if (indexFinset t).erase (vertexIndex (k, t.vertex k)) = f then
        (-1) ^ (k : ℕ) * ((bif t.2 then -1 else 1 : ℤˣ) : ℤ) else 0 : ℤ) : ℚ) =
      triangleSign t * fromEdges (fun k a b =>
        if {vertexIndex (fstColour k, a), vertexIndex (sndColour k, b)} = f then 1 else 0) t := by
  have he : fromEdges (fun k a b =>
        if {vertexIndex (fstColour k, a), vertexIndex (sndColour k, b)} = f then 1 else 0) t =
      (if {vertexIndex (0, t.vertex 0), vertexIndex (1, t.vertex 1)} = f then 1 else 0) +
        (if {vertexIndex (1, t.vertex 1), vertexIndex (2, t.vertex 2)} = f then 1 else 0) -
          (if {vertexIndex (0, t.vertex 0), vertexIndex (2, t.vertex 2)} = f then 1 else 0) := rfl
  rw [he, triangleSign, Fin.sum_univ_three,
    erase_indexFinset t (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide),
    erase_indexFinset t (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide),
    erase_indexFinset t (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]
  cases t.2 <;> split_ifs <;> norm_num

variable [Fact (1 < N)]

/-- **The triangles of the surface** are the simplices of dimension two of the triangulation. -/
def triangleEquiv : Triangle N ≃ (triangulation N).Simplex 2 :=
  Equiv.ofBijective triangleFace triangleFace_bijective

/-- **The orientation of the Fermat surface**: the triangles whose numbers add up to zero are
positive in the order of the colours, the others negative. -/
def orientation (N : ℕ) [NeZero N] [Fact (1 < N)] : (triangulation N).Orientation 2 where
  sign s := bif (triangleEquiv.symm s).2 then -1 else 1
  boundary_eq_zero f _ := by
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp triangleEquiv]
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_sum, Int.cast_zero, ← signedSum_fromEdges fun k a b =>
      if {vertexIndex (fstColour k, a), vertexIndex (sndColour k, b)} = f then 1 else 0]
    refine Finset.sum_congr rfl fun t _ =>
      Eq.trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_)) (sum_erase_indexFinset t f)
    have hv : (triangleEquiv t).vertex k = vertexIndex (k, t.vertex k) := vertex_triangleFace t k
    rw [triangleEquiv.symm_apply_apply, hv]
    rfl

end Published3.Links.CyclicSurface
