/-
A graph in a triangulated bordism is moved off the edges.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.OffCurves
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation

/-!
# A graph moved off the edges of a triangulation

The vertices and edges of a `C¹` triangulation are covered by finitely many curves of class `C¹`.
So a graph in a triangulated bordism whose marked points lie inside triangles is carried off all
edges and vertices by an equivalence of the bordism with itself.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_edge_curves`: the curves.
* `FurtherTheorems.GeneralisedOrbifolds.apply_triangleLine_zero`: the barycentre of a triangle of a
  triangulated part.
* `FurtherTheorems.GeneralisedOrbifolds.exists_bordismEquiv_off_edges`.
-/

open BordismB CategoryTheory DefectTQFT DGGPR EulerVect Function MonoidalCategory Set
open AbstractSimplicialComplex
open scoped ContDiff Manifold

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

section Edges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M}

/-- The point of the edge from the vertex `i` to the vertex `j` at the parameter `u`. -/
private def edgePoint (i j : Fin T.numVertices) (u : ℝ) : Fin T.numVertices → ℝ :=
  Pi.single i (1 - u) + Pi.single j u

private theorem edgePoint_mem {i j : Fin T.numVertices} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    edgePoint i j u ∈ closedFace ({i, j} : Finset (Fin T.numVertices)) := by
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · simp only [edgePoint, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith [hu.1, hu.2]
  · simp [edgePoint, Finset.sum_add_distrib]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [edgePoint, hv.1, hv.2]

/-- **The vertices and edges** of a `C¹` triangulation are covered by finitely many curves of
class `C¹`. -/
theorem exists_edge_curves (hT : T.IsOfClass I 1) :
    ∃ c : {p : Fin T.numVertices × Fin T.numVertices // {p.1, p.2} ∈ T.faces} → ℝ → M,
      (∀ p, ContMDiffOn 𝓘(ℝ, ℝ) I 1 (c p) (Ioo 0 1)) ∧
      {x | (carrier T x).card ≤ 2} ⊆ ⋃ p, c p '' Ioo 0 1 := by
  choose g hg hgc _ using fun p : {p : Fin T.numVertices × Fin T.numVertices //
    {p.1, p.2} ∈ T.faces} => hT.2 _ p.2
  refine ⟨fun p u => g p (edgePoint p.1.1 p.1.2 u), fun p => ?_, fun x hx => ?_⟩
  · refine (hgc p).comp (ContDiff.contMDiff ?_).contMDiffOn fun u hu =>
      edgePoint_mem (Ioo_subset_Icc_self hu)
    refine contDiff_pi.2 fun v => ?_
    simp only [edgePoint, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop
  · have key : ∀ i j, carrier T x = {i, j} → ∀ u ∈ Ioo (0 : ℝ) 1, coords T x = edgePoint i j u →
        x ∈ ⋃ p, (fun u => g p (edgePoint p.1.1 p.1.2 u)) '' Ioo 0 1 := fun i j h u hu he => by
      refine mem_iUnion.2 ⟨⟨(i, j), h ▸ carrier_mem_faces x⟩, u, hu, ?_⟩
      show g _ (edgePoint i j u) = x
      rw [← he]
      exact (hg _ (T.toHomeomorph.symm x) (carrier_subset_iff.1 h.le)).trans
        (T.toHomeomorph.apply_symm_apply x)
    have hsum : ∑ v ∈ carrier T x, coords T x v = 1 := by
      rw [← (coords_mem_stdSimplex x).2]
      exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
        simpa [mem_carrier] using hv
    have h0 : ∀ v ∉ carrier T x, coords T x v = 0 := fun v hv => by simpa [mem_carrier] using hv
    have hcard : (carrier T x).card = 1 ∨ (carrier T x).card = 2 := by
      have h1 := (carrier_nonempty (T := T) x).card_pos
      have h2 : (carrier T x).card ≤ 2 := hx
      omega
    rcases hcard with h | h
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
      refine key i i (by rw [hi, Finset.pair_eq_singleton]) (1 / 2) (by norm_num) ?_
      rw [hi, Finset.sum_singleton] at hsum
      funext v
      by_cases hv : v = i
      · subst hv
        norm_num [edgePoint, hsum]
      · rw [h0 v (by simpa [hi] using hv)]
        simp [edgePoint, hv]
    · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.1 h
      rw [he, Finset.sum_pair hij] at hsum
      have hpos : ∀ v ∈ ({i, j} : Finset _), 0 < coords T x v := fun v hv =>
        mem_carrier_iff_pos.1 (he ▸ hv)
      have hi := hpos i (by simp)
      have hj := hpos j (by simp)
      refine key i j he (coords T x j) ⟨hj, by linarith⟩ (funext fun v => ?_)
      by_cases hvi : v = i
      · subst hvi
        simp [edgePoint, hij, ← hsum]
      · by_cases hvj : v = j
        · subst hvj
          simp [edgePoint, hvi]
        · rw [h0 v (by simpa [he] using ⟨hvi, hvj⟩)]
          simp [edgePoint, hvi, hvj]

end Edges

section End

/-- The barycentre of a triangle has three coordinates `1 / 3`. -/
theorem coords_triangleLine_zero {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (s : T.Simplex 2) :
    coords T (triangleLine s 0) = fun v => if v ∈ s.1 then 1 / 3 else 0 := by
  obtain ⟨x, hx, he⟩ : ∃ x : stdSimplex ℝ (Fin 3), (∀ j, x.1 j = 1 / 3) ∧
      coords T (triangleLine s 0) = stdSimplex.map s.vertex x :=
    ⟨_, fun j => by fin_cases j <;> norm_num, coords_toHomeomorph _⟩
  rw [he]
  funext v
  split_ifs with hv
  · obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using hv
    rw [map_vertex_apply, hx]
  · exact map_vertex_apply_of_notMem s x hv

/-- The barycentre of a triangle is carried by the triangle. -/
theorem card_carrier_triangleLine_zero {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (s : T.Simplex 2) : (carrier T (triangleLine s 0)).card = 3 := by
  have h : carrier T (triangleLine s 0) = s.1 := by
    ext v
    rw [mem_carrier, coords_triangleLine_zero]
    by_cases hv : v ∈ s.1 <;> simp [hv]
  rw [h, s.2.2]

/-- A triangulated part of a triangulated space, with the same coordinates: the barycentre of a
triangle of the part is that of its image. -/
theorem apply_triangleLine_zero {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {S : TriangulationB A} {T : TriangulationB X} {f : Fin S.numVertices → Fin T.numVertices}
    (hf : Function.Injective f) (hmem : ∀ s ∈ S.faces, s.image f ∈ T.faces) {j : A → X}
    (hj : ∀ (z : S.complex.stdRealization) (x : T.complex.stdRealization),
      (∀ v, (x : Fin T.numVertices → ℝ) (f v) = (z : Fin S.numVertices → ℝ) v) →
        T.toHomeomorph x = j (S.toHomeomorph z)) (s : S.Simplex 2) :
    ∃ s' : T.Simplex 2, j (triangleLine s 0) = triangleLine s' 0 := by
  let s' : T.Simplex 2 := ⟨s.1.image f, hmem _ s.2.1, by
    rw [Finset.card_image_of_injective _ hf, s.2.2]⟩
  refine ⟨s', ?_⟩
  have h := hj (S.toHomeomorph.symm (triangleLine s 0)) (T.toHomeomorph.symm (triangleLine s' 0))
    fun v => by
      have h1 := congrFun (coords_triangleLine_zero s') (f v)
      have h2 := congrFun (coords_triangleLine_zero s) v
      refine h1.trans (Eq.trans ?_ h2.symm)
      simp only [s', hf.mem_finset_image]
  rw [T.toHomeomorph.apply_symm_apply, S.toHomeomorph.apply_symm_apply] at h
  exact h.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- **A graph is moved off the edges.**  A graph in a triangulated bordism whose marked points are
barycentres of triangles is carried by an equivalence of the bordism with itself to one off all
edges and vertices. -/
theorem exists_bordismEquiv_off_edges (t : BordismTriangulation W τ τ')
    (G : CobordismGraph (S := S) (S' := S') W)
    (hin : ∀ p ∈ S.marks, ∃ s, p.pt = triangleLine (T := τ.toTriangulation) s 0)
    (hout : ∀ p ∈ S'.marks, ∃ s, p.pt = triangleLine (T := τ'.toTriangulation) s 0) :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier) (hψ : CGP.IsBordismEquiv W W ψ),
      ∀ x ∈ (G.map ψ hψ).support, 3 ≤ (carrier t.toTriangulation x).card ∧
        ((𝓡∂ (2 + 1)).IsBoundaryPoint x → ∃ s, x = triangleLine (T := t.toTriangulation) s 0) := by
  have hi : ∀ p ∈ S.marks, ∃ s, W.inEnd p.pt = triangleLine (T := t.toTriangulation) s 0 :=
    fun p hp => by
      obtain ⟨s, hs⟩ := hin p hp
      rw [hs]
      exact apply_triangleLine_zero t.strictMono_inVertex.injective t.inVertex_mem
        (fun z x h => t.inVertex_apply z x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) s
  have ho : ∀ p ∈ S'.marks, ∃ s, W.outEnd p.pt = triangleLine (T := t.toTriangulation) s 0 :=
    fun p hp => by
      obtain ⟨s, hs⟩ := hout p hp
      rw [hs]
      exact apply_triangleLine_zero t.strictMono_outVertex.injective t.outVertex_mem
        (fun z x h => t.outVertex_apply z x _ (Manifold.halfLineCoord_mk_of_nonneg le_rfl) h) s
  obtain ⟨c, hc, hcov⟩ := exists_edge_curves t.isOfClass
  obtain ⟨ψ, hψ, hdis⟩ := exists_bordismEquiv_disjoint G
    (Γ := {x | (carrier t.toTriangulation x).card ≤ 2})
    (isClosed_setOf_carrier_mem (P := {s | s.card ≤ 2}) fun s hs r hr _ =>
      (Finset.card_le_card hr).trans hs)
    (fun p hp h => by
      obtain ⟨s, hs⟩ := hi p hp
      rw [mem_ofPred_eq, hs, card_carrier_triangleLine_zero] at h
      omega)
    (fun p hp h => by
      obtain ⟨s, hs⟩ := ho p hp
      rw [mem_ofPred_eq, hs, card_carrier_triangleLine_zero] at h
      omega)
    (fun _ => isOpen_Ioo) hc hcov
  refine ⟨ψ, hψ, fun x hx => ⟨?_, fun hb => ?_⟩⟩
  · rw [G.support_map ψ hψ] at hx
    have := disjoint_left.1 hdis hx
    rw [mem_ofPred_eq] at this
    omega
  · obtain ⟨y | y, rfl⟩ : x ∈ range W.boundaryMap := W.range_boundaryMap ▸ hb
    · obtain ⟨p, hp, rfl⟩ := ((G.map ψ hψ).inEnd_mem_support_iff y).1 hx
      exact hi p hp
    · obtain ⟨p, hp, rfl⟩ := ((G.map ψ hψ).outEnd_mem_support_iff y).1 hx
      exact ho p hp

end End

end FurtherTheorems.GeneralisedOrbifolds

end
