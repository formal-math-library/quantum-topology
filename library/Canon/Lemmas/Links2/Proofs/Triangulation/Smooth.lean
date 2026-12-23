/-
Smooth triangulations and their cell structures: the notions of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Correspondence.Cells
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Links2.Proofs.Triangulation.Simplex
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.Simplex.Derivative
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells

/-!
# Smooth triangulations and their cell structures

The smooth triangulations of the proofs, `Canon.SmoothTriangulation`, are the official
triangulations of class `C¹` of a manifold without boundary, `TriangulationB.IsOfClass`.  The proofs
ask that the open cells of a CW structure be the open simplices of such a triangulation; the
official `SmoothEulerStructure.IsCanonical` asks that the closed cells be the closed simplices.  The
two conditions are equivalent.

## Main definitions

* `Published2.Links.SmoothTriangulation.equiv`: the two notions of a smooth triangulation.

## Main results

* `Published2.Links.SmoothTriangulation.isCellStructure_iff`: the two conditions on the cells.
-/

noncomputable section

open Set Metric Topology
open AbstractSimplicialComplex (closedFace)
open scoped Manifold

namespace Published2.Links.SmoothTriangulation

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] in
/-- On a closed simplex the extended map of the proofs is any extension of the triangulation. -/
private theorem eqOn_extend [Nonempty M] {T : TriangulationB M} {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) {g : (Fin T.numVertices → ℝ) → M}
    (hg : ∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
      g y = T.toHomeomorph y) :
    EqOn (Triangulation.equiv.symm T).extend g (closedFace s) := fun y hy =>
  ((Triangulation.equiv.symm T).extend_apply ⟨y, mem_biUnion hs hy⟩).trans
    (hg ⟨y, mem_biUnion hs hy⟩ hy).symm

/-- **The smooth triangulations of the proofs are the official triangulations of class `C¹`**, for
every manifold without boundary: both consist of the same complex and the same homeomorphism. -/
def equiv : Canon.SmoothTriangulation n M ≃ {T : TriangulationB M // T.IsOfClass (𝓡 n) 1} where
  toFun T := ⟨Triangulation.equiv T.toTriangulation, le_rfl, fun s hs => by
    have hM : Nonempty M := ⟨T.homeo ⟨_, mem_biUnion hs
      (Canon.simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces hs).1).1⟩⟩
    refine ⟨T.extend, fun y _ => T.extend_apply y, T.contMDiffOn s hs,
      fun y hy L hL v hv hv0 hLv => T.injective_mfderivWithin s hs y hy v hv0 hv ?_⟩
    have h1 := hL.2
    have h2 := hL.mdifferentiableWithinAt.hasMFDerivWithinAt.2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ] at h1 h2
    exact (Canon.hasFDerivWithinAt_closedSimplex_unique hy h2 h1 hv0 hv).trans hLv⟩
  invFun T :=
    { Triangulation.equiv.symm T.1 with
      contMDiffOn := fun {_} s hs => by
        obtain ⟨g, hg, hg1, -⟩ := T.2.2 s hs
        exact hg1.congr (eqOn_extend hs hg)
      injective_mfderivWithin := fun {_} s hs x hx w hw hw' h0 => by
        obtain ⟨g, hg, hg1, hinj⟩ := T.2.2 s hs
        have h := eqOn_extend hs hg
        exact hinj x hx _ ((((hg1 x hx).congr h (h hx)).mdifferentiableWithinAt
          one_ne_zero).hasMFDerivWithinAt.congr_of_eventuallyEq
            (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy => (h hy).symm) (h hx).symm)
          w hw' hw h0 }
  left_inv _ := rfl
  right_inv _ := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] in
/-- In a triangulated space the closed simplex of a face is the closure of the open one. -/
theorem closure_openSimplexImage (T : Canon.Triangulation M) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : closure (T.openSimplexImage s) = T.simplex s := by
  have hb := Canon.simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces hs).1
  rw [Canon.Triangulation.openSimplexImage, ← T.homeo.image_closure,
    IsInducing.subtypeVal.closure_eq_preimage_closure_image, Subtype.image_preimage_coe,
    inter_eq_right.2 (show Canon.openSimplex s ⊆ Canon.geometricRealization T.complex from
      fun x hx => mem_biUnion hs hx.1)]
  refine congrArg (fun A => T.homeo '' (Subtype.val ⁻¹' A)) ((closure_minimal (fun x hx => hx.1)
    (Canon.isClosed_closedSimplex s)).antisymm fun x hx => ?_)
  refine closure_mono ?_ (segment_subset_closure_openSegment (left_mem_segment ℝ x
    (Canon.simplexBarycentre s)))
  rintro _ ⟨a, c, ha, hc, hac, rfl⟩
  refine ⟨⟨convex_stdSimplex ℝ _ hx.1 hb.1.1 ha.le hc.le hac, fun v hv => ?_⟩, fun v hv => ?_⟩
  · simp [hx.2 v hv, hb.1.2 v hv]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hx.1.1 v)) (mul_pos hc (hb.2 v hv))

/-- **The CW structure of a smooth triangulation.**  For every smooth triangulation of a Hausdorff
manifold, a CW structure on the manifold is that of the triangulation in the sense of the proofs,
its open cells being the open simplices, exactly when the official conditions hold: every closed
`k`-cell is the closed simplex of a simplex with `k + 1` vertices, and every such simplex is a
closed `k`-cell. -/
theorem isCellStructure_iff [T2Space M] [CWComplex (univ : Set M)]
    (T : Canon.SmoothTriangulation n M) :
    T.IsCellStructure ↔
      (∀ k (i : RelCWComplex.cell (univ : Set M) k), ∃ s ∈ T.complex.faces,
        s.card = k.succ ∧ CWComplex.closedCell k i = T.simplex s) ∧
      ∀ s ∈ T.complex.faces, ∃ (k : ℕ) (i : RelCWComplex.cell (univ : Set M) k),
        s.card = k.succ ∧ CWComplex.closedCell k i = T.simplex s := by
  classical
  constructor
  · rintro ⟨cell, hcell⟩
    have h : ∀ a : Σ k, RelCWComplex.cell (univ : Set M) k,
        CWComplex.closedCell a.1 a.2 = T.simplex (cell a).1 := fun a => by
      rw [← RelCWComplex.closure_openCell_eq_closedCell, (hcell a).2,
        closure_openSimplexImage _ (cell a).2]
    refine ⟨fun k i => ⟨_, (cell ⟨k, i⟩).2, (hcell _).1, h ⟨k, i⟩⟩, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := cell.surjective ⟨s, hs⟩
    exact ⟨a.1, a.2, by rw [← Nat.add_one, ← (hcell a).1, ha], by rw [h, ha]⟩
  · rintro ⟨h₁, h₂⟩
    choose t ht htk hti using h₁
    have ho : ∀ k i, CWComplex.openCell k i = T.openSimplexImage (t k i) := fun k i =>
      TriangulationB.openCell_eq_of_closedCell (T := Triangulation.equiv T.toTriangulation)
        (fun k i => ⟨_, ht k i, htk k i, hti k i⟩) h₂ i (ht k i) (htk k i) (hti k i)
    refine ⟨Equiv.ofBijective (fun a => ⟨t a.1 a.2, ht a.1 a.2⟩) ⟨fun a b hab => ?_, fun s => ?_⟩,
      fun a => ⟨htk a.1 a.2, ho a.1 a.2⟩⟩
    · refine CWComplex.eq_of_not_disjoint_openCell fun hd => ?_
      rw [ho, ho, show t a.1 a.2 = t b.1 b.2 from congrArg Subtype.val hab, disjoint_self,
        bot_eq_empty, ← ho] at hd
      exact (RelCWComplex.openCell_nonempty _ _).ne_empty hd
    · obtain ⟨k, i, hk, hi⟩ := h₂ s.1 s.2
      exact ⟨⟨k, i⟩, Subtype.ext (TriangulationB.eq_of_simplex_eq
        (T := Triangulation.equiv T.toTriangulation) (ht k i) s.2 ((hti k i).symm.trans hi))⟩

end Published2.Links.SmoothTriangulation
