/-
The free faces of the system of a triangulation.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.EndRim
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedCells
import Canon.Lemmas.Triangulation.CellBarycentre

/-!
# The free faces of the system of a triangulation

## Main results

* `FieldTheoryResults.Orbifold.freeFaces_ofTriangulation`: they are the triangles on the boundary.
* `FieldTheoryResults.Orbifold.endFaces_of_empty`: the triangles of the end of a bordism from the empty
  surface.
-/

open Function Set AlgebraicTopology
open DefectTQFT DefectTQFT.TetraSystem
open scoped Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T : TriangulationB M}

/-- **The free faces of the system of a triangulation** are its triangles on the boundary. -/
theorem freeFaces_ofTriangulation (ε : T.Simplex 3 → ℤˣ)
    (hε : singularChainBoundary M 3 (T.signedChain ε) ∈
      singularChainsIn M ((𝓡∂ 3).boundary M) 2) :
    freeFaces (TetraSystem.ofTriangulation T ε hε) = (fun t : T.Simplex 2 => ⇑t.toSingular) ''
      {t | t.toSingular stdSimplex.barycenter ∈ (𝓡∂ 3).boundary M} := by
  classical
  let e := Fintype.equivFin (T.Simplex 3)
  have hmap (s : T.Simplex 3) (j : Fin 4) :
      faceMapping (TetraSystem.ofTriangulation T ε hε) (e s, j) = (s.face j).toSingular := by
    funext q
    show (e.symm (e s)).toSingular (stdSimplex.map j.succAbove q) = _
    rw [e.symm_apply_apply]
    refine congrArg T.toHomeomorph (Subtype.ext ?_)
    show (stdSimplex.map s.vertex (stdSimplex.map j.succAbove q) : Fin T.numVertices → ℝ) = _
    rw [stdSimplex.map_comp_apply]
    exact congrArg (fun f => (stdSimplex.map f q : Fin T.numVertices → ℝ))
      (funext fun i => (s.vertex_face j i).symm)
  have hnone (s : T.Simplex 3) (j : Fin 4) :
      (TetraSystem.ofTriangulation T ε hε).mate (e s, j) = none ↔
        (s.face j).toSingular stdSimplex.barycenter ∈ (𝓡∂ 3).boundary M := by
    rw [TriangulationB.Simplex.toSingular_barycenter, ← partner_eq_none_iff T (s, j)]
    show (partner T (e.symm (e s), j)).map _ = none ↔ _
    rw [e.symm_apply_apply, Option.map_eq_none_iff]
  ext f
  constructor
  · rintro ⟨⟨t, j⟩, ht, rfl⟩
    obtain ⟨s, rfl⟩ := e.surjective t
    exact ⟨s.face j, (hnone s j).1 ht, (hmap s j).symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨q, hq, htq, hq4⟩ := T.exists_tetrahedron_superset t.2.1
    obtain ⟨j, rfl⟩ := TriangulationB.Simplex.exists_face_eq
      (s := (⟨q, hq, hq4⟩ : T.Simplex 3)) (t := t) htq
    exact ⟨(e ⟨q, hq, hq4⟩, j), (hnone _ j).2 ht, hmap _ j⟩

/-- The triangles of the end of a bordism from the empty surface. -/
theorem endFaces_of_empty {Y : BordismB.ClosedOrientedManifold 2}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 2) Y) (τ₀ : OrderedTriangulation _)
    (τ : OrderedTriangulation Y) :
    endFaces W τ₀ τ = range fun r : τ.toTriangulation.Simplex 2 => W.outEnd ∘ r.toSingular :=
  union_eq_right.2 (by rintro _ ⟨r, rfl⟩; exact isEmptyElim (r.toSingular stdSimplex.barycenter))

/-- The triangles of the end of a bordism to the empty surface. -/
theorem endFaces_to_empty {Y : BordismB.ClosedOrientedManifold 2}
    (W : BordismB Y (BordismB.ClosedOrientedManifold.empty 2)) (τ : OrderedTriangulation Y)
    (τ₀ : OrderedTriangulation _) :
    endFaces W τ τ₀ = range fun r : τ.toTriangulation.Simplex 2 => W.inEnd ∘ r.toSingular :=
  union_eq_left.2 (by rintro _ ⟨r, rfl⟩; exact isEmptyElim (r.toSingular stdSimplex.barycenter))

end FieldTheoryResults.Orbifold
