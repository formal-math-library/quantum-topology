import Canon.KnotResurgence.GluingRows
import Canon.Lemmas.FurtherTheory.KnotResurgence.QuadType.Renumber

/-!
# All quad types of a triangulation

The definition of the matrices of an ideal triangulation reads the quad type of each tetrahedron off
the numbering of its vertices.  Here the quad types are chosen freely, tetrahedron by tetrahedron.

## Main results

* `TuraevViro.isAttachedToTriangulation_iff`
-/

open Finset TuraevViro.GluedTetrahedra FurtherTheory.QuadType
open TuraevViro.GluedTetrahedra.FigureEightQuads (shift shift_spec)

namespace TuraevViro

/-- **The matrices of an ideal triangulation, for every choice of quad types.**  Matrices are
attached to a triangulation exactly if they are read off a one-cusped oriented ideal triangulation
`T` with a peripheral simple closed curve `L`, an edge `e i₀` left out and any quad types `k`: in
the tetrahedron `j` the parameters `Z`, `Z'`, `Z''` belong to the pairs of opposite edges `k j`,
`k j + 1`, `k j + 2`. -/
theorem isAttachedToTriangulation_iff {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℤ} {ν : ι → ℤ} :
    IsAttachedToTriangulation A B ν ↔
      ∃ (M : Type) (_ : TopologicalSpace M) (T : GluedTetrahedra M) (tet : ι ≃ T.Tet)
        (L : T.CuspLoop) (k : ι → Fin 3) (e : ι ≃ T.Edge) (i₀ : ι),
        T.IsOneCusped ∧ L.IsPeripheralCurve ∧
        (∀ i, i ≠ i₀ →
          (∀ j, A i j =
              (T.edgeCount (e i) (tet j) (k j) : ℤ) - T.edgeCount (e i) (tet j) (k j + 1) ∧
            B i j =
              (T.edgeCount (e i) (tet j) (k j + 2) : ℤ) - T.edgeCount (e i) (tet j) (k j + 1)) ∧
          ν i = 2 - ∑ j, (T.edgeCount (e i) (tet j) (k j + 1) : ℤ)) ∧
        (∀ j, A i₀ j = L.cornerCount (tet j) (k j) - L.cornerCount (tet j) (k j + 1) ∧
          B i₀ j = L.cornerCount (tet j) (k j + 2) - L.cornerCount (tet j) (k j + 1)) ∧
        ν i₀ = -∑ j, L.cornerCount (tet j) (k j + 1) := by
  constructor
  · rintro ⟨M, _, T, tet, L, hT, hL, e, i₀, h⟩
    refine ⟨M, _, T, tet, L, 0, e, i₀, hT, hL, fun i hi => ?_, ?_⟩
    · simpa [tet.sum_comp fun t => (T.edgeCount (e i) t 1 : ℤ)] using (h i).1 hi
    · simpa [tet.sum_comp fun t => L.cornerCount t 1] using (h i₀).2 rfl
  · rintro ⟨M, _, T, tet, L, k, e, i₀, hT, hL, h, h'⟩
    refine ⟨M, _, T.relabel 1 fun t => shift (k (tet.symm t)), tet, L.relabel 1 _,
      hT.relabel (e := 1) fun _ => (shift_spec _).1,
      isPeripheralCurve_relabel (fun _ => (shift_spec _).1) hL, e.trans (T.relabelEdge 1 _), i₀,
      fun i => ⟨fun hi => ?_, ?_⟩⟩
    · have hs : ∑ t, (T.edgeCount (e i) t (k (tet.symm t) + 1) : ℤ) =
          ∑ j, (T.edgeCount (e i) (tet j) (k j + 1) : ℤ) :=
        (tet.sum_comp _).symm.trans (by simp)
      simpa [edgeCount_turn, add_comm (2 : Fin 3), add_comm (1 : Fin 3) (k _), hs] using h i hi
    · rintro rfl
      have hs : ∑ t, L.cornerCount t (k (tet.symm t) + 1) =
          ∑ j, L.cornerCount (tet j) (k j + 1) :=
        (tet.sum_comp _).symm.trans (by simp)
      simpa [cornerCount_turn, add_comm (2 : Fin 3), add_comm (1 : Fin 3) (k _), hs] using h'

end TuraevViro
