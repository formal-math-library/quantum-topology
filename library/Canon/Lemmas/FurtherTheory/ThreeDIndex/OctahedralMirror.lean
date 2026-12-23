/-
The two octahedra with the mirrored hyperbolic structure.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.OctahedralFlat

/-!
# The mirror image

For the mirror image of the hyperbolic structure of two regular ideal octahedra all lifts of the
eight tetrahedra are negative, so no cell is triangulated and the triangulation is not subordinate,
although it is oriented and ideal and its lifts have ideal vertices.

## Main results

* `FurtherTheory.OctahedralFlat.exists_not_isSubordinate_mirror`.
-/

noncomputable section

open Set Matrix
open scoped Manifold OnePoint
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory.OctahedralFlat

open OctahedralKnot

/-- The determinant of four null vectors of the future is a positive multiple of the volume
determinant of their points in the Klein model. -/
theorem det_klein_mul_prod {p : Fin 4 → Fin 4 → ℝ}
    (h : ∀ a, minkowskiPairing (p a) (p a) = 0) (h0 : ∀ a, 0 < p a 0) :
    (Matrix.of fun (i j : Fin 3) =>
      kleinPoint (idealPoint (p i.succ)) j - kleinPoint (idealPoint (p 0)) j).det *
        ∏ a, p a 0 = (Matrix.of p).det := by
  have := (h0 0).ne'
  have := (h0 1).ne'
  have := (h0 2).ne'
  have := (h0 3).ne'
  simp only [kleinPoint_idealPoint (h _) (h0 _), Matrix.det_fin_three,
    Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Fin.prod_univ_four]
  simp [Fin.succAbove]
  field_simp
  ring

/-- **The mirror image is not subordinate**: all lifts are negative. -/
theorem exists_not_isSubordinate_mirror :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True))
      (S : CompleteStructure
        ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))),
      S.volume < ⊤ ∧ triangulation.IsOrientedIdeal ∧
      (∀ L : triangulation.Lift S, ∃ w, L.HasIdealVertices w ∧ ¬IsPositiveTetrahedron w) ∧
      ¬triangulation.IsSubordinate S := by
  obtain ⟨F, S₀, G, hvol, hD, hp⟩ := exists_development
  obtain ⟨_, hint⟩ := exists_chartedSpace isOrientedIdeal.1 hD isOrientedIdeal
    (triangulation.cuspAt (false, 0) 0)
  let S := S₀.transport (Homeomorph.setCongr hint)
  have hneg : ∀ L : triangulation.Lift S, ∃ w,
      L.HasIdealVertices w ∧ ¬IsPositiveTetrahedron w := fun L => by
    obtain ⟨g, hg, -⟩ := existsUnique_deckMap (F := F) hD.isPlacement (fun p => rfl) L
    refine ⟨fun a => idealPoint (placed F G g L.tet a), hasIdealVertices_of_deckMap hg,
      fun hw => ?_⟩
    rw [IsPositiveTetrahedron] at hw
    have h := mul_pos hw (Finset.prod_pos (s := Finset.univ) fun a _ =>
      IsOctahedralPlacement.placed_zero_pos (F := F) (G := G) g L.tet a)
    rw [det_klein_mul_prod (fun a => IsOctahedralPlacement.placed_null g L.tet a)
      (fun a => IsOctahedralPlacement.placed_zero_pos g L.tet a)] at h
    have h1 := (det_linearOf_pos_iff g).2 (hD.group_le hg.1)
    have h2 := (det_linearOf_pos_iff (G L.tet)).2 (hD.mem L.tet)
    rw [show (fun a => placed F G g L.tet a) =
      fun a => (linearOf g ∘ₗ linearOf (G L.tet)) (F.vec L.tet a) from rfl, det_of_map,
      LinearMap.det_comp] at h
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_pos h1 h2).le (F.det_vec_neg L.tet).le).not_gt h
  refine ⟨inferInstance, S, hvol, isOrientedIdeal, hneg, ?_⟩
  rintro ⟨-, k, g, v, -, hv, hfill⟩
  have hno : ∀ K : triangulation.Lift S, ¬IsPositiveTetrahedron (v K) := fun K => by
    obtain ⟨w, hw, hnp⟩ := hneg K
    rwa [idealVertices_unique K (hv K) hw]
  obtain ⟨L, -⟩ := exists_isDeckMap (F := F) (S := S) hD.isPlacement (fun p => rfl) S.Γ.one_mem
    ((false, 0) : Bool × Fin 4)
  rcases hfill.2.2 L with ⟨P, -, -, hp⟩ | ⟨P, -, P', -, -, h3, l, hl, -⟩
  · exact hno L hp
  · have hX := isPolygonTriangulation_first hl
    have hU := hX.2.2.2.1
    rw [show sidesAlong v P P' = ∅ from eq_empty_iff_forall_notMem.2 fun s hs => hno _ hs.1.2,
      biUnion_empty, eq_comm, convexHull_eq_empty, image_eq_empty] at hU
    rw [hU, ncard_empty] at h3
    omega

end FurtherTheory.OctahedralFlat

end
