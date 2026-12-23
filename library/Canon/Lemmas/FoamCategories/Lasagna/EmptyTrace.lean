/-
Foams without triangles.
-/
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam

/-!
# Foams without triangles

A foam without triangles runs from a web without segments to itself, and its map is the identity.

* `FoamCat.exists_foam_of_isEmpty`: a web without segments has such a foam.
* `FoamCat.foamMap_eq_id_of_numTriangles_eq_zero`: the map of such a foam.
-/

open GlFoam GlFoam.StateSpace

namespace FoamCat

set_option maxSynthPendingDepth 3

/-- A foam without points has no triangles. -/
theorem numTriangles_eq_zero_of_support {Γ Γ' : PlaneWeb} {W : FoamBetween Γ Γ'}
    (h : foamSupport W = ∅) : W.numTriangles = 0 := by
  by_contra hn
  have : W.vertex ⟨0, Nat.pos_of_ne_zero hn⟩ 0 ∈ foamSupport W :=
    Set.mem_iUnion.2 ⟨_, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  simp [h] at this

/-- A web without segments has a foam without triangles to itself. -/
theorem exists_foam_of_isEmpty (Γ : PlaneWeb) [IsEmpty (Fin Γ.numEdges)] :
    ∃ W : FoamBetween Γ Γ, W.numTriangles = 0 := by
  obtain ⟨W, ⟨-, hs⟩, -⟩ := exists_traceFoam_refl Γ
  refine ⟨W, numTriangles_eq_zero_of_support ?_⟩
  rw [hs, webSupport, Set.iUnion_of_empty]
  simp

/-- The map of a foam without triangles is the identity. -/
theorem foamMap_eq_id_of_numTriangles_eq_zero (N : ℕ) (k : Type) [CommRing k] {Γ : PlaneWeb}
    (W : FoamBetween Γ Γ) (hW : W.numTriangles = 0) : foamMap N k W = LinearMap.id := by
  obtain ⟨W', ⟨-, hs⟩, hid⟩ := exists_traceFoam_refl Γ
  obtain ⟨ε, -, fan, -⟩ := W.lower_collar
  have : IsEmpty (Fin Γ.numEdges) :=
    ⟨fun e => absurd (fan (e, 0)).isLt (by omega)⟩
  have h0 : W'.numTriangles = 0 := numTriangles_eq_zero_of_support (by
    rw [hs, webSupport, Set.iUnion_of_empty]
    simp)
  rw [Witness.eq_of_numTriangles_eq_zero W W' hW h0]
  exact hid N k

end FoamCat
