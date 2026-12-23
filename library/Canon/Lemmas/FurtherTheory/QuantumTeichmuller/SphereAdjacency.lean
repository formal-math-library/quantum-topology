import Canon.Lemmas.FareySet.AdjacencyKernel
import Canon.Lemmas.FareySet.PuncturedTorus

/-!
# Triangulations of the sphere with three punctures

A triangulation of the sphere with three punctures has as many edges as punctures, so that its
adjacency matrix is zero.

## Main results

* `FareySet.Modular.sphere_adjacency_eq_zero`: the adjacency matrix.
-/

namespace FareySet.Modular

open IdealTriangulation

/-- The adjacency matrix of a triangulation of the sphere with three punctures is zero. -/
theorem sphere_adjacency_eq_zero (T : ModelTriangulation sanov Cusp (Fin 3)) (i j : Fin 3) :
    T.adjacency i j = 0 := by
  have := T.isFareyAction
  let c : Fin 3 → Cusp := ![infty, ofRat 0, ofRat 1]
  have hkind : ∀ j, kind (vec (c j)) = j := by
    intro j
    fin_cases j <;> simp [c, vec_infty, vec_ofRat, kind]
  have hc : ∀ d : Cusp, ∃! j, d ∈ MulAction.orbit sanov (c j) := fun d => by
    refine ⟨kind (vec d), MulAction.mem_orbit_iff.2 ((exists_smul_eq_iff _ _).2 (hkind _)),
      fun j hj => ?_⟩
    have := (exists_smul_eq_iff _ _).1 (MulAction.mem_orbit_iff.1 hj)
    rwa [hkind] at this
  have h := rank_adjacency_add_card (T := T) (K := ℚ)
    (fun i _ _ h => exists_sbtw_of_ne (T.isEdge_of_label_eq_some h).ne) hc
  rw [Nat.add_eq_right, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
  simpa using h1

end FareySet.Modular
