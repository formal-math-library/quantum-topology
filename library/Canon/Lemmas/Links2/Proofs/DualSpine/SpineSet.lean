import Canon.Lemmas.Links2.DualSpine.Butterfly
import Canon.Lemmas.Topology.TetrahedralGluing.SpineSet

/-!
# The dual spine in the glued space

The proofs on gluings of tetrahedra describe the butterfly of a tetrahedron by barycentric
coordinates, as the set of points whose largest coordinate is attained twice
(`TetrahedralGluing.IsSpinePoint`), and the dual spine `TetrahedralGluing.spineSet` as the union of
these sets.  They agree with the official butterfly and the official dual spine.

## Main results

* `Published2.Links.DualSpine.butterfly_eq`: the butterfly of every tetrahedron.
* `Published2.Links.DualSpine.spineSet_eq_dualSpine`: the dual spine of every gluing.
-/

namespace Published2.Links.DualSpine

open Published2.DualSpine

/-- In barycentric coordinates the official butterfly consists of the points of the tetrahedron that
the proofs take. -/
theorem mem_butterfly_iff (y : stdSimplex ℝ (Fin 4)) :
    (y : Fin 4 → ℝ) ∈ butterfly (fun i => (Pi.single i 1 : Fin 4 → ℝ)) ↔
      TetrahedralGluing.IsSpinePoint y :=
  (mem_butterfly_single_iff _).trans (and_iff_right y.2)

/-- The official butterfly of the tetrahedron with corners `v 0, …, v 3`, in any real vector space,
consists of the points whose barycentric coordinates satisfy the condition of the proofs. -/
theorem butterfly_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 4 → E) :
    butterfly v =
      (fun y : Fin 4 → ℝ => ∑ i, y i • v i) ''
        {y | y ∈ stdSimplex ℝ (Fin 4) ∧ TetrahedralGluing.IsSpinePoint y} := by
  have hv : (Fintype.linearCombination ℝ v).toAffineMap ∘ (fun i => (Pi.single i 1 : Fin 4 → ℝ)) =
      v := funext fun i => by simp
  have h := image_butterfly (Fintype.linearCombination ℝ v).toAffineMap fun i => Pi.single i 1
  rw [hv] at h
  rw [← h]
  exact congrArg _ (Set.ext mem_butterfly_single_iff)

/-- For every gluing of tetrahedra the dual spine of the proofs is the official one. -/
theorem spineSet_eq_dualSpine {τ : Type*} (G : TetrahedralGluing τ) :
    G.spineSet = dualSpine G := by
  unfold TetrahedralGluing.spineSet dualSpine
  simp only [mem_butterfly_iff]

end Published2.Links.DualSpine
