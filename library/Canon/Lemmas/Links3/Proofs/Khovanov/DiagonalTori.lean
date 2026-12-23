import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Lemmas.Khovanov.SpringerFibre.Homeo
import Canon.Lemmas.Khovanov.SpringerFibre.LineSphere
import Canon.Published3.Khovanov.MatchingDiagonal

/-!
# Khovanov's space with lines of `ℂ²` for points of the sphere

The proofs on the `(n, n)` Springer fibre build Khovanov's space `S̃` from the sphere of the lines
of `ℂ²`. The homeomorphism of this sphere with the unit sphere of `ℝ³`, applied to each of the
`2 n` points, carries their space to the official one.

## Main results

* `Published3.Links.exists_homeomorph_diagonalTori`: the homeomorphism of the two spaces.
-/

namespace Published3.Links

open Khovanov.SpringerFibre KhovanovArc

/-- **Khovanov's space**, made with the lines of `ℂ²`, is homeomorphic to the official one, made
with the unit sphere of `ℝ³`, by the homeomorphism of the two spheres in each of the `2 n`
places. -/
theorem exists_homeomorph_diagonalTori (n : ℕ) :
    ∃ h : DiagonalTori n ≃ₜ sphereDiagonals n,
      ∀ x i, (h x).1 i = lineHomeomorphSphere (x.1 i) := by
  refine ⟨(Homeomorph.piCongrRight fun _ => lineHomeomorphSphere).subtype fun x => ?_,
    fun _ _ => rfl⟩
  rw [← Matching.equivCrossingless.exists_congr_right]
  simp only [sphereDiagonals, matchingDiagonals, matchingDiagonal, Set.mem_univ, Set.iUnion_true,
    Set.mem_iUnion]
  exact exists_congr fun a => forall_congr' fun i => lineHomeomorphSphere.injective.eq_iff.symm

end Published3.Links
