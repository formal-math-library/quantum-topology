/-
Diagrams of annularly isotopic links have equivalent weighted cubes.
-/
import Canon.Lemmas.Khovanov.AnnularHitCode
import Canon.Lemmas.Khovanov.AnnularPlanarEquiv
import Canon.Lemmas.Khovanov.WeightedMoveHomology
import Canon.Lemmas.Knot.AnnularIsotopy
import Canon.Lemmas.Reidemeister.Weighted.Annular

/-!
# Invariance of the annular part of the weighted cube

Two annular diagrams of annularly isotopic oriented links give, through their Gauss data weighted
by the meetings with a ray, reductions of marked codes joined by weighted moves, and so weighted
cubes with equivalent annular homology.

## Main result

* `KhovanovB.planarEquiv_of_annularIsotopic`.
-/

open scoped Manifold
open Reidemeister

namespace KhovanovB

open Diagram WeightedCube

/-- **Diagrams of annularly isotopic links have equivalent weighted cubes**, with the shifts that
give the gradings `i`, `j` and `k` of the oriented links. -/
theorem planarEquiv_of_annularIsotopic {R : Type*} [CommRing R] {n : ℕ}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.AnnularIsotopic L') {A A' : AnnularPD} {o : A.toPD.Orientation}
    {o' : A'.toPD.Orientation} (hA : A.IsDiagramOf o L) (hA' : A'.IsDiagramOf o' L') :
    PlanarEquiv R A.toPD A.arcSign (heightShift A.toPD o) (degreeShift A.toPD o) A'.toPD
      A'.arcSign (heightShift A'.toPD o') (degreeShift A'.toPD o') := by
  obtain ⟨K, P, hLK, hP, hA⟩ := hA
  obtain ⟨K', P', hLK', hP', hA'⟩ := hA'
  obtain ⟨α, N, x, pt, h, hp, hx, hb, heq⟩ := hA.exists_hitCode hP
  obtain ⟨α', N', x', pt', h', hp', hx', hb', heq'⟩ := hA'.exists_hitCode hP'
  have hc := reducedChain_hitCode ((hLK.symm.trans hL).trans hLK') hP hP' hx hx' h h'
  exact WeightedCode.planarEquiv_of_homologyEquiv
    (hc.homologyEquiv hb)
    A'.abs_circleWeight_arcSign_le_one hb' (heq R) (heq' R)

end KhovanovB
