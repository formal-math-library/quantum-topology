/-
The link homology of the equivariant rank two Frobenius system is an invariant.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant.LinkHomology
import Canon.Lemmas.Khovanov.RankTwoHomologyPart
import Canon.Lemmas.Khovanov.RankTwoInvariance
import Canon.Lemmas.Khovanov.RankTwoSignIso
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Invariance of the equivariant link homology

The link homology of the equivariant Frobenius system is computed from a diagram and a sign
assignment of its cube.  It depends on neither: the signs of one diagram may be changed, and
diagrams of isotopic oriented links have isomorphic homology, linearly over `R_G` and with the
bidegrees.

## Main results

* `KhovanovB.EquivariantFrobeniusSystem.exists_linkHomologyEquiv_of_signs`
* `KhovanovB.EquivariantFrobeniusSystem.exists_linkHomologyEquiv_of_isotopic`
-/

open Diagram CategoryTheory AlgebraicTopology

namespace KhovanovB.EquivariantFrobeniusSystem

/-- **The signs do not matter.**  Two sign assignments of one diagram give isomorphic link homology,
linearly over `R_G` and with the bidegrees. -/
theorem exists_linkHomologyEquiv_of_signs {D : PD} (o : D.Orientation)
    {σ σ' : D.State → D.Crossing → ℤ} (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D σ')
    (i : ℤ) :
    ∃ E : linkHomology D o σ hσ i ≃ₗ[EquivariantPointRing] linkHomology D o σ' hσ' i,
      ∀ j, (linkHomologyPart D o σ hσ i j).map E.toLinearMap.toAddMonoidHom =
        linkHomologyPart D o σ' hσ' i j :=
  let ⟨e⟩ := RankTwo.nonempty_rankTwoGradedComplexIso_of_signs equivariantPointGrading
    h_mem t_mem o hσ hσ'
  RankTwo.exists_homologyEquiv_map_part equivariantPointGrading _ _ (.ofIso e) i

open scoped Manifold in
attribute [local instance 2000] chartedSpaceSelf in
/-- **The diagram does not matter.**  Diagrams of isotopic oriented links, with any sign
assignments, have isomorphic link homology, linearly over `R_G` and with the bidegrees. -/
theorem exists_linkHomologyEquiv_of_isotopic {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsotopicB L') {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOf o L) (hD' : D'.IsDiagramOf o' L')
    {σ : D.State → D.Crossing → ℤ} {σ' : D'.State → D'.Crossing → ℤ} (hσ : IsSignAssignment D σ)
    (hσ' : IsSignAssignment D' σ') (i : ℤ) :
    ∃ E : linkHomology D o σ hσ i ≃ₗ[EquivariantPointRing] linkHomology D' o' σ' hσ' i,
      ∀ j, (linkHomologyPart D o σ hσ i j).map E.toLinearMap.toAddMonoidHom =
        linkHomologyPart D' o' σ' hσ' i j := by
  obtain ⟨P, hP, K, hK, hPK⟩ := hD'
  obtain ⟨q⟩ := RankTwo.nonempty_homotopyEquiv_of_planarChain (𝒜 := equivariantPointGrading)
    h_mem t_mem hσ hσ' (hD.planarChain ⟨P, hP, K, hL.trans hK, hPK⟩)
  exact RankTwo.exists_homologyEquiv_map_part equivariantPointGrading _ _ q i

end KhovanovB.EquivariantFrobeniusSystem
