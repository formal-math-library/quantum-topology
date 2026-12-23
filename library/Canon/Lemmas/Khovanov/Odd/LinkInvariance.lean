/-
Odd Khovanov homology of diagrams of isotopic links.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Lemmas.Khovanov.Odd.ChainOfDiagrams
import Canon.Lemmas.Khovanov.Odd.AnticommutingHomology
import Canon.Lemmas.Khovanov.Odd.PointIndependence
import Canon.Lemmas.Khovanov.Odd.PointSteps

/-!
# Odd Khovanov homology of two diagrams of isotopic links

Two diagrams of isotopic links of the 3-sphere are joined by relabellings and oriented moves,
each of which keeps the homology in the point model; the complex of Ozsváth, Rasmussen and
Szabó for any anticommuting sign assignment is compared with the point model.

## Main results

* `KhovanovOdd.nonempty_homologyEquiv_of_isDiagramOfSphere`: odd Khovanov homology over any
  commutative ring does not depend on the diagram, the arrows or the signs.
-/

open scoped Manifold

namespace KhovanovOdd

open Diagram OddKhovanov

universe u

/-- **Odd Khovanov homology does not depend on the diagram**, over any commutative ring, for any
anticommuting signs. -/
theorem nonempty_homologyEquiv_of_isDiagramOfSphere (R : Type u) [CommRing R] {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : L.IsotopicB L') {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    (hD : D.IsDiagramOfSphere o L) (hD' : D'.IsDiagramOfSphere o' L')
    {a : Arrows D} {a' : Arrows D'} {ε : OddKhovanov.Edge D → ℤˣ}
    {ε' : OddKhovanov.Edge D' → ℤˣ} (hε : IsAnticommuting a ε) (hε' : IsAnticommuting a' ε')
    (i j : ℤ) :
    Nonempty (OddKhovanov.homology R D o a ε i j ≃ₗ[R]
      OddKhovanov.homology R D' o' a' ε' i j) := by
  have hchain : SamePointHomology R ⟨D, o⟩ ⟨D', o'⟩ :=
    samePointHomology_of_planarChain
      (fun E k hk => ⟨false, exists_isPointSign E k hk false⟩) (samePointHomology_self R)
      (fun X Y hs =>
        (isPointRelated_of_isPlanarStep (samePointHomology_self R) hs).samePointHomology R)
      (PD.IsDiagramOfSphere.planarChain_of_isotopic h hD hD')
  obtain ⟨k, η, hη, hk, e⟩ := exists_pointHomology_of_isAnticommuting R o a ε hε
  obtain ⟨k', η', hη', hk', e'⟩ := exists_pointHomology_of_isAnticommuting R o' a' ε' hε'
  obtain ⟨e₁⟩ := e i j
  obtain ⟨e₂⟩ := hchain k _ η hη k' _ η' hη' hk hk' i j
  obtain ⟨e₃⟩ := e' i j
  exact ⟨e₁.trans (e₂.trans e₃.symm)⟩

end KhovanovOdd
