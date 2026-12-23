/-
The total Khovanov homology of a code without crossings between components.
-/
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Diagram.ComponentCode
import Canon.Lemmas.Khovanov.DisjointUnionHomology
import Canon.Lemmas.Khovanov.TotalHomology
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Khovanov homology of an unmixed code

A code in which every crossing is a crossing of a component with itself is the disjoint union of
diagrams of the components.  So over a field the total dimension of its Khovanov homology is the
product of the total dimensions for any diagrams of the components.

## Main results

* `KhovanovB.finrank_homology_differential_of_unmixed`: the product formula.
-/

open scoped Manifold DirectSum
open Metric Diagram

namespace KhovanovB

/-- **The product formula for an unmixed code.**  Let the code `P` be read off the vertical
projection of a link `L` of `ℝ³`, every dart on the curve of its number, and let every crossing
be a crossing of a component with itself.  If the components of `L` are isotopic in the 3-sphere
to the knots `k i`, the total dimension of the Khovanov homology of `P` is the product of those of
any diagrams of the `k i`. -/
theorem finrank_homology_differential_of_unmixed (F : Type) [Field F] {n : ℕ} {P : PD}
    {o : P.Orientation} {e : P.Component ≃ Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hproj : D.IsProjectionOf L) (hm : P.IsMarking o D comp par)
    (he : ∀ d, e (P.componentOf d) = comp d)
    (hu : ∀ c, P.overComponent c = P.underComponent c)
    {k : Fin n → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hk : ∀ i, (L.component i).toSphere.IsotopicB (k i))
    {Dc : Fin n → PD} {oc : ∀ i, (Dc i).Orientation}
    (hDc : ∀ i, (Dc i).IsDiagramOfSphere (oc i) (k i)) :
    Module.finrank F (LinearMap.ker (differential F P) ⧸
        (LinearMap.range (differential F P)).submoduleOf (LinearMap.ker (differential F P))) =
      ∏ i, Module.finrank F (⨁ p : ℤ × ℤ, homology F (Dc i) (oc i) p.1 p.2) := by
  obtain ⟨E⟩ := PD.nonempty_decomposition_components e hu
  rw [E.finrank_homology_differential F fun i => PD.isPlanar _]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨oE, hoE⟩ := PD.exists_isDiagramOf_componentCode e hproj hm he i
  -- the diagrams are diagrams of one knot of `ℝ³`
  obtain ⟨L₂, hL₂, P₂, hP₂, K₂, hK₂, hPK₂⟩ := hDc i
  have hiso := Knot.Link.isotopic_of_isotopic_toSphere_both (hk i).symm hL₂
  have h₂ : (Dc i).IsDiagramOf (oc i) (L.component i) :=
    ⟨P₂, hP₂, K₂, hiso.trans hK₂, hPK₂⟩
  rw [← finrank_directSum_homology F (PD.isPlanar _) oE]
  refine LinearEquiv.finrank_eq (DFinsupp.mapRange.linearEquiv fun p => ?_)
  exact (nonempty_homologyEquiv_of_planarChain F (hoE.planarChain h₂) p.1 p.2).some

end KhovanovB
