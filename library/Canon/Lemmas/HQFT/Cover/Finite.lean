import Canon.Lemmas.HQFT.Cover.Lifts
import Mathlib.Topology.Covering.Basic

/-!
# Lifts through a covering map: finiteness and uniqueness

A continuous map on a compact locally connected space has finitely many lifts through a covering
map with finite fibres: two lifts that agree at one point of a connected component agree on the
whole component, and there are finitely many components. The characteristic maps of X-manifolds
and of X-cobordisms are such maps.

## Main results

* `HQFT.Model.Lifts.eq_of_eq_out`: two lifts through a covering map that agree at the chosen
  point of every connected component are equal.
* `HQFT.Model.finite_lifts`: finiteness of the lifts of a map on a compact locally connected
  space.
* `HQFT.Model.finite_lifts_manifold`, `HQFT.Model.finite_lifts_cobordism`: the cases of the
  characteristic maps of an X-manifold and of an X-cobordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HQFT.Model

universe v

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)}

/-- Two lifts through a covering map that agree at the chosen point of every connected component
of the source are equal. -/
theorem Lifts.eq_of_eq_out (hp : IsCoveringMap p) {Z : Type} [TopologicalSpace Z] {g : C(Z, X)}
    {G G' : Lifts p g}
    (h : ∀ c : ConnectedComponents Z, G.1 (Quotient.out c) = G'.1 (Quotient.out c)) : G = G' := by
  refine Lifts.ext fun z => ?_
  have hz : z ∈ connectedComponent (Quotient.out (ConnectedComponents.mk z)) := by
    have hmk : ConnectedComponents.mk (Quotient.out (ConnectedComponents.mk z)) =
        ConnectedComponents.mk z := Quotient.out_eq _
    rw [ConnectedComponents.coe_eq_coe.mp hmk]
    exact mem_connectedComponent
  exact hp.eqOn_of_comp_eqOn isPreconnected_connectedComponent G.1.continuous.continuousOn
    G'.1.continuous.continuousOn (fun w _ => (G.2 w).trans (G'.2 w).symm) mem_connectedComponent
    (h _) hz

/-- A continuous map on a compact locally connected space has finitely many lifts through a
covering map with finite fibres. -/
theorem finite_lifts (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y})) {Z : Type}
    [TopologicalSpace Z] [CompactSpace Z] [LocallyConnectedSpace Z] (g : C(Z, X)) :
    Finite (Lifts p g) := by
  have : ∀ c : ConnectedComponents Z, Finite (p ⁻¹' {g (Quotient.out c)}) := fun c => hfin _
  refine Finite.of_injective
    (fun (G : Lifts p g) (c : ConnectedComponents Z) =>
      (⟨G.1 (Quotient.out c), G.2 _⟩ : p ⁻¹' {g (Quotient.out c)})) fun G G' h => ?_
  exact Lifts.eq_of_eq_out hp fun c => congrArg Subtype.val (congrFun h c)

/-- The characteristic map of an X-manifold has finitely many lifts through a covering map with
finite fibres. -/
theorem finite_lifts_manifold (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y}))
    (M : XManifold.{0} X x n) : Finite (Lifts p M.charMap) := by
  have : LocallyConnectedSpace M.M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M.M
  exact finite_lifts hp hfin M.charMap

/-- The characteristic map of an X-cobordism has finitely many lifts through a covering map with
finite fibres. -/
theorem finite_lifts_cobordism (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y}))
    (W : XCobordism.{0} X x n) : Finite (Lifts p W.charMap) := by
  have : LocallyConnectedSpace W.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (n + 1)) W.W
  exact finite_lifts hp hfin W.charMap

end HQFT.Model
