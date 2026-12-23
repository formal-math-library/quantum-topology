/-
The complex versions of the operators that orient trajectories are `∂̄ + ∂̄*` up to order zero.
-/
import Canon.Lemmas.TopologicalTheories.Excision.PathOperatorDolbeault
import Canon.Lemmas.InstantonFloer.Admissible.SingularFields

/-!
# The complex version of a linearised instanton operator

A unit vector field `ξ` on a closed oriented bifold gives an almost complex structure of the
cylinder, and with it the operator `∂̄_B + ∂̄_B*` for a path `B` of connections.  The operator
`InstantonFloer.Admissible.pathOperator` with the parameter one is `∂̄_B + ∂̄_B*` plus a complex
linear term of order zero.

## Main result

* `InstantonFloer.Admissible.exists_isOrderZero_pathOperator_one`: **the operator with the parameter
  one.**
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.Dolbeault
open FarTopology.Excision (exists_isOrderZero_pathOperator_eq)
open GaugeAnalysis.TwistedOrientation (pairI_add pairI_mem_pairForms)
open Supplements (pathOperator_eq_add unitFieldEquiv)
open FurtherProofs.Orbifold.Official (restrictToCharts_eq_self)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- **The complex version of a linearised instanton operator is `∂̄_B + ∂̄_B*`** up to a complex
linear term of order zero, for every smooth path `B` of connections on a closed oriented bifold.
The almost complex structure of the cylinder carries `∂/∂t` to the field `ξ`. -/
theorem exists_isOrderZero_pathOperator_one {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [I.Boundaryless] {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {S : Set M} {A : BifoldAtlas 3 I M S} (ho : A.IsOriented) {g : BifoldMetric A} (ξ : UnitField g)
    {w : Set M} (π : Perturbation A univ w) {P : BifoldBundle A} (L : SpinLift P (univ \ (S ∪ w)))
    {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => B q.1 i q.2 μ) (univ ×ˢ A.domain i)) :
    ∃ Z : FramePairPath A → FramePairPath A, IsOrderZero P Z ∧
      (∀ u ∈ weightedSections P, Z (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (Z u t)) ∧
        ∀ u ∈ weightedSections P, pathOperator ξ π L B (fun _ => 1) u =
          fun t => restrictPair (cylinderOperator g ξ.toFun B u t) + Z u t := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_isOrderZero_pathOperator_eq (unitFieldEquiv ξ) π L ho hB hs
  have hadd (u v : FramePair A) : ξ.pairI (u + v) = ξ.pairI u + ξ.pairI v :=
    pairI_add (unitFieldEquiv ξ) u v
  have h4 := isOrderZero_fieldI (P := P) ξ.contDiffOn_toFun fun u hu =>
    pairI_mem_pairForms (unitFieldEquiv ξ) ho hu
  refine ⟨fun u t => Z u t + ξ.pairI (u t), h1.add h4, fun u hu => funext fun t => ?_,
    fun u hu => funext fun t => ?_⟩
  · rw [hadd]
    exact congrArg (· + _) (congrFun (h2 u hu) t)
  · rw [pathOperator_eq_add, h3 u hu, one_smul, add_assoc]
    exact congrArg (fun v => _ + (_ + ξ.pairI v)) (restrictToCharts_eq_self (hu.1 t))

end InstantonFloer.Admissible
