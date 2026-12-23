/-
The Hennings invariant of the unknot with framing `0`.
-/
import Canon.Hennings.Invariant
import Canon.Lemmas.Diagram.TangentAngle
import Canon.Lemmas.Hennings.Bracket

/-!
# The Hennings invariant of the unknot with framing `0`

The round circle is a diagram without crossings whose blackboard framing is `0`. Run
counterclockwise it has Whitney degree `1`, so its bead sum is the value `λ(1)` of the integral at
the unit, and there is no normalising factor.

## Main results

* `Hennings.isLinkValue_of_isotopicB_unknot`: the unknot with framing `0` has the value `λ(1)`.
-/

open scoped Manifold TensorProduct
open Diagram Real

namespace Hennings

/-- The round circle, read from the point `(1, 0)`, has no crossing and Whitney degree `1`. -/
theorem isRotationalGaussCode_roundCircle :
    IsRotationalGaussCode roundCircle (fun _ => 0) (fun c : Fin 0 => c.elim0) (fun _ => 1)
      fun _ => [] := by
  have hpi := pi_pos
  refine ⟨fun _ t => t + π / 2, fun c => c.elim0, fun _ => [], fun i =>
    ⟨⟨by fun_prop, deriv_roundCircle_eq_smul i⟩, by positivity, by linarith, ?_⟩,
    fun c => c.elim0, ?_, fun i => ⟨List.Pairwise.nil, fun u => ?_, List.Forall₂.nil⟩,
    fun c => c.elim0⟩
  · push_cast
    ring
  · rw [crossings_roundCircle, Set.range_eq_empty_iff]
    infer_instance
  · simp [crossings_roundCircle]

/-- The unknot with framing `0` has the value `λ(1)` of the integral at the unit. -/
theorem isLinkValue_of_isotopicB_unknot {k H ι : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] [Fintype ι] {lam : H →ₗ[k] k} {G : Hˣ} {s t : ι → H} {v : H}
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : H) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0)
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L.toLink.IsotopicB Knot.unknot.toSphere) (hf : L.framing 0 = 0) :
    IsLinkValue lam G s t v L (lam 1) := by
  refine ⟨inferInstance, hv, hG, ⟨Knot.unknot, roundCircle, fun _ => 0, 0, fun c => c.elim0,
    fun _ => 1, fun _ => [], hL, roundCircle_isProjectionOf_unknot, fun i => ?_,
    isRotationalGaussCode_roundCircle, ?_⟩, hlam, hne⟩
  · rw [Subsingleton.elim i 0, hf, PlaneDiagram.selfWrithe,
      roundCircle.setOf_self_double_eq_crossings, crossings_roundCircle, finsum_mem_empty]
  · rw [posInertia_linkingMatrix_fin_one, negInertia_linkingMatrix_fin_one, hf]
    simp [bracket, word]

end Hennings
