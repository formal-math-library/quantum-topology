import Canon.Bridge.Proofs.Knot.BridgePlat.Position
import Canon.Lemmas.Links3.Proofs.Knot.RegularProjection

/-!
# Crossed parameters of the shadow of a knot

The knots with two peaks are drawn by the shadow of their first two coordinates. A parameter of a
knot of period one is crossed, in the sense of `Canon.BridgePlat.IsCrossed`, exactly when the
official shadow passes there through a multiple point of the projection.

## Main results

* `Published3.Links.CrossedParameter.isCrossed_toPeriodOneKnot_iff`: the knots of period one that
  come from knots of period `2π`.
* `Published3.Links.CrossedParameter.exists_forall_isCrossed_iff`: these are all of them.
-/

open scoped Manifold
open Real

namespace Published3.Links.CrossedParameter

/-- **Crossed parameters.** A parameter `t` of a knot of period one is crossed exactly when the
official shadow of the same knot of period `2π` has a multiple point at the parameter `2πt`. -/
theorem isCrossed_toPeriodOneKnot_iff
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    Canon.BridgePlat.IsCrossed L.toPeriodOneKnot t ↔
      LinkProjection.shadow L 0 (2 * π * t) ∈ LinkProjection.multiplePoints L :=
  (Canon.BridgePlat.isDoublePoint_iff (K := L.toPeriodOneKnot) (0 : Fin 1) t).symm.trans
    (RegularProjection.isDoublePoint_toPeriodOne_iff L 0 t)

/-- Every knot `K` of period one is the same curve as a knot `L` of period `2π`, and its crossed
parameters are those at which the official shadow of `L` has a multiple point. -/
theorem exists_forall_isCrossed_iff (K : Canon.Knot) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot = K ∧ ∀ t, Canon.BridgePlat.IsCrossed K t ↔
        LinkProjection.shadow L 0 (2 * π * t) ∈ LinkProjection.multiplePoints L := by
  obtain ⟨L, rfl⟩ : ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.toPeriodOneKnot = K := by
    obtain ⟨M, hM⟩ := K
    have h := Knot.Link.toPeriodOne_ofPeriodOne M
    have hM' : M.numComponents = 1 := hM
    generalize Knot.Link.ofPeriodOne M (Equiv.refl _) = k at h
    revert k
    rw [hM']
    exact fun k h => ⟨k, Subtype.ext h⟩
  exact ⟨L, rfl, isCrossed_toPeriodOneKnot_iff L⟩

end Published3.Links.CrossedParameter
