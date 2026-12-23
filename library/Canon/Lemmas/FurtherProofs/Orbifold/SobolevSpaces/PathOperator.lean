/-
The operators of paths of connections over a bifold on slow paths of smooth pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.RestrictedPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OrientingPaths
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.FieldEnd

/-!
# The operators of paths of connections over a bifold

The operator of a path of connections over a closed bifold is, on the slow paths of smooth pairs,
the derivative in time and the extended Hessians, moved to their complex linear parts by a switch.

## Main results

* `FurtherProofs.Orbifold.Official.restrictPair_deformedHessian`: the operators at one time.
* `FurtherProofs.Orbifold.Official.isPathOperator_pathOperator`: the operator on paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Module InstantonWeb GaugeAnalysis
open FarTopology.InstantonClosed.Cylinder (complexPart_apply)
open InstantonFloer.Admissible (UnitField deformedHessian pathOperator restrictPair)
open FurtherProofs.InstantonKnot (IsPathOperator switchedTerm)
open FurtherProofs.InstantonKnot.Official (isLinearMap_restrictPair restrictPair_eq_self
  restrictPair_pairI)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- The switched term on vectors of a submodule. -/
private theorem eq_symm_switchedTerm_sub {V X : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [AddCommGroup X] [Module ℝ X] {W : Submodule ℝ X} (e : W ≃ₗ[ℝ] V)
    {T Q J : End ℝ V} {v : V} {x y z : X} (hx : x = (e.symm ((Q - T) v)).1)
    (hy : y = (e.symm (J ((Q - T) (J v)))).1) (hz : z = (e.symm (J v)).1) (s : ℝ) :
    (1 - s / 2) • x - (s / 2) • y + s • z = (e.symm ((switchedTerm T Q J s - T) v)).1 := by
  have h : (switchedTerm T Q J s - T) v =
      (1 - s / 2) • (Q - T) v - (s / 2) • J ((Q - T) (J v)) + s • J v := by
    simp only [switchedTerm, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      complexPart_apply]
    module
  rw [h, hx, hy, hz, map_add, map_sub, map_smul, map_smul, map_smul]
  rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A}

/-- The moved extended Hessian, cut down to the charts. -/
private theorem restrictPair_deformedHessian_eq (ξ : UnitField g) {w : Set M}
    (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (S ∪ w))) (s : ℝ)
    (C : FrameOneForm A) (u : FramePair A) : restrictPair (deformedHessian ξ π L s C u) =
      (1 - s / 2) • restrictPair (extendedHessian g π L C u) -
        (s / 2) • ξ.pairI (restrictPair (extendedHessian g π L C (ξ.pairI u))) +
          s • ξ.pairI (restrictPair u) := by
  have h := isLinearMap_restrictPair (A := A)
  rw [deformedHessian, h.map_add, h.map_sub, h.map_smul, h.map_smul, h.map_smul, restrictPair_pairI,
    restrictPair_pairI]

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {B : FrameOneForm A}
  (hB : P.IsConnection B) {w : Set M} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (S ∪ w))} {F : SliceTerm (quaternionBundle g ho hA hB)}
  (hF : IsTermOf g ho hA π L hB F)
  {T : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}

include hF

/-- **The extended Hessian**, moved to its complex linear part, on smooth pairs. -/
theorem restrictPair_deformedHessian {C : FrameOneForm A} (hC : P.IsConnection C)
    {Q : End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)}
    (hQ : Q - T = F.hessian (isConnection_toForm g ho hA hB (isOneForm_sub hC hB))) (s : ℝ)
    (v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs) :
    restrictPair (deformedHessian ξ π L s C ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm ((switchedTerm T Q (fieldEnd ho hA ξ hB) s - T) v)).1 := by
  have h1 (v) : restrictPair (extendedHessian g π L C ((pairEquiv g ho hA hB).symm v).1) =
      ((pairEquiv g ho hA hB).symm ((Q - T) v)).1 := by
    rw [hQ]
    exact restrictToCharts_extendedHessian g ho hA hB hF hC v
  refine (restrictPair_deformedHessian_eq ξ π L s C _).trans
    (eq_symm_switchedTerm_sub (pairEquiv g ho hA hB) (h1 v) ?_ ?_ s)
  · rw [← symm_fieldEnd, h1, ← symm_fieldEnd]
  · rw [restrictPair_eq_self ((pairEquiv g ho hA hB).symm v).2, ← symm_fieldEnd]

/-- **The operator of a path of connections** on slow paths of smooth pairs. -/
theorem isPathOperator_pathOperator {C : ℝ → FrameOneForm A} (hC : ∀ t, P.IsConnection (C t))
    {Q : ℝ → End ℝ (SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs)} (hQ : ∀ t,
      Q t - T = F.hessian (isConnection_toForm g ho hA hB (isOneForm_sub (hC t) hB))) (s : ℝ → ℝ) :
    IsPathOperator T (fun t => switchedTerm T (Q t) (fieldEnd ho hA ξ hB) (s t))
      (orientingPath g ho hA hB) (pathOperator ξ π L C s) := by
  have h := isPathOperator_timeDerivative_add
    (E := fun t => deformedHessian ξ π L (s t) (C t))
    (fun t v => restrictPair_deformedHessian ho hA ξ hB hF (hC t) (hQ t) (s t) v) T
  simp only [sub_add_cancel] at h
  exact h

end FurtherProofs.Orbifold.Official
