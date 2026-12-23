/-
The official operators along a trajectory which are switched to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SwitchTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FramingIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PathOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchFamily

/-!
# Official operators along a trajectory

The sign of a trajectory in the instanton complex is that of a transport along operators which run
through the trajectory and are switched to complex linear ones at another time.  On paths of smooth
pairs their terms of order zero are continuous in both times, also at infinity.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isSlidingTerm`: the terms slide.
* `FurtherProofs.InstantonKnot.Official.isPathOperator_switchedOperator`: the operators on paths
  of smooth pairs.
-/

open Manifold Module UniformSpace InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame (spinCLM)
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Admissible (UnitField)
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {B : FrameOneForm A} (hB : P.IsConnection B) {b c : _}
  (hT : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac
    (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (-(quaternionBundle (I := I) g ho hA hB).hessian
      (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1) b c)

/-- The Hessian of the reference connection commutes with the complex structure up to a term of
order zero. -/
theorem isBoundedTerm_neg_hessian : IsBoundedTerm hT.solvableOperator
    (-(quaternionBundle (I := I) g ho hA hB).hessian
        (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1 -
      complexPart (fieldEnd ho hA ξ hB) (-(quaternionBundle (I := I) g ho hA hB).hessian
        (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1)) := by
  have h0 : toForm (I := I) g ho hA (B - B) = 0 := by
    rw [sub_self]
    exact funext fun p => PiLp.ext fun j => (toForm_apply ho hA _ p j).trans
      (Finset.sum_eq_zero fun μ _ => (congrArg _ (map_zero spinCLM)).trans (smul_zero _))
  have h1 {a : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : a = 0)
      (hc : (quaternionBundle (I := I) g ho hA hB).IsConnection a) :
      (quaternionBundle (I := I) g ho hA hB).hessian hc.1 =
        (quaternionBundle (I := I) g ho hA hB).hessian
          (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1 := by
    subst ha
    rfl
  have hc : (quaternionBundle (I := I) g ho hA hB).IsConnection (toForm g ho hA (B - B)) :=
    h0 ▸ (quaternionBundle (I := I) g ho hA hB).isConnection_zero
  refine (congrArg (IsBoundedTerm hT.solvableOperator) (LinearMap.ext fun u => ?_)).mp
    (isBoundedTerm_sub_complexPart ho hA ξ hB hT hc).neg
  simp only [h1 h0 hc, LinearMap.sub_apply, LinearMap.neg_apply, complexPart_apply, map_neg]
  module

variable [MeasurableSpace M] [BorelSpace M]
  {S : SliceTerm (quaternionBundle (I := I) g ho hA hB)} {X Y : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a)

/-- **The official equations along a trajectory** have terms which slide. -/
theorem exists_isSlidingTerm :
    ∃ K : C(EReal × EReal, Completion (SmoothSection
        (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) →L[ℝ]
      Completion (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)),
      IsSlidingTerm hT.solvableOperator
        (h.switchedHessian (fieldEnd ho hA ξ hB) switchTime) K ∧
      ∀ p q (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs),
        (K (p, q)).adjoint v = h.switchedHessian (-fieldEnd ho hA ξ hB) switchTime p q v :=
  h.exists_isSlidingTerm hT (isBoundedTerm_fieldEnd ho hA ξ hB hT) (inner_fieldEnd ho hA ξ hB) rfl
    (isBoundedTerm_neg_hessian ho hA ξ hB hT) isSwitch_switchTime

include hT in
/-- **The official operators along a trajectory** on paths of smooth pairs. -/
theorem isPathOperator_switchedOperator {w : Set M} {π : InstantonWeb.Perturbation A Set.univ w}
    {L : SpinLift P (Set.univ \ (∅ ∪ w))} (hS : IsTermOf g ho hA π L hB S)
    {C : EReal → FrameOneForm A} (hC : ∀ q, P.IsConnection (C q))
    (he : ∀ q, toForm (I := I) g ho hA (C q - B) = withEnds X Y a q) (p q : EReal) :
    IsPathOperator (-(quaternionBundle (I := I) g ho hA hB).hessian
        (quaternionBundle (I := I) g ho hA hB).isConnection_zero.1)
      (fun t : ℝ => h.switchedHessian (fieldEnd ho hA ξ hB) switchTime (t + p) (t + q))
      (sectionPath g ho hA hB) (switchedOperator ξ π L C p q) := by
  have h1 {α β : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (e : α = β)
      (hα : (quaternionBundle (I := I) g ho hA hB).IsConnection α)
      (hβ : (quaternionBundle (I := I) g ho hA hB).IsConnection β)
      (v : SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (x : M) :
      (S.hessian hβ v x).1 = ((quaternionBundle (I := I) g ho hA hB).hessian hα.1 v x).1 +
        WithLp.toLp 2 (0, S.deriv α (fun y => (v y).1.snd) x) := by
    subst e
    rfl
  refine isPathOperator_pathOperator ho hA ξ hB π hS (fun t : ℝ => hC (t + q)) (fun t v x => ?_) hT
    fun t : ℝ => switchTime (t + p)
  rw [sub_neg_eq_add, sub_add_cancel]
  exact h1 (he _) (isConnection_toForm g ho hA hB (isOneForm_sub (hC _) hB)) _ v x

end Official

end FurtherProofs.InstantonKnot
