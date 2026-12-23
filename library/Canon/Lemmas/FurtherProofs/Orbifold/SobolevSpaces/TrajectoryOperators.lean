/-
The operators along a trajectory over a bifold on the weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SwitchTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Framings
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.PathOperator

/-!
# Operators along a trajectory over a bifold

The operators which run through a trajectory and are switched to complex linear ones depend on two
times, which may be infinite.  Their terms depend continuously on both.  So these operators have
framings on the weighted Sobolev spaces, whose relative signs are the same for all small weights.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_isSlidingTerm_switchedTerm`: the terms.
* `FurtherProofs.Orbifold.Official.exists_isSlidingFamily_of_isTrajectory`,
  `FurtherProofs.Orbifold.Official.exists_isSlidingFamily_of_isFlowLine`: the operators along a
  trajectory.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold Module UniformSpace
open FarTopology.InstantonClosed.Cylinder (complexPart)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (IsBoundedTerm IsSlidingTerm IsSwitch diagonal_apply isDirac_neg
  isSwitch_switchTime switchTime switchedTerm withEnds)

section Term

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The linearised equations along a trajectory** which are switched to complex linear ones have
terms that slide. -/
theorem SliceTerm.IsTrajectory.exists_isSlidingTerm_switchedTerm (h : S.IsTrajectory A B a)
    (hE : finrank ℝ E = 3) (hc : ∀ q, F.IsConnection (withEnds A B a q)) {b c}
    (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian F.isConnection_zero.1) b c)
    {J : End ℝ (SmoothSection F.imaginaryPairs)} (hJ : IsBoundedTerm hT.solvableOperator J)
    (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hR : IsBoundedTerm hT.solvableOperator (-F.hessian F.isConnection_zero.1 -
      complexPart J (-F.hessian F.isConnection_zero.1)))
    {θ : EReal → ℝ} (hθ : IsSwitch θ) :
    ∃ K : C(EReal × EReal, Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)),
      IsSlidingTerm hT.solvableOperator (fun p q => switchedTerm (-F.hessian F.isConnection_zero.1)
        (S.hessian (hc q) - F.hessian F.isConnection_zero.1) J (θ p)) K ∧
        ∀ p q (v : SmoothSection F.imaginaryPairs), (K (p, q)).adjoint v =
          switchedTerm (-F.hessian F.isConnection_zero.1)
            (S.hessian (hc q) - F.hessian F.isConnection_zero.1) (-J) (θ p) v := by
  have h1 := h.exists_isSlidingTerm_hessian S hE hc hT
  obtain ⟨L, hL⟩ := h1
  have hb (q : EReal) (v : SmoothSection F.imaginaryPairs) :
      L (0, q) v = ((S.hessian (hc q) - F.hessian F.isConnection_zero.1) v :
        SmoothSection F.imaginaryPairs) := by
    simpa [diagonal_apply] using (hL.isOrderZero 0 q).apply_coe 0 v
  have h2 := InstantonKnot.exists_isSlidingTerm_switchedTerm (hT := hT.solvableOperator)
    (b := ⟨fun q => L (0, q), by fun_prop⟩)
    (Q := fun q => S.hessian (hc q) - F.hessian F.isConnection_zero.1) hb
    (S.exists_isOrderZero_hessian F.isConnection_zero h.isFlowLine.isConnectionPath
      (h.exists_orderSize_path_le hE) hT) (S.isBoundedTerm_hessian_sub hT (hc ⊥))
    (S.isBoundedTerm_hessian_sub hT (hc ⊤)) hJ hR hθ
  exact ⟨h2.choose, h2.choose_spec.1, h2.choose_spec.2 (fun q =>
    (S.isSymmetric_hessian _).sub (QuaternionBundle.isSymmetric_hessian _)) hJs⟩

end Term

namespace Official

open InstantonFloer.Admissible (UnitField)
open InstantonKnot.Official (closedPath switchedOperator)
open InstantonWeb GaugeAnalysis

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A : BifoldAtlas 3 I M K} {g : BifoldMetric A}
  {P : BifoldBundle A} [IsManifold I ∞ M] [CompactSpace M] [T2Space M] (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g) {w : Set M}
  {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (K ∪ w))}

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The operators along a trajectory** slide. -/
theorem exists_isSlidingFamily_of_isTrajectory {B : FrameOneForm A} (hB : P.IsConnection B)
    {S : SliceTerm (quaternionBundle g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    {X Y : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.IsTrajectory X Y a)
    {C : EReal → FrameOneForm A} (hC : ∀ q, P.IsConnection (C q))
    (he : ∀ q, toForm g hA (C q - B) = withEnds X Y a q) :
    ∃ K, IsSlidingFamily g ho hA hB K (switchedOperator ξ π L C) := by
  obtain ⟨_, _, h₀⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle g ho hA hB).isConnection_zero.1
  have hT := isDirac_neg h₀
  have hc q : (quaternionBundle g ho hA hB).IsConnection (withEnds X Y a q) :=
    he q ▸ isConnection_toForm g ho hA hB (isOneForm_sub (hC q) hB)
  obtain ⟨K, hK, hK'⟩ := h.exists_isSlidingTerm_switchedTerm (by simp) hc hT
    (isBoundedTerm_fieldEnd ho hA ξ hB hT) (inner_fieldEnd ho hA ξ hB)
    (isBoundedTerm_neg_hessian ho hA ξ hB hT) isSwitch_switchTime
  refine ⟨K, hT.solvableOperator, _, _, hK, hK', fun p q => ?_⟩
  have e (r : EReal) : S.hessian (isConnection_toForm g ho hA hB (isOneForm_sub (hC r) hB)) =
      S.hessian (hc r) := by
    congr 1
    exact he r
  exact isPathOperator_pathOperator ho hA ξ hB hS (fun t : ℝ => hC (t + q))
    (fun t => (sub_neg_eq_add _ _).trans ((sub_add_cancel _ _).trans (e (t + q)).symm))
    fun t => switchTime (t + p)

/-- **The operators along a flow line** of connections slide. -/
theorem exists_isSlidingFamily_of_isFlowLine [BoundarylessManifold I M] {α β : FrameOneForm A}
    {B : ℝ → FrameOneForm A} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : IsFlowLine g π L α β B) :
    ∃ K, IsSlidingFamily g ho hA hα K (switchedOperator ξ π L (closedPath α β B)) := by
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm g ho hA π L hα
  refine exists_isSlidingFamily_of_isTrajectory ho hA ξ hα hS
    (isTrajectory_of_isFlowLine g ho hA hα hS hα hβ h) (fun q => ?_) fun q => ?_
  · induction q with
    | bot => exact hα
    | coe t => exact h.1 t
    | top => exact hβ
  · induction q <;> rfl

end Official

end FurtherProofs.Orbifold
