/-
The ends of the moving Hessian from the ends of one frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameContinuity
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.OrderZero
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGapExists

/-!
# The ends of the moving Hessian

Where the path of frames rests at a frame `f` the equation is, through the isometry, that of the
extended Hessian of `f` at the trivial connection.  Moving the symmetric difference to the
Hessian of another connection into the term of order zero, Green operators and gaps of weights of
the ends in the frame `f` become those of the moving Hessian.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.movedTerm e f hA B₀`: the term of the end.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_isEndOperator_movingHessian`: Green operators.
* `FarTopology.InstantonClosed.Cylinder.isEndGap_movingHessian`: gaps.
-/

open Set Module MeasureTheory UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e f : OrientedFrame o) {A : Form M} (hA : IsConnection A)

/-- The extended Hessians of two connections differ by an operator of order zero. -/
theorem isJetBounded_extendedHessianEnd_sub {A' : Form M} (hA' : IsConnection A') :
    IsJetBounded (extendedHessianEnd (e := f) hA - extendedHessianEnd hA') := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := f) hA
  obtain ⟨Z, hZ, hZD⟩ := exists_extendedHessianEnd_eq_systemApply (e := f) hA'
  refine isJetBounded_of_pointwise (hY.sub hZ) fun u x => ?_
  rw [LinearMap.sub_apply, FrameFields.coe_sub, Pi.sub_apply, hD, hZD]
  simp [systemApply]

/-- The difference to the trivial connection in the completion of the fields of `f`. -/
def connectionTerm : Completion (PairFields f) →L[ℝ] Completion (PairFields f) :=
  -(isJetBounded_extendedHessianEnd_sub f hA isConnection_trivial).extension

/-- The term of an end in the frame `f` as one of the moving Hessian. -/
def movedTerm (B₀ : Completion (PairFields f) →L[ℝ] Completion (PairFields f)) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  ((completionCongr (frameFields e f)).toContinuousLinearEquiv :
      Completion (PairFields f) →L[ℝ] Completion (PairFields e)) ∘L
    (B₀ + connectionTerm f hA) ∘L
      ((completionCongr (frameFields e f)).symm.toContinuousLinearEquiv :
        Completion (PairFields e) →L[ℝ] Completion (PairFields f))

/-- The moved term through the isometry. -/
theorem movedTerm_apply (B₀ : Completion (PairFields f) →L[ℝ] Completion (PairFields f))
    (x : Completion (PairFields f)) :
    movedTerm e f hA B₀ (completionCongr (frameFields e f) x) =
      completionCongr (frameFields e f) ((B₀ + connectionTerm f hA) x) := by
  simp [movedTerm]

/-- The moved term of an end at the trivial connection on the fields of the first frame. -/
theorem movedTerm_trivial_coe (B₀ : Completion (PairFields f) →L[ℝ] Completion (PairFields f))
    (v : PairFields f) :
    movedTerm e f isConnection_trivial B₀ (frameFields e f v : Completion (PairFields e)) =
      completionCongr (frameFields e f) (B₀ v) := by
  rw [← completionCongr_coe, movedTerm_apply]
  congr 1
  simp [connectionTerm, IsJetBounded.extension_coe]

variable [T2Space M] {B₀ : Completion (PairFields f) →L[ℝ] Completion (PairFields f)}

/-- The difference to the trivial connection is symmetric. -/
theorem inner_connectionTerm (x y : Completion (PairFields f)) :
    ⟪connectionTerm f hA x, y⟫ = ⟪x, connectionTerm f hA y⟫ := by
  have hs : (extendedHessianEnd (e := f) hA -
      extendedHessianEnd isConnection_trivial).IsSymmetric :=
    (isSymmetric_extendedHessianEnd hA).sub (isSymmetric_extendedHessianEnd isConnection_trivial)
  simp only [connectionTerm, neg_apply, inner_neg_left, inner_neg_right,
    IsJetBounded.inner_extension _ hs x y]

omit [T2Space M] in
/-- The operator of the end after the difference is moved. -/
theorem neg_extendedHessianEnd_eq :
    -(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) hA) =
      -(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) isConnection_trivial) +
        (connectionTerm f hA).toLinearMap ∘ₗ toCompletion := by
  refine LinearMap.ext fun u => ?_
  simp only [connectionTerm, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, neg_apply, toCompletion_apply, IsJetBounded.extension_coe]
  rw [← neg_add, ← Completion.coe_add, LinearMap.sub_apply, add_sub_cancel]

/-- **The Green operator of an end of the moving Hessian.** -/
theorem exists_isEndOperator_movingHessian {F : ℝ → OrientedFrame o} {t : ℝ} (ht : F t = f)
    {G : (ℝ →ᵇ Completion (PairFields f)) →L[ℝ] (ℝ →ᵇ Completion (PairFields f))}
    (hG : IsEndOperator (toCompletion (S := PairFields f))
      (-(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) hA)) B₀ G) :
    ∃ G', IsEndOperator toCompletion (movingHessian e F t) (movedTerm e f hA B₀) G' := by
  have h0 : IsEndOperator (toCompletion (S := PairFields f))
      (-(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) isConnection_trivial))
      (B₀ + connectionTerm f hA) G :=
    IsEndOperator.absorb (inner_connectionTerm f hA) (by
      rwa [add_sub_cancel_right, ← neg_extendedHessianEnd_eq f hA])
  exact h0.exists_congr (completionCongr (frameFields e f)) (frameFields e f).symm
    (frameFields e f).symm.surjective (fun φ => by simp)
    (fun φ => by simp [movingHessian, ht, frameHessian_apply]) (movedTerm_apply e f hA B₀)

/-- **The gap of an end of the moving Hessian.** -/
theorem isEndGap_movingHessian {F : ℝ → OrientedFrame o} {t μ : ℝ} (ht : F t = f)
    (h : IsEndGap (toCompletion (S := PairFields f))
      (-(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) hA)) B₀ μ) :
    IsEndGap toCompletion (movingHessian e F t) (movedTerm e f hA B₀) μ := by
  have h0 : IsEndGap (toCompletion (S := PairFields f))
      (-(toCompletion (S := PairFields f) ∘ₗ extendedHessianEnd (e := f) isConnection_trivial))
      (B₀ + connectionTerm f hA) μ :=
    IsEndGap.absorb (inner_connectionTerm f hA) (by
      rwa [add_sub_cancel_right, ← neg_extendedHessianEnd_eq f hA])
  exact h0.congr (completionCongr (frameFields e f)) (frameFields e f).symm
    (frameFields e f).symm.surjective (fun φ => by simp)
    (fun φ => by simp [movingHessian, ht, frameHessian_apply]) (movedTerm_apply e f hA B₀)

end FarTopology.InstantonClosed.Cylinder
