/-
Paths of order zero moved to the fields of another frame.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameOrders
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer

/-!
# Paths of order zero in another frame

The isometry of the fields of two frames is an isomorphism on every order of the scale.  So it
carries bounded paths of fields to such paths and, by conjugation, paths of order zero to paths of
order zero.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isBddFieldPath_frameFields_symm`: paths of fields.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_frameConj`: paths of order zero.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e f : OrientedFrame o}

/-- A bounded path of fields is one for the other frame. -/
theorem isBddFieldPath_frameFields_symm {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) p) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd (e := f) isConnection_trivial)
      fun t => (frameFields e f).symm (p t) := fun n j => by
  obtain ⟨U, hU, -⟩ := exists_orderCongr e f n
  refine (congrArg (IsBddSmooth j) (funext fun t => ?_)).mp
    ((hp n j).map (U.symm : Completion (PairFields e) →L[ℝ] Completion (PairFields f)))
  refine U.injective ((U.apply_symm_apply _).trans ?_)
  rw [hU, LinearIsometryEquiv.apply_symm_apply]

/-- An operator of the completion moved by the isometry. -/
def completionConj (e f : OrientedFrame o) :
    (Completion (PairFields f) →L[ℝ] Completion (PairFields f)) →L[ℝ]
      Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
  ContinuousLinearMap.compL ℝ (Completion (PairFields e)) (Completion (PairFields f))
      (Completion (PairFields e))
      ((completionCongr (frameFields e f)).toContinuousLinearEquiv :
        Completion (PairFields f) →L[ℝ] Completion (PairFields e)) ∘L
    (ContinuousLinearMap.compL ℝ (Completion (PairFields e)) (Completion (PairFields f))
      (Completion (PairFields f))).flip
      ((completionCongr (frameFields e f)).symm.toContinuousLinearEquiv :
        Completion (PairFields e) →L[ℝ] Completion (PairFields f))

omit [T2Space M] in
/-- The moved operator through the isometry. -/
@[simp]
theorem completionConj_apply (X : Completion (PairFields f) →L[ℝ] Completion (PairFields f))
    (x : Completion (PairFields e)) : completionConj e f X x =
      completionCongr (frameFields e f) (X ((completionCongr (frameFields e f)).symm x)) := rfl

omit [T2Space M] in
/-- Moving does not increase the norm. -/
theorem norm_completionConj_le (X : Completion (PairFields f) →L[ℝ] Completion (PairFields f)) :
    ‖completionConj e f X‖ ≤ ‖X‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
    simpa using X.le_opNorm ((completionCongr (frameFields e f)).symm x)

/-- **A path of order zero of one frame is one of the other**, moved by the isometry. -/
theorem IsZeroOrderPath.exists_frameConj {K : ℝ → End ℝ (PairFields f)}
    {B : ℝ →ᵇ (Completion (PairFields f) →L[ℝ] Completion (PairFields f))}
    (hK : IsZeroOrderPath (e := f) isConnection_trivial K B) :
    ∃ B', IsZeroOrderPath (e := e) isConnection_trivial
      (fun t => (frameFields e f).toLinearEquiv.conj (K t)) B' := by
  choose U hU hUi using exists_orderCongr e f
  obtain ⟨Bs, h1, h2⟩ := hK.exists_lifts
  refine ⟨B.comp _ (completionConj e f).lipschitz, fun t u => ?_,
    fun n t => (U n : Completion (PairFields f) →L[ℝ] Completion (PairFields e)) ∘L Bs n t ∘L
      ((U n).symm : Completion (PairFields e) →L[ℝ] Completion (PairFields f)),
    fun n hn j => ?_, fun n hn t x => ?_⟩
  · show completionConj e f (B t) _ = _
    obtain ⟨w, rfl⟩ := (frameFields e f).surjective u
    rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply,
      hK.apply_coe, completionCongr_coe, LinearEquiv.conj_apply_apply]
    simp
  · exact ((h1 n hn j).map ((ContinuousLinearMap.compL ℝ (Completion (PairFields e))
        (Completion (PairFields f)) (Completion (PairFields f))).flip
        ((U n).symm : Completion (PairFields e) →L[ℝ] Completion (PairFields f)))).map
      (ContinuousLinearMap.compL ℝ (Completion (PairFields e)) (Completion (PairFields f))
        (Completion (PairFields e))
        (U n : Completion (PairFields f) →L[ℝ] Completion (PairFields e)))
  · show ((solvableOperator_extendedHessianEnd isConnection_trivial).inclusion ^ n)
      (U n (Bs n t ((U n).symm x))) = completionConj e f (B t) _
    rw [hUi, h2 n hn, completionConj_apply]
    refine congrArg _ (congrArg _ ?_)
    rw [LinearIsometryEquiv.eq_symm_apply, ← hUi, ContinuousLinearEquiv.apply_symm_apply]

end FarTopology.InstantonClosed.Cylinder
