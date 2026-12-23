/-
The linearised problem without a perturbation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Linearization

/-!
# Problems without a perturbation

If a perturbation is zero on all connections, then so are its derivatives, and the linearised
problem is the deformation operator.  So a solution is regular if the cokernel of this operator is
zero.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.sliceDeriv_eq_deformationOperator`: the linearised
  equation.
* `FurtherProofs.InstantonKnot.Perturbation.surjective_of_forall_inner`: regular solutions.
-/

open scoped Manifold ContDiff NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A : M → FormSpace} {C : ℝ≥0} (hP : ∀ A, F.IsConnection A → P.toFun A = 0)
  (hC : F.imaginaryForms.IsEmbedded C) (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
include hP hC

/-- **The linearised equation** without a perturbation. -/
theorem sliceDeriv_eq_deformationOperator :
    P.sliceDeriv hA hb hC 0 = F.deformationOperator hA hb := by
  have h1 : P.jetMap hA hC = 0 := funext fun J => MetricBundle.jets_induction
    (P := fun J => P.jetMap hA hC J = 0)
    (isClosed_eq (continuous_iff_continuousAt.2 fun J => (hasFDerivAt_jetMap hA hC J).continuousAt)
      continuous_const) (fun J w _ hJ => Lp.ext <| by
        filter_upwards [toForm_jetMap hA hC hJ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume]
          with x h1 h2
        rw [h2]
        refine toForm.injective (h1.trans ?_)
        rw [hP _ hA, hP _ (hA.add (QuaternionBundle.isConnection_toForm hJ.isSmooth))]
        simp) J
  have h2 : P.jetDeriv hA hC 0 = 0 :=
    (hasFDerivAt_jetMap hA hC 0).unique (h1 ▸ hasFDerivAt_const 0 0)
  simp [sliceDeriv, h2]

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **A solution without a perturbation is regular**, if nothing is orthogonal to the image of the
deformation operator. -/
theorem surjective_of_forall_inner
    (h0 : ∀ q, (∀ J, ⟪q, F.deformationOperator hA hb J⟫ = 0) → q = 0)
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : P.problem.IsLinearization ((), A) L) (hF : L.IsFredholm) : Surjective L := by
  set D := F.deformationOperator hA hb
  have h1 (y : Unit × F.imaginaryForms.jets) : L y = (D y.2, ()) :=
    (linearization_apply hL hA hb hC y).trans
      (by rw [sliceDeriv_eq_deformationOperator hP hC hA hb])
  have h2 : IsClosed (D.range : Set (Lp (ImaginaryForm 4) 2 T.volume)) := by
    refine (congrArg IsClosed (Set.ext fun v => ?_)).mpr
      (hF.isClosed_range.preimage (Continuous.prodMk_left ()))
    exact ⟨fun ⟨J, hJ⟩ => ⟨((), J), (h1 _).trans (congrArg (·, ()) hJ)⟩,
      fun ⟨y, hy⟩ => ⟨y.2, congrArg Prod.fst ((h1 y).symm.trans hy)⟩⟩
  have : CompleteSpace D.range := h2.completeSpace_coe
  have h3 : D.range = ⊤ := Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2
    fun q hq => h0 q fun J => (real_inner_comm _ _).trans (hq _ ⟨J, rfl⟩))
  intro v
  obtain ⟨J, hJ⟩ := LinearMap.range_eq_top.1 h3 v.1
  exact ⟨((), J), (h1 _).trans (Prod.ext hJ rfl)⟩

end FurtherProofs.InstantonKnot.Perturbation
