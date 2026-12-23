/-
Linearised equations along a trajectory which are switched to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.FieldTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryTerms

/-!
# Equations along a trajectory

The perturbed Hessians along a trajectory and its limits are moved to complex linear operators by a
switch.  They are the Hessian of the reference connection with terms of order zero which depend
continuously on the time of the trajectory and that of the switch.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.switchedHessian`: the terms of order zero.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_isSlidingTerm`: they slide.
-/

open Set Module Filter Topology UniformSpace Manifold
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff Manifold BoundedContinuousFunction RealInnerProductSpace Quaternion NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm.IsTrajectory

/-- The derivatives along a trajectory are bounded. -/
private theorem exists_orderSize_path_le (h : S.IsTrajectory X Y a) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => a p.1 p.2) p ≤ C := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨x⟩⟩
  · exact ⟨0, fun p => isEmptyElim p.2⟩
  · have hE : finrank ℝ E = 3 := (finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt
      (T.mem_source_index x))).trans (Fintype.card_fin 3)
    obtain ⟨δ, hδ, h1⟩ := h.exists_orderSize_sub_left_le hE
    obtain ⟨C, hC⟩ := h1 m
    have hX : F.IsConnection X := h.isConnection_withEnds ⊥
    obtain ⟨D, hD⟩ := hX.1.exists_orderSize_le m
    refine ⟨C + D, fun p => ?_⟩
    have h2 := MetricBundle.orderSize_add_le m (h.isFlowLine.isConnectionPath.isSmooth.sub
      hX.1.comp_snd) hX.1.comp_snd p
    simp only [sub_add_cancel] at h2
    rw [ENNReal.coe_add]
    refine h2.trans (add_le_add ((hC p).trans (mul_le_of_le_one_right zero_le ?_))
      ((F.forms.orderSize_cylinder m hX.1 p).trans_le (hD p.2)))
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity

/-- The term of order zero of the linearised equation at the time `q` of a trajectory, moved by
`θ p` towards a complex linear one. -/
def switchedHessian (h : S.IsTrajectory X Y a) (J : End ℝ (SmoothSection F.imaginaryPairs))
    (θ : EReal → ℝ) (p q : EReal) : End ℝ (SmoothSection F.imaginaryPairs) :=
  switchedTerm (-F.hessian F.isConnection_zero.1)
    (S.hessian (h.isConnection_withEnds q) - F.hessian F.isConnection_zero.1) J (θ p)

/-- **The linearised equations along a trajectory** which are switched to complex linear ones. -/
theorem exists_isSlidingTerm (h : S.IsTrajectory X Y a) {b c}
    (hT : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian F.isConnection_zero.1) b c)
    {J J' : End ℝ (SmoothSection F.imaginaryPairs)} (hJ : IsBoundedTerm hT.solvableOperator J)
    (hJs : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hJ' : J' = -J)
    (hR : IsBoundedTerm hT.solvableOperator (-F.hessian F.isConnection_zero.1 -
      complexPart J (-F.hessian F.isConnection_zero.1)))
    {θ : EReal → ℝ} (hθ : IsSwitch θ) :
    ∃ B : C(EReal × EReal, Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)),
      IsSlidingTerm hT.solvableOperator (h.switchedHessian J θ) B ∧
        ∀ p q (v : SmoothSection F.imaginaryPairs),
          (B (p, q)).adjoint v = h.switchedHessian J' θ p q v := by
  subst hJ'
  have h0 : F.IsConnection 0 := F.isConnection_zero
  have hQ {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hZ : F.IsConnection Z) :
      IsBoundedTerm hT.solvableOperator (S.hessian hZ - F.hessian h0.1) :=
    (S.exists_isOrderZero_hessian h0 hZ.path (fun m => ⟨(hZ.1.exists_orderSize_le m).choose,
      fun p => (F.forms.orderSize_cylinder m hZ.1 p).trans_le
        ((hZ.1.exists_orderSize_le m).choose_spec p.2)⟩) hT).choose_spec.isBoundedTerm
  have hb (q : EReal) (v : SmoothSection F.imaginaryPairs) : h.exists_limitTerm.choose q v =
      ((S.hessian (h.isConnection_withEnds q) - F.hessian h0.1) v :
        SmoothSection F.imaginaryPairs) := by
    rw [h.exists_limitTerm.choose_spec q, SliceTerm.limitTerm_coe,
      ← QuaternionBundle.hessian_eq_operator h0.1]
    rfl
  have h2 := exists_isSlidingTerm_switchedTerm (hT := hT.solvableOperator)
    (Q := fun q => S.hessian (h.isConnection_withEnds q) - F.hessian h0.1) hb
    (S.exists_isOrderZero_hessian h0 h.isFlowLine.isConnectionPath h.exists_orderSize_path_le hT)
    (hQ _) (hQ _) hJ hR hθ
  exact ⟨h2.choose, h2.choose_spec.1, h2.choose_spec.2 (fun q => (isSymmetric_hessian _).sub
    (QuaternionBundle.isSymmetric_hessian _)) hJs⟩

end SliceTerm.IsTrajectory

end FurtherProofs.InstantonKnot
