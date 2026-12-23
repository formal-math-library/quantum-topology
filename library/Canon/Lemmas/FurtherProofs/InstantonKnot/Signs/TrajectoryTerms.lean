/-
Terms of order zero along a trajectory which are switched to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedTerms
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndFraming
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LateKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Basic

/-!
# Terms along a trajectory

The linearised equations along a trajectory are operators with terms of order zero which converge
early and late.  A switch makes them complex linear on one side.  The switch and the trajectory may
run at different times: the terms are continuous functions of the two times, also at infinity.

## Main definitions

* `FurtherProofs.InstantonKnot.withEnds X Y a`: a path of connections with its limits.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_limitTerm`: the terms along a
  trajectory are continuous in the time, also at the ends.
-/

open Set Module Filter Topology UniformSpace Manifold
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold BoundedContinuousFunction RealInnerProductSpace Quaternion NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

namespace IsSwitch

variable {θ : EReal → ℝ} (hθ : IsSwitch θ)

include hθ

end IsSwitch

variable {hT : SolvableOperator T} {B : ℝ →ᵇ Completion S →L[ℝ] Completion S}

section Switched

variable {Q : EReal → End ℝ S}
  (hQ : ∃ B : ℝ →ᵇ Completion S →L[ℝ] Completion S, IsOrderZero hT (fun t : ℝ => Q t) B)
  (hQ₀ : IsBoundedTerm hT (Q ⊥)) (hQ₁ : IsBoundedTerm hT (Q ⊤))

include hQ hQ₀ hQ₁

end Switched

/-- The switched term as a bounded one. -/
private theorem switchedTerm_eq (T Q J : End ℝ S) (s : ℝ) : switchedTerm T Q J s =
    (1 - s / 2) • Q - (s / 2) • (J ∘ₗ Q ∘ₗ J) + s • (T - complexPart J T + J) :=
  LinearMap.ext fun v => by
    simp only [switchedTerm, complexPart, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    module

/-- **Terms which are switched to complex linear ones** slide along a path. -/
theorem exists_isSlidingTerm_switchedTerm {Q : EReal → End ℝ S}
    {b : C(EReal, Completion S →L[ℝ] Completion S)}
    (hb : ∀ q (v : S), b q v = Q q v)
    (hQ : ∃ B : ℝ →ᵇ Completion S →L[ℝ] Completion S, IsOrderZero hT (fun t : ℝ => Q t) B)
    (hQ₀ : IsBoundedTerm hT (Q ⊥)) (hQ₁ : IsBoundedTerm hT (Q ⊤))
    {J : End ℝ S} (hJ : IsBoundedTerm hT J) (hR : IsBoundedTerm hT (T - complexPart J T))
    {θ : EReal → ℝ} (hθ : IsSwitch θ) :
    ∃ B : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun p q => switchedTerm T (Q q) J (θ p)) B ∧
        ((∀ q, (Q q).IsSymmetric) → (∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) → ∀ p q (v : S),
          (B (p, q)).adjoint v = switchedTerm T (Q q) (-J) (θ p) v) := by
  obtain ⟨B, h⟩ := exists_isSlidingTerm_switch hb hQ hQ₀ hQ₁ hJ (hR.add hJ) hθ
  simp only [← switchedTerm_eq] at h
  have hB (p q) (v : S) : B (p, q) v = switchedTerm T (Q q) J (θ p) v := by
    simpa [diagonal_apply] using (h.isOrderZero p q).apply_coe 0 v
  refine ⟨B, h, fun hs hJs p q v => (Completion.denseRange_coe (α := S)).eq_of_inner_left ℝ
    fun u => ?_⟩
  have h1 : (Q q - T).IsSymmetric := (hs q).sub hT.isSymmetric
  have h2 : complexPart (-J) (Q q - T) = complexPart J (Q q - T) := LinearMap.ext fun u => by
    simp only [complexPart_apply, LinearMap.neg_apply, map_neg, neg_neg]
  rw [ContinuousLinearMap.adjoint_inner_left, hB, Completion.inner_coe, Completion.inner_coe]
  simp only [switchedTerm, h2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left,
    hJs, neg_neg, hs q v u, ((isSymmetric_complexPart hJs h1).sub h1) v u]

end Abstract

section Slice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Terms of connections which converge uniformly. -/
private theorem SliceTerm.tendsto_limitTerm (S : SliceTerm F)
    (ha : ∀ t, F.IsConnection (a t)) (hX : F.IsConnection X) {l : Filter ℝ}
    (hl : TendstoUniformly a X l) :
    Tendsto (fun t => S.limitTerm (ha t)) l (𝓝 (S.limitTerm hX)) := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_hessian_sub_le
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hl (ε / (2 * C)) (by positivity)] with t ht
  have h1 : ‖S.limitTerm (ha t) - S.limitTerm hX‖ ≤ C * (ε / (2 * C)) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      refine Completion.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun u => ?_
      rw [_root_.sub_apply, limitTerm_coe, limitTerm_coe, ← Completion.coe_sub,
        Completion.norm_coe, Completion.norm_coe, sub_sub_sub_cancel_right]
      exact h _ _ (ha t) hX _ (fun x => (dist_eq_norm' _ _).symm.trans_le (ht x).le) u
  rw [dist_eq_norm]
  refine h1.trans_lt ?_
  field_simp
  linarith

namespace SliceTerm.IsTrajectory

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] in
/-- A path which approaches a connection exponentially does so uniformly. -/
private theorem tendstoUniformly {l : Filter ℝ} {Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hl : Tendsto (fun t : ℝ => |t|) l atTop) {δ : ℝ} (hδ : 0 < δ) {C : ℝ≥0}
    (h : ∀ᶠ t in l, ∀ x, F.forms.cylinder.orderSize 0 (fun p => a p.1 p.2 - Z p.2) (t, x) ≤
      C * ENNReal.ofReal (Real.exp (-δ * |t|))) : TendstoUniformly a Z l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have h1 : Tendsto (fun t : ℝ => C * Real.exp (-δ * |t|)) l (𝓝 0) :=
    (tendsto_mul_exp hδ C).comp hl
  filter_upwards [h, h1.eventually_lt_const hε] with t ht ht' x
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ ht'
  have h2 := ht x
  rwa [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2

omit [T2Space N] [CompactSpace N] [I.Boundaryless] in
/-- The path is uniformly continuous. -/
private theorem tendstoUniformly_nhds (h : S.IsTrajectory X Y a) (t : ℝ) :
    TendstoUniformly a (a t) (𝓝 t) := by
  obtain ⟨δ, hδ, C, hC⟩ := h.exists_velocity_le
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Continuous.tendsto' (f := fun s => |C| * ‖s - t‖) (by fun_prop) t 0
    (by simp)).eventually_lt_const hε] with s hs x
  rw [dist_comm, dist_eq_norm]
  refine (convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun s => a s x) (fun r _ =>
    (h.isFlowLine.hasDerivAt r (mem_univ r) x).differentiableAt) (fun r _ => (hC r x).trans ?_)
      (mem_univ t) (mem_univ s)).trans_lt hs
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
  nlinarith [abs_nonneg r]

/-- The limits are connections, and the path tends to them uniformly. -/
private theorem ends (h : S.IsTrajectory X Y a) : (F.IsConnection X ∧ F.IsConnection Y) ∧
    TendstoUniformly a X atBot ∧ TendstoUniformly a Y atTop := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨x⟩⟩
  · exact ⟨⟨Subsingleton.elim 0 X ▸ F.isConnection_zero,
      Subsingleton.elim 0 Y ▸ F.isConnection_zero⟩,
      fun _ _ => .of_forall fun _ => isEmptyElim, fun _ _ => .of_forall fun _ => isEmptyElim⟩
  · have hE : finrank ℝ E = 3 := (finrank_eq_card_basis ((T.isLocalFrameOn _).toBasisAt
      (T.mem_source_index x))).trans (Fintype.card_fin 3)
    obtain ⟨hX, δ, hδ, hl⟩ := h.exists_orderSize_left_le hE
    obtain ⟨hY, δ', hδ', hr⟩ := h.exists_orderSize_right_le hE
    refine ⟨⟨hX.1, hY.1⟩, ?_, ?_⟩
    · obtain ⟨C, hC⟩ := hl 0
      exact tendstoUniformly tendsto_abs_atBot_atTop hδ
        ((eventually_le_atBot 0).mono fun t ht x => hC (t, x) ht)
    · obtain ⟨C, hC⟩ := hr 0
      exact tendstoUniformly tendsto_abs_atTop_atTop hδ'
        ((eventually_ge_atTop 0).mono fun t ht x => hC (t, x) ht)

theorem isConnection_withEnds (h : S.IsTrajectory X Y a) (t : EReal) :
    F.IsConnection (withEnds X Y a t) := by
  induction t with
  | bot => exact h.ends.1.1
  | coe t => exact h.isFlowLine.isConnectionPath.isConnection t
  | top => exact h.ends.1.2

/-- **The terms of the Hessians along a trajectory** depend continuously on the time, also at the
ends. -/
theorem exists_limitTerm (h : S.IsTrajectory X Y a) :
    ∃ b : C(EReal, Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
      Completion (SmoothSection F.imaginaryPairs)),
      ∀ t, b t = S.limitTerm (h.isConnection_withEnds t) := by
  refine ⟨⟨fun t => S.limitTerm (h.isConnection_withEnds t), continuous_of_tendsto
    (continuous_iff_continuousAt.2 fun t => ?_) ?_ ?_⟩, fun _ => rfl⟩
  · exact S.tendsto_limitTerm _ _ (h.tendstoUniformly_nhds t)
  · exact S.tendsto_limitTerm _ _ h.ends.2.1
  · exact S.tendsto_limitTerm _ _ h.ends.2.2

end SliceTerm.IsTrajectory

end Slice

end FurtherProofs.InstantonKnot
