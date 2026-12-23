/-
Operators of Dirac type on smooth sections and their flows.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeFlow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Intertwined
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The part of order zero of an operator on smooth sections

On a closed framed three-manifold let an operator on the smooth sections be the operator of Dirac
type of the frame plus a bounded part of order zero, which need not be local.  The bounded part
extends to the square integrable functions, and the flow between two such operators is that of
their bounded parts.  If a field of isometries carries one operator to the other, the flow is minus
that of the field.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsZeroPart σ Z D`: the operator `Z` is the part of order zero.
* `FurtherProofs.MonopoleKnot.toLpIsometry F he`: the smooth sections as square integrable
  functions.

## Main results

* `FurtherProofs.MonopoleKnot.exists_isZeroPart`: existence.
* `FurtherProofs.MonopoleKnot.IsZeroPart.boundedFlow_eq_neg_gaugeFlow`: operators that a field of
  isometries carries to each other.
-/

open Set Filter MeasureTheory Manifold Module
open FarTopology.InstantonClosed
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {σ : Fin 3 → F →L[ℝ] F}

/-- The bounded operator `Z` is the part of order zero of the operator `D` on smooth sections: `D`
is the operator of Dirac type of the frame with the symbol `σ` plus `Z`. -/
def IsZeroPart (σ : Fin 3 → F →L[ℝ] F) (Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e))
    (D : End ℝ (FrameFields he F)) : Prop :=
  ∀ v : FrameFields he F, perturbed (SeibergWitten.jetValue he F)
    (diracL he σ _ isFrameChange_one) Z (smoothJet he ⟨v, v.contMDiff⟩) = (D v).toLp

omit [FiniteDimensional ℝ F] [BoundarylessManifold I M] [T2Space M] in
/-- The value of a smooth section as a square integrable function. -/
theorem coeFn_toLp (v : FrameFields he F) : v.toLp =ᵐ[frameVolume e] ⇑v :=
  MemLp.coeFn_toLp _

/-- The jet of a section has the section as value. -/
theorem jetValue_smoothJet (v : FrameFields he F) :
    SeibergWitten.jetValue he F (smoothJet he ⟨v, v.contMDiff⟩) = v.toLp :=
  Lp.ext ((coeFn_smoothJet he ⟨v, v.contMDiff⟩).trans (coeFn_toLp v).symm)

omit [BoundarylessManifold I M] in
/-- A square integrable function which is orthogonal to the smooth sections vanishes. -/
theorem eq_zero_of_forall_inner_toLp {d : Lp F 2 (frameVolume e)}
    (h : ∀ v : FrameFields he F, ⟪d, v.toLp⟫ = 0) : d = 0 := by
  refine eq_zero_of_forall_smooth (he := he) fun φ hφ => ?_
  refine Eq.trans (integral_congr_ae ?_) ((L2.inner_def _ _).symm.trans (h (.mk he φ hφ)))
  filter_upwards [coeFn_toLp (.mk he φ hφ)] with x hx
  rw [hx, FrameFields.coe_mk]

omit [BoundarylessManifold I M] in
/-- Bounded operators which agree on smooth sections are equal. -/
theorem eq_of_forall_toLp {Z Z' : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)}
    (hZ : Z ∈ symmOps _) (hZ' : Z' ∈ symmOps _)
    (h : ∀ v : FrameFields he F, Z v.toLp = Z' v.toLp) : Z = Z' :=
  ContinuousLinearMap.ext fun f => sub_eq_zero.1 <|
    eq_zero_of_forall_inner_toLp (he := he) fun v => by
      rw [inner_sub_left, hZ, hZ', h, sub_self]

/-- The part of order zero of a symmetric operator is symmetric. -/
theorem IsZeroPart.mem_symmOps (hσ : IsCliffordSystem σ)
    {Z : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} {D : End ℝ (FrameFields he F)}
    (hZ : IsZeroPart σ Z D) (hD : D.IsSymmetric) : Z ∈ symmOps (Lp F 2 (frameVolume e)) :=
  mem_symmOps_of_perturbed (inner_diracL hσ he isFrameChange_one)
    (fun v : FrameFields he F => smoothJet he ⟨v, v.contMDiff⟩)
    (fun d hd => eq_zero_of_forall_inner_toLp (he := he) fun v => by
      rw [← jetValue_smoothJet, hd]) fun v w => by
    rw [hZ, hZ, jetValue_smoothJet, jetValue_smoothJet, FrameFields.inner_toLp,
      FrameFields.inner_toLp, hD v w]

variable (F he) in
/-- The smooth sections as square integrable functions. -/
def toLpIsometry : FrameFields he F →ₗᵢ[ℝ] Lp F 2 (frameVolume e) where
  toFun v := v.toLp
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' _ _ := MemLp.toLp_const_smul _ _
  norm_map' v := by
    have h := FrameFields.inner_toLp v v
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h

/-- The smooth sections are dense in the square integrable functions. -/
theorem denseRange_toLpIsometry : DenseRange (toLpIsometry F he) := by
  have h : (LinearMap.range (toLpIsometry F he).toLinearMap)ᗮ = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun d hd =>
    eq_zero_of_forall_inner_toLp (he := he) fun v => by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hd _ (LinearMap.mem_range_self _ v)
  exact Submodule.dense_iff_topologicalClosure_eq_top.2
    ((Submodule.topologicalClosure_eq_top_iff).2 h)

/-- **The part of order zero exists** for the operator of a smooth system plus a bounded operator,
which need not be local. -/
theorem exists_isZeroPart {X : M → F →L[ℝ] F} (hX : Continuous X) {D P : End ℝ (FrameFields he F)}
    (hD : ∀ v, ⇑(D v) = systemApply σ X e ⇑v) {C : ℝ} (hP : ∀ v, ‖P v‖ ≤ C * ‖v‖) :
    ∃ Z, IsZeroPart σ Z (D + P) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have hn : ∀ v : FrameFields he F, ‖v.toLp‖ = ‖v‖ := (toLpIsometry F he).norm_map
  set ι := (toLpIsometry F he).toLinearMap
  have hh : Continuous (halfDivergence he σ fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hd := (continuous_diracAt (σ := σ) he (isFrameChange_one (I := I) (M := M))).clm_comp
      (continuous_const (y := ContinuousLinearMap.inl ℝ F (Fin 3 → F)))
    refine hd.congr fun p => ContinuousLinearMap.ext fun v => ?_
    simp [diracAt_apply]
  set B : C(M, F →L[ℝ] F) :=
    ⟨fun y => X y - halfDivergence he σ (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) y, hX.sub hh⟩
  refine ⟨fieldOp (frameVolume e) B + (ι ∘ₗ P).extendOfNorm ι, fun v => ?_⟩
  have h1 : (ι ∘ₗ P).extendOfNorm ι v.toLp = (P v).toLp :=
    LinearMap.extendOfNorm_eq denseRange_toLpIsometry ⟨C, fun w => by
      show ‖(P w).toLp‖ ≤ C * ‖w.toLp‖
      rw [hn, hn]
      exact hP w⟩ v
  have h2 : (D v + P v).toLp = (D v).toLp + (P v).toLp := MemLp.toLp_add _ _
  rw [perturbed_apply, jetValue_smoothJet, _root_.add_apply, h1, LinearMap.add_apply, h2,
    ← add_assoc]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (diracL he σ _ isFrameChange_one (smoothJet he ⟨v, v.contMDiff⟩))
      (fieldOp (frameVolume e) B v.toLp),
    coeFn_diracL_smoothJet (σ := σ) he isFrameChange_one ⟨v, v.contMDiff⟩,
    coeFn_fieldOp (frameVolume e) B v.toLp,
    coeFn_toLp v, coeFn_toLp (D v)] with y a1 a2 a3 a4 a5
  rw [a1, Pi.add_apply, a2, a3, a4, a5, hD]
  simp [B, diracFun, diracAt_apply, systemApply, Matrix.one_apply]

/-- **The flow between operators which a field of isometries carries to each other** is minus the
flow of the field. -/
theorem IsZeroPart.boundedFlow_eq_neg_gaugeFlow (hσ : IsCliffordSystem σ)
    {Z Z' : Lp F 2 (frameVolume e) →L[ℝ] Lp F 2 (frameVolume e)} {D D' : End ℝ (FrameFields he F)}
    (hZ : IsZeroPart σ Z D) (hZ' : IsZeroPart σ Z' D') (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    {G G' : M → F →L[ℝ] F} (hG : IsGaugeField (I := I) σ G G')
    (h : ∀ v w : FrameFields he F, (∀ y, w y = G y (v y)) → ∀ y, D' w y = G y (D v y)) :
    boundedFlow (SeibergWitten.jetValue he F) (diracL he σ _ isFrameChange_one) Z Z' =
      -gaugeFlow he isFrameChange_one hG := by
  have := completeSpace_frameSobolevJets (V := F) he
  have hcr := compactResolvent_diracL hσ he (isFrameChange_one (I := I) (M := M))
  have hi := intertwines_fieldIsometry hσ he isFrameChange_one hG
  have s0 := hZ.mem_symmOps hσ hD
  have s1 := hZ'.mem_symmOps hσ hD'
  refine boundedFlow_eq_neg_of_intertwines hcr hi s0 s1 (eq_of_forall_toLp (he := he)
    (add_mem_symmOps (hi.mem_symmOps hcr hcr) (conjOp_mem_symmOps _ s1)) s0 fun v => ?_)
  set U := gaugeIsometry he hG
  have hU : ∀ a b : FrameFields he F, (∀ y, b y = G y (a y)) → U a.toLp = b.toLp := fun a b hab =>
    Lp.ext <| by
      filter_upwards [coeFn_gaugeIsometry he hG a.toLp, coeFn_toLp a, coeFn_toLp b] with y h1 h2 h3
      rw [h1, h2, h3, hab]
  set w : FrameFields he F := .mk he (fun y => G y (v y)) (hG.smooth.clm_apply v.contMDiff)
  have hw : U v.toLp = w.toLp := hU v w fun _ => rfl
  obtain ⟨a, h1, h2⟩ := hi.map (smoothJet he ⟨v, v.contMDiff⟩)
  rw [jetValue_smoothJet, hw, ← jetValue_smoothJet] at h1
  obtain rfl := hcr.injective h1
  have h3 := hZ v
  have h4 := hZ' w
  rw [perturbed_apply, jetValue_smoothJet] at h3 h4
  rw [h2, jetValue_smoothJet, ← hU (D v) (D' w) (h v w fun _ => rfl), ← h3, map_add, map_add,
    add_assoc, add_left_cancel_iff, ← hw] at h4
  refine U.injective ?_
  rw [← h4, _root_.add_apply, map_add, conjOp_apply, U.apply_symm_apply]

end FurtherProofs.MonopoleKnot
