/-
Symmetric operators of Dirac type on the twisted functions of a closed framed manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core
import Canon.Lemmas.FurtherProofs.PropertyP.Index.GroupMap
import Canon.Lemmas.FurtherProofs.PropertyP.Index.Restriction

/-!
# The symmetric operator on twisted functions

On a closed manifold with a frame of three vector fields a Clifford system gives a symmetric
operator.  If it is compatible with the group of a twist, the twisted functions reduce the operator,
and its restriction to them has compact resolvent.

## Main definitions

* `FurtherProofs.PropertyP.twistedDirac`: the operator on twisted functions.

## Main results

* `FurtherProofs.PropertyP.isReducing_diracL`: the twisted functions reduce the operator.
* `FurtherProofs.PropertyP.compactResolvent_twistedDirac`: compact resolvent.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open SpectralFlow FarTopology.InstantonClosed
open SeibergWitten (jetValue coeFn_jetValue)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {σ : Fin 3 → V →L[ℝ] V}

omit [T2Space N] in
/-- The operator of Dirac type commutes with the group. -/
theorem exists_diracL_groupMap (ht : IsTwist e q) (hσ : ∀ k g v, σ k (r g v) = r g (σ k v)) (g : G)
    (J : ↥(frameSobolevJets V he)) :
    ∃ K, jetValue he V K = groupMap ht r g (jetValue he V J) ∧
      diracL he σ _ isFrameChange_one K = groupMap ht r g (diracL he σ _ isFrameChange_one J) := by
  obtain ⟨K, hK⟩ := exists_groupJet ht r g J
  have hqm := (ht.measurePreserving g).quasiMeasurePreserving
  refine ⟨K, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [coeFn_jetValue he K, hK, coeFn_groupMap ht r g (jetValue he V J),
      hqm.ae (coeFn_jetValue he J)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  · filter_upwards [coeFn_diracL (σ := σ) he isFrameChange_one K, hK,
      coeFn_groupMap ht r g (diracL he σ _ isFrameChange_one J),
      hqm.ae (coeFn_diracL (σ := σ) he isFrameChange_one J)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, diracAt_apply, ← Prod.mk.eta (p := J.1 (g • x)), diracAt_apply]
    simp [halfDivergence, hσ, ht.frameDivergence_smul, frameDeriv_fun_const]

/-- The part of order zero of the operator of Dirac type. -/
def halfField (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → V →L[ℝ] V) (x : N) : V →L[ℝ] V :=
  ∑ k, (1 / 2 * frameDivergence he k x) • σ k

omit [T2Space N] [FiniteDimensional ℝ V] in
theorem memLp_top_halfField (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → V →L[ℝ] V) :
    MemLp (halfField he σ) ∞ (frameVolume e) := by
  have := SeibergWitten.secondCountableTopology_of_compact he
  have hc : Continuous (halfField he σ) := continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_frameDivergence he k)).smul continuous_const
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact memLp_top_of_bound hc.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

omit [T2Space N] in
/-- The operator in terms of its principal part. -/
theorem diracL_eq (he : IsLocalFrameOn I E ∞ e univ) (σ : Fin 3 → V →L[ℝ] V)
    (J : ↥(frameSobolevJets V he)) : diracL he σ _ isFrameChange_one J =
      diracOperator he σ 0 J + fieldMulL (frameVolume e) (halfField he σ)
        (memLp_top_halfField he σ) (jetValue he V J) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_diracL (σ := σ) he isFrameChange_one J,
    Lp.coeFn_add (diracOperator he σ 0 J)
    (fieldMulL (frameVolume e) (halfField he σ) (memLp_top_halfField he σ) (jetValue he V J)),
    coeFn_diracOperator_zero (γ := σ) J, coeFn_fieldMulL (memLp_top_halfField he σ)
    (jetValue he V J), coeFn_jetValue he J] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, ← Prod.mk.eta (p := J.1 x), diracAt_apply]
  simp [halfDivergence, halfField, frameDeriv_fun_const, Matrix.one_apply, Finset.smul_sum,
    smul_smul]

omit [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
/-- The part of order zero is compatible with the actions. -/
theorem isTwistedField_halfField (ht : IsTwist e q) (h : IsTwistedSymbol σ r V₀ r V₀)
    (he : IsLocalFrameOn I E ∞ e univ) : IsTwistedField (halfField he σ) r V₀ r V₀ where
  mem x v hv := by
    rw [halfField, FunLike.coe_sum, Finset.sum_apply]
    exact V₀.sum_mem fun k _ => V₀.smul_mem _ ((h.mem_iff k _).2 hv)
  smul g x v := by
    have := FiniteDimensional.complete ℝ E
    simp only [halfField, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, h.map_map,
      ht.frameDivergence_smul, map_sum, map_smul]

omit [T2Space N] in
/-- **The twisted functions reduce the operator.** -/
theorem isReducing_diracL [Fintype G] (ht : IsTwist e q) (h : IsTwistedSymbol σ r V₀ r V₀)
    (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ) :
    IsReducing (jetValue he V) (diracL he σ _ isFrameChange_one)
      (twistedLp r V₀ 2 (frameVolume e)) (twistedLp r V₀ 2 (frameVolume e)) := by
  intro J
  set B := fieldMulL (frameVolume e) (halfField he σ) (memLp_top_halfField he σ)
  have hB : ∀ f ∈ twistedLp r V₀ 2 (frameVolume e), B f ∈ twistedLp r V₀ 2 (frameVolume e) :=
    fun f hf => (twistedField (frameVolume e) (halfField he σ) (memLp_top_halfField he σ)
      (isTwistedField_halfField ht h he) ⟨f, hf⟩).2
  have hBs : ∀ f w, ⟪B f, w⟫ = -⟪f, B w⟫ := fun f w => by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fieldMulL (memLp_top_halfField he σ) f,
      coeFn_fieldMulL (memLp_top_halfField he σ) w] with x h1 h2
    rw [h1, h2]
    simp only [halfField, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, sum_inner,
      inner_sum, real_inner_smul_left, real_inner_smul_right, hσ.skew, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨J', h1, h2, h3, h4⟩ := isReducing_twistedLp ht h (he := he) J
  refine ⟨J', h1, h2, ?_, ?_⟩
  · rw [diracL_eq]
    exact Submodule.add_mem _ h3 (hB _ h1)
  · rw [diracL_eq, diracL_eq he σ J', add_sub_add_comm]
    refine Submodule.add_mem _ h4 ((Submodule.mem_orthogonal' _ _).2 fun w hw => ?_)
    show ⟪B _ - B _, w⟫ = 0
    rw [← map_sub B, hBs, (Submodule.mem_orthogonal' _ _).1 h2 _ (hB w hw), neg_zero]

/-- The symmetric operator of Dirac type on the twisted functions of a closed manifold. -/
def twistedDirac [Fintype G] (ht : IsTwist e q) (h : IsTwistedSymbol σ r V₀ r V₀)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedLp r V₀ 2 (frameVolume e)) :=
  twistedOperator ht h he (twistedField (frameVolume e) (halfField he σ) (memLp_top_halfField he σ)
    (isTwistedField_halfField ht h he))

/-- It is the restriction of the operator on all functions. -/
theorem coe_twistedDirac [Fintype G] (ht : IsTwist e q) (h : IsTwistedSymbol σ r V₀ r V₀)
    (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(twistedJets r V₀ he)) :
    (twistedDirac ht h he J : Lp V 2 (frameVolume e)) = diracL he σ _ isFrameChange_one J := by
  rw [diracL_eq]
  exact coe_twistedOperator ht h J

/-- It has compact resolvent. -/
theorem compactResolvent_twistedDirac [Fintype G] (ht : IsTwist e q)
    (h : IsTwistedSymbol σ r V₀ r V₀) (hσ : IsCliffordSystem σ) (he : IsLocalFrameOn I E ∞ e univ) :
    SpectralFlow.CompactResolvent (twistedValue r V₀ he) (twistedDirac ht h he) := by
  have := completeSpace_frameSobolevJets (V := V) he
  exact (isReducing_diracL ht h hσ he).compactResolvent
    (compactResolvent_diracL hσ he isFrameChange_one) (mem_twistedJets_iff ht h.source)
    (fun _ => rfl) (coe_twistedDirac ht h he)

omit [T2Space N] in
/-- A constant map of the values which carries one symbol to another carries the operators along. -/
theorem exists_diracL_const {σ' : Fin 3 → V →L[ℝ] V} (L : V →L[ℝ] V)
    (hL : ∀ k v, σ' k (L v) = L (σ k v)) (J : ↥(frameSobolevJets V he)) :
    ∃ K, jetValue he V K = L.compLpL 2 (frameVolume e) (jetValue he V J) ∧
      diracL he σ' _ isFrameChange_one K =
        L.compLpL 2 (frameVolume e) (diracL he σ _ isFrameChange_one J) := by
  have hF : MemLp (fun x => ((L (J.1 x).1, fun i => L ((J.1 x).2 i)) : V × (Fin 3 → V))) 2
      (frameVolume e) := ((jetAction (ι := Fin 3) (fun _ : Unit => L) ()).comp_memLp'
        (Lp.memLp J.1) :)
  have hK := sobolevJetOf_ae he _ hF fun i => (J.2 i).clm_comp L
  set K := sobolevJetOf he _ hF fun i => (J.2 i).clm_comp L
  refine ⟨K, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [coeFn_jetValue he K, hK, L.coeFn_compLp (jetValue he V J),
      coeFn_jetValue he J] with x h1 h2 h3 h4
    exact h1.trans (Eq.trans (by rw [h2, h4]) h3.symm)
  · filter_upwards [coeFn_diracL (σ := σ') he isFrameChange_one K, hK,
      L.coeFn_compLp (diracL he σ _ isFrameChange_one J),
      coeFn_diracL (σ := σ) he isFrameChange_one J] with x h1 h2 h3 h4
    refine h1.trans (Eq.trans ?_ h3.symm)
    rw [h2, h4, diracAt_apply, ← Prod.mk.eta (p := J.1 x), diracAt_apply]
    simp [halfDivergence, hL]

omit [T2Space N] in
/-- A constant isometry of the values which carries one symbol to another intertwines the
operators. -/
theorem exists_intertwines_const {σ' : Fin 3 → V →L[ℝ] V} (S : V ≃ₗᵢ[ℝ] V)
    (hS : ∀ k v, σ' k (S v) = S (σ k v)) (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ U : Lp V 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp V 2 (frameVolume e),
      (∀ f, U f =ᵐ[frameVolume e] fun x => S (f x)) ∧
      Intertwines (jetValue he V) (diracL he σ _ isFrameChange_one) (jetValue he V)
        (diracL he σ' _ isFrameChange_one) U 0 := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  set U : Lp V 2 (frameVolume e) ≃ₗᵢ[ℝ] Lp V 2 (frameVolume e) :=
    fieldIsometry (frameVolume e) ⟨fun _ => S.toContinuousLinearEquiv, continuous_const⟩
      ⟨fun _ => S.symm.toContinuousLinearEquiv, continuous_const⟩ (fun _ v => S.norm_map v)
      fun _ v => S.apply_symm_apply v
  have hU : ∀ f, U f =ᵐ[frameVolume e] fun x => S (f x) := fun f =>
    coeFn_fieldOp (frameVolume e) _ f
  have hU' : ∀ f, U f = (S.toContinuousLinearEquiv : V →L[ℝ] V).compLpL 2 (frameVolume e) f :=
    fun f => Lp.ext ((hU f).trans
      (ContinuousLinearMap.coeFn_compLp' (S.toContinuousLinearEquiv : V →L[ℝ] V) f).symm)
  have hS' : ∀ k v, σ k (S.symm v) = S.symm (σ' k v) := fun k v => by
    rw [← S.symm_apply_apply (σ k (S.symm v)), ← hS, S.apply_symm_apply]
  refine ⟨U, hU, fun J => ?_, fun K => ?_⟩
  · obtain ⟨K, h1, h2⟩ := exists_diracL_const (he := he) (S.toContinuousLinearEquiv : V →L[ℝ] V)
      hS J
    exact ⟨K, h1.trans (hU' _).symm, by rw [_root_.zero_apply, add_zero, h2, hU']⟩
  · obtain ⟨J, h1, -⟩ := exists_diracL_const (he := he)
      (S.symm.toContinuousLinearEquiv : V →L[ℝ] V) hS' K
    refine ⟨J, Lp.ext ?_⟩
    filter_upwards [hU (jetValue he V J), ContinuousLinearMap.coeFn_compLp
      (S.symm.toContinuousLinearEquiv : V →L[ℝ] V) (jetValue he V K)] with x h2 h3
    rw [h2, h1]
    exact ((congrArg S h3).trans (S.apply_symm_apply _)).symm

end FurtherProofs.PropertyP
