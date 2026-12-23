/-
Twisted functions of class `L²_1` on a manifold with two frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.Sobolev
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Near
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces.Core

/-!
# The spaces of two frames which are close

If the matrices of two frames in each other are bounded, then the spaces of twisted functions of
class `L²` and `L²_1` are the same for both, with equivalent norms.

## Main results

* `FurtherProofs.PropertyP.exists_lpEquiv`, `FurtherProofs.PropertyP.exists_equivLp`: the spaces
  `L²`.
* `FurtherProofs.PropertyP.exists_equivJets`: the spaces `L²_1`.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Measure

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {c : ℝ≥0}

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

variable {G : Type*} [Group G] [MulAction G X] {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

/-- Twisted functions of class `L²` for another measure. -/
theorem exists_changeLp (hν : ν ≤ (c : ℝ≥0∞) • μ) (hc : 1 ≤ c) :
    ∃ T : TwistedLp s W₀ 2 μ →L[ℝ] TwistedLp s W₀ 2 ν, (∀ F, ‖T F‖ ≤ c * ‖F‖) ∧
      ∀ F, (T F).1 =ᵐ[ν] F.1 := by
  obtain ⟨T, hT, hT'⟩ := exists_lpMap hν hc (B := fun _ => ContinuousLinearMap.id ℝ W)
    aestronglyMeasurable_const (b := 1) fun _ => ContinuousLinearMap.norm_id_le
  have h1 : ∀ F : TwistedLp s W₀ 2 μ, T F.1 ∈ twistedLp s W₀ 2 ν := by
    rintro ⟨F, F', hF, hF'⟩
    exact ⟨F', (hT' F).trans ((Measure.absolutelyContinuous_of_le_smul hν).ae_le hF), hF'⟩
  exact ⟨(T.comp (Submodule.subtypeL _)).codRestrict _ h1,
    fun F => (hT F.1).trans_eq (by rw [NNReal.coe_one, one_mul]; rfl), fun F => hT' F.1⟩

/-- **The spaces of twisted functions of class `L²`** for two equivalent measures. -/
theorem exists_equivLp (hν : ν ≤ (c : ℝ≥0∞) • μ) (hμ : μ ≤ (c : ℝ≥0∞) • ν) (hc : 1 ≤ c) :
    ∃ T : TwistedLp s W₀ 2 μ ≃L[ℝ] TwistedLp s W₀ 2 ν, (∀ F, ‖T F‖ ≤ c * ‖F‖) ∧
      (∀ F, ‖T.symm F‖ ≤ c * ‖F‖) ∧ ∀ F, (T F).1 =ᵐ[ν] F.1 := by
  obtain ⟨T, hT, hT'⟩ := exists_changeLp (s := s) (W₀ := W₀) hν hc
  obtain ⟨S, hS, hS'⟩ := exists_changeLp (s := s) (W₀ := W₀) hμ hc
  exact ⟨.equivOfInverse T S
    (fun F => Subtype.ext (Lp.ext ((hS' (T F)).trans
      ((Measure.absolutelyContinuous_of_le_smul hμ).ae_le (hT' F)))))
    fun F => Subtype.ext (Lp.ext ((hT' (S F)).trans
      ((Measure.absolutelyContinuous_of_le_smul hν).ae_le (hS' F)))), hT, hS, hT'⟩

end Measure

section JetTurn

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- A matrix acting on the derivatives of a jet. -/
def jetTurn (R : Matrix (Fin 4) (Fin 4) ℝ) : V × (Fin 4 → V) →L[ℝ] V × (Fin 4 → V) :=
  (ContinuousLinearMap.fst ℝ V (Fin 4 → V)).prod (.pi fun i =>
    ∑ j, R i j • (ContinuousLinearMap.proj j).comp (.snd ℝ V (Fin 4 → V)))

theorem jetTurn_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (v : V × (Fin 4 → V)) :
    jetTurn V R v = (v.1, fun i => ∑ j, R i j • v.2 j) := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp [jetTurn]

theorem jetTurn_mul (R S : Matrix (Fin 4) (Fin 4) ℝ) (v : V × (Fin 4 → V)) :
    jetTurn V (R * S) v = jetTurn V R (jetTurn V S v) := by
  simp only [jetTurn_apply, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
  refine Prod.ext rfl (funext fun i => ?_)
  dsimp only
  rw [Finset.sum_comm]

theorem norm_jetTurn_le {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : ∀ i j, |R i j| ≤ 2) :
    ‖jetTurn V R‖ ≤ 8 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  rw [jetTurn_apply]
  refine norm_prod_le_iff.2 ⟨(norm_fst_le v).trans (by linarith [norm_nonneg v]),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  dsimp only
  refine (norm_sum_le_of_le _ fun j _ => ?_).trans_eq
    (by simp; ring : ∑ _j : Fin 4, 2 * ‖v‖ = 8 * ‖v‖)
  rw [norm_smul]
  exact mul_le_mul (hR i j) ((norm_le_pi_norm v.2 j).trans (norm_snd_le v)) (norm_nonneg _)
    zero_le_two

end JetTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {δ : ℝ}

/-- Twisted functions of class `L²_1` for another frame. -/
theorem exists_changeJets (ht : IsTwist e q) (ht' : IsTwist f q)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hν : frameVolume f ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume e)
    (hR : ∀ x i j, |frameMatrix he f x i j| ≤ 2) :
    ∃ T : TwistedJets r V₀ he →L[ℝ] TwistedJets r V₀ hf, (∀ J, ‖T J‖ ≤ 512 * ‖J‖) ∧
      ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x => jetTurn V (frameMatrix he f x) (J.1.1 x) := by
  have := FiniteDimensional.complete ℝ V
  have hac : frameVolume f ≪ frameVolume e := Measure.absolutelyContinuous_of_le_smul hν
  have hc : Continuous fun x => jetTurn V (frameMatrix he f x) := by
    refine continuous_clm_apply.2 fun v => ?_
    simp only [jetTurn_apply]
    exact continuous_const.prodMk (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      (contMDiff_frameMatrix he hf i j).continuous.smul continuous_const)
  obtain ⟨T, hT, hT'⟩ := exists_lpMap hν (by norm_num) hc.aestronglyMeasurable (b := 8)
    fun x => norm_jetTurn_le (hR x)
  have h1 : ∀ J : ↥(frameSobolevJets V he), T J.1 ∈ frameSobolevJets V hf := fun J i => by
    refine (IsWeakFrameDeriv.of_frames he hf J.2 i).congr ?_ ?_
    all_goals
      filter_upwards [hT' J.1] with x hx
      rw [hx, jetTurn_apply]
  have h2 : ∀ J : TwistedJets r V₀ he, (⟨T J.1.1, h1 J.1⟩ : ↥(frameSobolevJets V hf)) ∈
      twistedJets r V₀ hf := by
    rintro ⟨J, J', hJ, hJ'⟩
    refine ⟨fun x => jetTurn V (frameMatrix he f x) (J' x), ?_, fun x => ?_, fun g x => ?_⟩
    · filter_upwards [hT' J.1, hac.ae_le hJ] with x h3 h4
      rw [← h4]
      exact h3
    · obtain ⟨h3, h4⟩ := mem_jetSubspace.1 (hJ'.mem x)
      rw [jetTurn_apply]
      refine mem_jetSubspace.2 ⟨h3, fun i => ?_⟩
      dsimp only
      exact V₀.sum_mem fun j _ => V₀.smul_mem _ (h4 j)
    · simp only [hJ'.smul, jetTurn_apply, jetAction_apply, ht.frameMatrix_smul ht' he, map_sum,
        map_smul]
  refine ⟨((T.comp ((Submodule.subtypeL _).comp (Submodule.subtypeL _))).codRestrict _
    fun J => h1 J.1).codRestrict _ h2, fun J => (hT J.1.1).trans_eq ?_, fun J => hT' J.1.1⟩
  norm_num
  rfl

/-- **The spaces of twisted functions of class `L²_1`** for two frames. -/
theorem exists_equivJets (ht : IsTwist e q) (ht' : IsTwist f q)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ)
    (hν : frameVolume f ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume e)
    (hμ : frameVolume e ≤ ((64 : ℝ≥0) : ℝ≥0∞) • frameVolume f)
    (hR : ∀ x i j, |frameMatrix he f x i j| ≤ 2) (hR' : ∀ x i j, |frameMatrix hf e x i j| ≤ 2) :
    ∃ T : TwistedJets r V₀ he ≃L[ℝ] TwistedJets r V₀ hf, (∀ J, ‖T J‖ ≤ 512 * ‖J‖) ∧
      (∀ J, ‖T.symm J‖ ≤ 512 * ‖J‖) ∧
      ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x => jetTurn V (frameMatrix he f x) (J.1.1 x) := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨T, hT, hT'⟩ := exists_changeJets (r := r) (V₀ := V₀) ht ht' he hf hν hR
  obtain ⟨S, hS, hS'⟩ := exists_changeJets (r := r) (V₀ := V₀) ht' ht hf he hμ hR'
  have h1 : ∀ v : V × (Fin 4 → V), jetTurn V 1 v = v := fun v => by
    simp [jetTurn_apply, Matrix.one_apply]
  refine ⟨.equivOfInverse T S (fun J => Subtype.ext (Subtype.ext (Lp.ext ?_)))
    fun J => Subtype.ext (Subtype.ext (Lp.ext ?_)), hT, hS, hT'⟩
  · filter_upwards [hS' (T J), (Measure.absolutelyContinuous_of_le_smul hμ).ae_le (hT' J)]
      with x h2 h3
    rw [h2, h3, ← jetTurn_mul, frameMatrix_mul_symm hf he, h1]
  · filter_upwards [hT' (S J), (Measure.absolutelyContinuous_of_le_smul hν).ae_le (hS' J)]
      with x h2 h3
    rw [h2, h3, ← jetTurn_mul, frameMatrix_mul_symm he hf, h1]

/-- The spaces of twisted functions of class `L²_1` for two frames which are close. -/
theorem IsFrameNear.exists_equivJets {K : Set M} (h : IsFrameNear he f K δ) (hδ : δ ≤ 1 / 8)
    (ht : IsTwist e q) (ht' : IsTwist f q) (hf : IsLocalFrameOn I E ∞ f univ) :
    ∃ T : TwistedJets r V₀ he ≃L[ℝ] TwistedJets r V₀ hf, (∀ J, ‖T J‖ ≤ 512 * ‖J‖) ∧
      (∀ J, ‖T.symm J‖ ≤ 512 * ‖J‖) ∧
      ∀ J, (T J).1.1 =ᵐ[frameVolume f] fun x => jetTurn V (frameMatrix he f x) (J.1.1 x) :=
  PropertyP.exists_equivJets ht ht' he hf (h.frameVolume_le hf hδ) (h.frameVolume_ge hf hδ)
    (fun x i j => ((h.isNearOne x).abs_apply_le i j).trans (by linarith))
    fun x i j => ((h.isNearOne_symm hf hδ x).abs_apply_le i j).trans (by linarith)

omit [SigmaCompactSpace M] [T2Space M] in
/-- Jets of smooth functions for another frame. -/
theorem IsSmoothJet.of_jetTurn {J : TwistedJets r V₀ he} {J' : TwistedJets r V₀ hf} {w : M → V}
    (hw : IsSmoothJet J w) (hac : frameVolume f ≪ frameVolume e)
    (h : J'.1.1 =ᵐ[frameVolume f] fun x => jetTurn V (frameMatrix he f x) (J.1.1 x)) :
    IsSmoothJet J' w where
  contMDiff := hw.contMDiff
  isCarried := hw.isCarried
  ae_eq := by
    filter_upwards [h, hac.ae_le hw.ae_eq] with x h1 h2
    rw [h1, h2, jetTurn_apply]
    exact Prod.ext rfl (funext fun i => (frameDeriv_eq_sum_frameMatrix_smul he f i w x).symm)

end FurtherProofs.PropertyP
