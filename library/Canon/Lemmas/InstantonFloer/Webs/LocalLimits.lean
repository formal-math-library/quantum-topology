/-
Linear differential equations with coefficients of class `L²_k`.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevSections
import Canon.Lemmas.InstantonFloer.Webs.SobolevConnections
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# Parallel functions with coefficients of class `L²_k`

A bounded function `τ` of three variables solves linear equations for its partial derivatives.  Let
their coefficients be of class `L²_k`, for a `k ≥ 3`.  Then the derivative of `τ` is of class `L²_k`
too.  This is deduced from the case of four variables, with functions which do not depend on one of
them.

## Main results

* `InstantonWeb.IsLocalLimit.clm`, `InstantonWeb.IsLocalLimit.add`: linear maps and sums.
* `InstantonWeb.exists_isLocalLimit_fderiv`: **parallel functions.**
-/

open scoped ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory DiracSystem
open FarTopology.Excision

noncomputable section

namespace InstantonWeb

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Limits

variable {n k : ℕ}

/-- Squares tend to zero exactly if the numbers do. -/
private theorem tendsto_sq_iff {ι : Type*} {l : Filter ι} {x : ι → ℝ≥0∞} :
    Tendsto (fun m => x m ^ 2) l (𝓝 0) ↔ Tendsto x l (𝓝 0) := by
  refine ⟨fun h => ?_, fun h => by simpa using ENNReal.Tendsto.pow h (n := 2)⟩
  have h1 := h.ennrpow_const (1 / 2)
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h1
  norm_num at h1
  exact h1

/-- **Convergence to zero in `L²_k`**: the sum of the squares of the norms of the derivatives. -/
theorem tendsto_sum_lintegral_iff {ι : Type*} {l : Filter ι} {C : Set (Coord n)}
    {v : ι → Coord n → F} :
    Tendsto (fun m => ∑ j ∈ Finset.range (k + 1), ∫⁻ x in C, ‖iteratedFDeriv ℝ j (v m) x‖ₑ ^ 2) l
      (𝓝 0) ↔ ∀ j ≤ k, Tendsto (fun m =>
        eLpNorm (iteratedFDeriv ℝ j (v m)) 2 (volume.restrict C)) l (𝓝 0) := by
  have h1 (j : ℕ) (m : ι) : ∫⁻ x in C, ‖iteratedFDeriv ℝ j (v m) x‖ₑ ^ 2 =
      eLpNorm (iteratedFDeriv ℝ j (v m)) 2 (volume.restrict C) ^ 2 :=
    (FurtherProofs.PropertyP.eLpNorm_pow_eq_lintegral _ _ 2).symm
  simp only [h1]
  refine ⟨fun h j hj => tendsto_sq_iff.1 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h (fun _ => zero_le) fun m => Finset.single_le_sum
      (f := fun j => eLpNorm (iteratedFDeriv ℝ j (v m)) 2 (volume.restrict C) ^ 2)
        (fun _ _ => zero_le) (Finset.mem_range_succ_iff.2 hj)), fun h => ?_⟩
  simpa using tendsto_finsetSum (Finset.range (k + 1)) fun j hj =>
    tendsto_sq_iff.2 (h j (Finset.mem_range_succ_iff.1 hj))

/-- The derivatives of a smooth function on an open set are continuous. -/
private theorem continuousOn_iteratedFDeriv {O : Set (Coord n)} (hO : IsOpen O) {v : Coord n → F}
    (hv : ContDiffOn ℝ ∞ v O) (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j v) O :=
  (hv.continuousOn_iteratedFDerivWithin (mod_cast le_top) hO.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm

variable {O : Set (Coord n)} (hO : IsOpen O) {f f' : ℕ → Coord n → F} {u u' : Coord n → F}
  (h : IsLocalLimit O k f u)
include hO h

/-- Images of limits under linear maps. -/
theorem IsLocalLimit.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    IsLocalLimit O k (fun m x => L (f m x)) fun x => L (u x) where
  contDiffOn m := L.contDiff.comp_contDiffOn (h.contDiffOn m)
  tendsto_apply hx := (L.continuous.tendsto _).comp (h.tendsto_apply hx)
  tendsto_sub {C} hC hCO j hj := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) (h.tendsto_sub hC hCO j hj)
        (.inr ENNReal.ofReal_ne_top)).trans_eq (by simp)) (fun _ => zero_le) fun m => ?_
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_restrict_of_forall_mem hC.measurableSet
      fun x hx => ?_) 2
    have h1 : ContDiffAt ℝ ∞ (f m.1 - f m.2) x :=
      ((h.contDiffOn m.1).sub (h.contDiffOn m.2)).contDiffAt (hO.mem_nhds (hCO hx))
    have h2 : ((fun x => L (f m.1 x)) - fun x => L (f m.2 x)) = L ∘ (f m.1 - f m.2) :=
      funext fun x => (map_sub L _ _).symm
    rw [h2, L.iteratedFDeriv_comp_left h1 (mod_cast le_top)]
    exact L.norm_compContinuousMultilinearMap_le _

/-- Sums of limits. -/
theorem IsLocalLimit.add (h' : IsLocalLimit O k f' u') :
    IsLocalLimit O k (fun m => f m + f' m) (u + u') where
  contDiffOn m := (h.contDiffOn m).add (h'.contDiffOn m)
  tendsto_apply hx := (h.tendsto_apply hx).add (h'.tendsto_apply hx)
  tendsto_sub {C} hC hCO j hj := by
    have h1 (m : ℕ × ℕ) := (h.contDiffOn m.1).sub (h.contDiffOn m.2)
    have h2 (m : ℕ × ℕ) := (h'.contDiffOn m.1).sub (h'.contDiffOn m.2)
    have hm {v : Coord n → F} (hv : ContDiffOn ℝ ∞ v O) :
        AEStronglyMeasurable (iteratedFDeriv ℝ j v) (volume.restrict C) :=
      ((continuousOn_iteratedFDeriv hO hv j).mono hCO).aestronglyMeasurable_of_isCompact hC
        hC.measurableSet
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (((h.tendsto_sub hC hCO j hj).add (h'.tendsto_sub hC hCO j hj)).trans_eq (by simp))
        (fun _ => zero_le) fun m => ?_
    refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem hC.measurableSet fun x hx => ?_)).trans_le
      (eLpNorm_add_le (hm (h1 m)) (hm (h2 m)) one_le_two)
    rw [add_sub_add_comm]
    exact iteratedFDeriv_add_apply
      (((h1 m).contDiffAt (hO.mem_nhds (hCO hx))).of_le (mod_cast le_top))
        (((h2 m).contDiffAt (hO.mem_nhds (hCO hx))).of_le (mod_cast le_top))

end Limits

/-- The place of a point of `ℝ⁴`. -/
private def place : Coord 4 →L[ℝ] Coord 3 :=
  (ContinuousLinearMap.snd ℝ ℝ (Coord 3)).comp timeSpaceCLM

private theorem norm_place_le (z : Coord 4) : ‖place z‖ ≤ ‖z‖ :=
  ((norm_snd_le (timeSpaceCLM z)).trans
    (timeSpaceCLM.le_of_opNorm_le norm_timeSpaceCLM_le z)).trans_eq (one_mul _)

/-- The points of `ℝ³` at the time zero. -/
private def slice : Coord 3 →ₗᵢ[ℝ] Coord 4 where
  toFun := timeCons 0
  map_add' x y := PiLp.ext fun k => by cases k using Fin.cases <;> simp [timeCons]
  map_smul' c x := PiLp.ext fun k => by cases k using Fin.cases <;> simp [timeCons]
  norm_map' x := by simp [EuclideanSpace.norm_eq, timeCons, Fin.sum_univ_succ]

/-- Linear maps on `ℝ³` as linear maps on `ℝ⁴`. -/
private def pull : (Coord 3 →L[ℝ] F) →ₗᵢ[ℝ] Coord 4 →L[ℝ] F where
  toFun T := T.comp place
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' T := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_place_le z) (norm_nonneg _)))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      ((T.comp place).le_opNorm (slice x)).trans_eq (congrArg (_ * ·) (slice.norm_map x)))

/-- Maps with values in the linear maps on `ℝ³`. -/
private def pullMap : (F →L[ℝ] Coord 3 →L[ℝ] F) →ₗᵢ[ℝ] F →L[ℝ] Coord 4 →L[ℝ] F where
  toLinearMap := (ContinuousLinearMap.compL ℝ F (Coord 3 →L[ℝ] F) (Coord 4 →L[ℝ] F)
    pull.toContinuousLinearMap).toLinearMap
  norm_map' T := by
    have h := LinearIsometry.norm_toContinuousLinearMap_comp (pull (F := F)) (g := T)
    exact h

/-- The derivatives of a function which does not depend on the time. -/
private theorem norm_iteratedFDeriv_place {u : Coord 3 → F} {O : Set (Coord 3)} (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ u O) (j : ℕ) {z : Coord 4} (hz : spacePart z ∈ O) :
    ‖iteratedFDeriv ℝ j (fun z => u (spacePart z)) z‖ = ‖iteratedFDeriv ℝ j u (spacePart z)‖ := by
  have hO' : IsOpen (place ⁻¹' O) := hO.preimage place.continuous
  have h1 : iteratedFDeriv ℝ j (fun z => u (spacePart z)) z =
      (iteratedFDeriv ℝ j u (spacePart z)).compContinuousLinearMap fun _ => place := by
    rw [← iteratedFDerivWithin_of_isOpen j hO' hz, ← iteratedFDerivWithin_of_isOpen j hO hz]
    exact place.iteratedFDerivWithin_comp_right hu hO.uniqueDiffOn hO'.uniqueDiffOn hz
      (mod_cast le_top)
  rw [h1]
  set T := iteratedFDeriv ℝ j u (spacePart z)
  refine le_antisymm (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_)
    (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_)
  · exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun _ _ => norm_nonneg _) fun i _ => norm_place_le (v i)) (norm_nonneg _))
  · refine ((T.compContinuousLinearMap fun _ => place).le_opNorm fun i => slice (v i)).trans_eq ?_
    simp only [slice.norm_map]

/-- The integral of a function which does not depend on the time. -/
private theorem lintegral_place {f : Coord 3 → ℝ≥0∞} {C : Set (Coord 3)}
    (hf : AEMeasurable f (volume.restrict C)) (T : Set ℝ) :
    ∫⁻ z in {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ C}, f (spacePart z) =
      volume T * ∫⁻ x in C, f x := by
  have h1 : MeasurableEmbedding fun z : Coord 4 => (z 0, spacePart z) :=
    (LinearMap.isClosedEmbedding_of_injective (f := timeSpaceCLM.toLinearMap)
      (LinearMap.ker_eq_bot.2 fun z w h => (timeCons_spacePart z).symm.trans
        ((congrArg (fun p : ℝ × Coord 3 => timeCons p.1 p.2) h).trans
          (timeCons_spacePart w)))).measurableEmbedding
  refine (measurePreserving_timeSpace.setLIntegral_comp_preimage_emb h1 (fun p => f p.2)
    (T ×ˢ C)).trans ?_
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using lintegral_prod_mul (f := fun _ : ℝ => 1) (μ := volume.restrict T)
    aemeasurable_const hf

/-- The norms of a function which does not depend on the time. -/
private theorem normSq_place {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →ₗᵢ[ℝ] G)
    {u : Coord 3 → F} {O C : Set (Coord 3)} (hO : IsOpen O) (hC : MeasurableSet C) (hCO : C ⊆ O)
    (hu : ContDiffOn ℝ ∞ u O) {T : Set ℝ} (hT : MeasurableSet T) (k : ℕ) :
    normSq 0 k {z | z 0 ∈ T ∧ spacePart z ∈ C} (fun z => L (u (spacePart z))) =
      volume T * ∑ j ∈ Finset.range (k + 1), ∫⁻ x in C, ‖iteratedFDeriv ℝ j u x‖ₑ ^ 2 := by
  rw [SobolevLimits.normSq_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← lintegral_place ((((continuousOn_iteratedFDeriv hO hu j).mono hCO).enorm.aemeasurable
    hC).pow_const 2) T]
  refine setLIntegral_congr_fun (measurePreserving_timeSpace.measurable (hT.prod hC)) fun z hz => ?_
  have h1 : ContDiffAt ℝ ∞ (fun z => u (spacePart z)) z :=
    (hu.contDiffAt (hO.mem_nhds (hCO hz.2))).comp z place.contDiff.contDiffAt
  have h2 := (L.norm_iteratedFDeriv_comp_left h1 (i := j) (mod_cast le_top)).trans
    (norm_iteratedFDeriv_place hO hu j (hCO hz.2))
  simp only [← ofReal_norm]
  exact congrArg (ENNReal.ofReal · ^ 2) h2

set_option maxSynthPendingDepth 3 in
/-- The case of one equation for the derivative. -/
private theorem exists_isLocalLimit_of_fderiv_eq [FiniteDimensional ℝ F] {k : ℕ} (hk : 3 ≤ k)
    {O : Set (Coord 3)} (hO : IsOpen O) {τ : Coord 3 → F} (hτ : ContDiffOn ℝ 1 τ O)
    (h1 : ∀ x ∈ O, ‖τ x‖ ≤ 1) {P : ℕ → Coord 3 → F →L[ℝ] Coord 3 →L[ℝ] F}
    {p : Coord 3 → F →L[ℝ] Coord 3 →L[ℝ] F} (h : IsLocalLimit O k P p)
    (hd : ∀ x ∈ O, fderiv ℝ τ x = p x (τ x)) : ∃ f, IsLocalLimit O k f (fderiv ℝ τ) := by
  set Q : Coord 4 → F := fun z => O.indicator τ (spacePart z)
  have hQ1 {z : Coord 4} (hz : spacePart z ∈ O) : Q z = τ (spacePart z) := indicator_of_mem hz _
  have hΩ : IsOpen (place ⁻¹' O) := hO.preimage place.continuous
  have hQ2 : ContDiffOn ℝ 1 Q (place ⁻¹' O) :=
    (hτ.comp place.contDiff.contDiffOn fun z hz => hz).congr fun z hz => hQ1 hz
  have hQd {z : Coord 4} (hz : spacePart z ∈ O) :
      fderiv ℝ Q z = pullMap (p (spacePart z)) (Q z) := by
    have h2 : Q =ᶠ[𝓝 z] τ ∘ place := eventually_of_mem (hΩ.mem_nhds hz) fun w hw => hQ1 hw
    have h3 := (((hτ.contDiffAt (hO.mem_nhds hz)).differentiableAt
      one_ne_zero).hasFDerivAt.comp z place.hasFDerivAt).fderiv
    rw [h2.fderiv_eq, hQ1 hz]
    exact h3.trans (congrArg (fun T : Coord 3 →L[ℝ] F => T.comp place) (hd _ hz))
  have hQ : LocallyIntegrable Q := by
    have h2 : AEStronglyMeasurable ((place ⁻¹' O).indicator Q) :=
      (aestronglyMeasurable_indicator_iff hΩ.measurableSet).2
        (hQ2.continuousOn.aestronglyMeasurable hΩ.measurableSet)
    have h3 : (place ⁻¹' O).indicator Q = Q := indicator_eq_self.2 fun z hz => by
      by_contra h
      exact hz (indicator_of_notMem (s := O) h _)
    refine (memLp_top_of_bound (h3 ▸ h2) 1 (ae_of_all _ fun z => ?_)).locallyIntegrable le_top
    by_cases hz : spacePart z ∈ O
    · exact (congrArg norm (hQ1 hz)).trans_le (h1 _ hz)
    · simp [Q, indicator_of_notMem hz]
  set m : ℕ → Coord 4 → F := fun n => mollify volume (1 / (n + 1)) Q
  have hm (n : ℕ) : ContDiff ℝ ∞ (m n) := contDiff_mollify (by positivity) hQ
  have hm0 (n : ℕ) (z : Coord 4) : m n z = m n (slice (spacePart z)) := by
    simp only [m, mollify_apply]
    rfl
  refine ⟨fun n x => P n x (m n (slice x)), fun n => (h.contDiffOn n).clm_apply
    ((hm n).comp slice.contDiff).contDiffOn, fun {x} hx => ?_, fun {C} hC hCO => ?_⟩
  · have h2 := tendsto_mollify hQ (hQ2.continuousOn.continuousAt (hΩ.mem_nhds (x := slice x) hx))
    rw [hQ1 (z := slice x) hx] at h2
    rw [hd x hx]
    exact (isBoundedBilinearMap_apply.continuous.tendsto (p x, τ x)).comp
      ((h.tendsto_apply hx).prodMk_nhds h2)
  · rw [← tendsto_sum_lintegral_iff]
    obtain ⟨R, hR, C', hC'O, hC', hRC⟩ := exists_ball_subset_halfCylinder hO hC hCO
    have hD' := isCompact_boundedTime 2 hC'
    have hD'Ω : {z : Coord 4 | |z 0| ≤ 2 ∧ spacePart z ∈ C'} ⊆ place ⁻¹' O := fun z hz => hC'O hz.2
    have hP (n : ℕ) : ContDiffOn ℝ ∞ (fun z => pullMap (P n (spacePart z))) (place ⁻¹' O) :=
      (pullMap (F := F)).contDiff.comp_contDiffOn ((h.contDiffOn n).comp place.contDiff.contDiffOn
        (mapsTo_preimage place O))
    have h2 : Tendsto (fun n : ℕ × ℕ => normSq 0 k {z | |z 0| ≤ 2 ∧ spacePart z ∈ C'}
        ((fun z => pullMap (P n.1 (spacePart z))) - fun z => pullMap (P n.2 (spacePart z)))) atTop
          (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := volume (Icc (-2 : ℝ) 2))
        (tendsto_sum_lintegral_iff.2 (h.tendsto_sub hC' hC'O)) (.inr (by simp))
      rw [mul_zero] at h3
      refine h3.congr fun n => (normSq_place pullMap hO hC'.measurableSet hC'O
        ((h.contDiffOn n.1).sub (h.contDiffOn n.2)) measurableSet_Icc k).symm.trans ?_
      simp only [map_sub, mem_Icc, ← abs_le]
      rfl
    obtain ⟨K', hK'⟩ := exists_normSq_le_of_tendsto hΩ hD'Ω hD'.measurableSet hP (fun n =>
      normSq_lt_top_of_isCompact hΩ hD'.measurableSet hD'Ω (K := univ) (by rwa [inter_univ]) (hP n)
        (fun z _ hz => (hz trivial).elim) k) h2
    have h3 := tendsto_normSq_apply_mollify (k := k) hk (r := R / 4) (by positivity) (K := K')
      (D := {z | z 0 ∈ Icc 0 1 ∧ spacePart z ∈ C}) hΩ hD'Ω
      (measurePreserving_timeSpace.measurable (measurableSet_Icc.prod hC.measurableSet))
      hD'.measurableSet hQ (fun z hz x hx => by
        have h4 : ball x (3 * (R / 4)) ⊆ ball z R := ball_subset_ball' (by linarith [mem_ball.1 hx])
        replace h4 : ball x (3 * (R / 4)) ⊆ {z : Coord 4 | |z 0| ≤ 2 ∧ spacePart z ∈ C'} :=
          fun y hy => by
            obtain ⟨h5, h6⟩ := hRC z hz.2 y (h4 hy)
            exact ⟨abs_le.2 ⟨by linarith [(abs_lt.1 h5).1, hz.1.1],
              by linarith [(abs_lt.1 h5).2, hz.1.2]⟩, h6⟩
        refine ⟨(ball_subset_ball (by linarith)).trans h4, _, _, isSobolevParallel_ball
          (h4.trans hD'Ω) hQ2 (fun z hz => ?_) (fun z hz => hQd hz) hP (fun n => ?_)
            fun z hz => (pullMap.continuous.tendsto _).comp (h.tendsto_apply hz)⟩
        · exact (congrArg norm (hQ1 hz)).trans_le (h1 _ hz)
        · exact (Finset.sum_le_sum fun j _ => lintegral_mono_set h4).trans (hK' n)) hP hK' h2
    refine h3.congr fun n => ?_
    have h4 := normSq_place pull hO hC.measurableSet hCO (((h.contDiffOn n.1).clm_apply
      ((hm n.1).comp slice.contDiff).contDiffOn).sub ((h.contDiffOn n.2).clm_apply
        ((hm n.2).comp slice.contDiff).contDiffOn)) (T := Icc 0 1) measurableSet_Icc k
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul] at h4
    refine Eq.trans (congrArg (normSq 0 k _) (funext fun z => ?_)) h4
    have h5 (n : ℕ) : mollify volume (1 / (n + 1)) Q z = m n (slice (spacePart z)) := hm0 n z
    rw [Pi.sub_apply, map_sub, h5, h5]
    rfl

variable {V : Type*} [NormedRing V] [NormedAlgebra ℝ V]

set_option maxSynthPendingDepth 3 in
/-- Linear equations for the partial derivatives as one for the derivative. -/
private theorem exists_forall_apply_eq (R : V →L[ℝ] V →L[ℝ] V) :
    ∃ L : (Fin 3 → V) →L[ℝ] V →L[ℝ] Coord 3 →L[ℝ] V, ∀ b T v, L b T v = ∑ μ, v μ • R (b μ) T :=
  ⟨∑ μ : Fin 3, (ContinuousLinearMap.compL ℝ V V (Coord 3 →L[ℝ] V)
    (ContinuousLinearMap.smulRightL ℝ (Coord 3) V (EuclideanSpace.proj μ))).comp
      (R.comp (ContinuousLinearMap.proj μ)), fun b T v => by simp⟩

/-- **Parallel functions**: bounded solutions of linear equations for the partial derivatives, with
coefficients of class `L²_k`, are of class `L²_{k+1}`. -/
theorem exists_isLocalLimit_fderiv [FiniteDimensional ℝ V] {k : ℕ} (hk : 3 ≤ k) {O : Set (Coord 3)}
    (hO : IsOpen O) {τ : Coord 3 → V} (hτ : ContDiffOn ℝ 1 τ O) (h1 : ∀ x ∈ O, ‖τ x‖ ≤ 1)
    {β β' : ℕ → Coord 3 → Fin 3 → V} {b b' : Coord 3 → Fin 3 → V} (hb : IsLocalLimit O k β b)
    (hb' : IsLocalLimit O k β' b')
    (hd : ∀ x ∈ O, ∀ μ, b' x μ * τ x = τ x * b x μ - pderiv μ τ x) :
    ∃ f, IsLocalLimit O k f (fderiv ℝ τ) := by
  obtain ⟨L, hL⟩ := exists_forall_apply_eq (ContinuousLinearMap.mul ℝ V).flip
  obtain ⟨L', hL'⟩ := exists_forall_apply_eq (-ContinuousLinearMap.mul ℝ V)
  refine exists_isLocalLimit_of_fderiv_eq hk hO hτ h1 ((hb.clm hO L).add hO (hb'.clm hO L'))
    fun x hx => ContinuousLinearMap.ext fun v => ?_
  have h2 : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext ν
    simp [Finset.sum_apply, Pi.single_apply]
  have h3 : fderiv ℝ τ x v = ∑ μ, v μ • pderiv μ τ x := by
    conv_lhs => rw [h2, map_sum]
    simp only [map_smul, pderiv]
  rw [h3, Pi.add_apply, _root_.add_apply, _root_.add_apply, hL, hL', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← smul_add]
  simp [hd x hx]

end InstantonWeb
