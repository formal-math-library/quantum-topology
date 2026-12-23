/-
Slices for the gauge group near a solution of a path of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Divergence
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique

/-!
# Slices near a solution

The solutions of a path of equations near a solution `z` are carried by gauge transformations to
small zeros of the equation with time, and small zeros which are gauge equivalent are equal.

## Main results

* `FurtherProofs.PropertyP.exists_sum_perturbation`: combinations of perturbations.
* `FurtherProofs.PropertyP.SolutionSpace.eventually_exists_smul`: nearby solutions.
* `FurtherProofs.PropertyP.SolutionSpace.exists_smul_norm_le`: the norm of the zeros is at most
  proportional to the distance of the solutions.
* `FurtherProofs.PropertyP.SolutionSpace.exists_eq_of_isGaugeEquivalent`: uniqueness.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Combinations of perturbations** with bounded coefficients have bounded constants. -/
theorem exists_sum_perturbation {κ : Type*} [Fintype κ] (Q : κ → Perturbation (I := I) e q)
    (K : ℝ≥0) : ∃ B : ℝ≥0, ∀ c : κ → ℝ, (∀ m, ‖c m‖₊ ≤ K) → ∃ P : Perturbation (I := I) e q,
      (∀ A, P.toFun A = ∑ m, c m • (Q m).toFun A) ∧ P.majorant.bound ≤ B := by
  classical
  suffices h : ∀ s : Finset κ, ∃ B : ℝ≥0, ∀ c : κ → ℝ, (∀ m, ‖c m‖₊ ≤ K) →
      ∃ P : Perturbation (I := I) e q, (∀ A, P.toFun A = ∑ m ∈ s, c m • (Q m).toFun A) ∧
        P.majorant.bound ≤ B from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun c _ => ⟨0, fun A => by simp, le_rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨(1 + K) * (Q a).majorant.bound + B, fun c hc => ?_⟩
    obtain ⟨P, hP, hPB⟩ := hB c hc
    refine ⟨c a • Q a + P, fun A => ?_, add_le_add ?_ hPB⟩
    · rw [Perturbation.add_toFun, Perturbation.smul_toFun, hP, Finset.sum_insert ha]
    · exact mul_le_mul' (add_le_add le_rfl (hc a)) le_rfl

variable {he : IsLocalFrameOn I E ∞ e univ} {A₀ : Fin 4 → M → ℍ[ℝ]}

/-- Solutions only depend on the values of the perturbation. -/
theorem IsSolution.congr {P P' : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]}
    (h : IsSolution he P A) (hP : P'.toFun A = P.toFun A) : IsSolution he P' A :=
  ⟨h.isConnection, fun i x => by rw [hP, h.selfDualCurvature_add], h.integrable⟩

namespace SolutionSpace

variable {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (z : SolutionSpace he P A₀)

omit [NormedSpace ℝ Λ] in
/-- The time is continuous. -/
theorem continuous_time : Continuous (time : SolutionSpace he P A₀ → Λ) :=
  (LipschitzWith.of_edist_le fun x y => by
    rw [edist_def x y]
    exact le_max_left _ _).continuous

omit [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] in
include hN hA₀ in
/-- The constants of the estimates at a solution, for all perturbations with bounded constants. -/
theorem exists_isSliceBound {C₀ : ℝ≥0} (hgap : HasGap (I := I) e q z.form C₀) (B : ℝ≥0) :
    ∃ T : ℝ≥0, B ≤ T ∧ ∀ P' : Perturbation (I := I) e q, P'.majorant.bound ≤ B →
      IsSliceBound he P' z.form T := by
  obtain ⟨N, hN⟩ := hN
  obtain ⟨K, hK⟩ := z.exists_norm_form_le hA₀
  set L := (P z.time).bound
  refine ⟨N.toNNReal + (64 * (N + K)).toNNReal + L + C₀ + B, le_add_self, fun P' hP' =>
    ⟨fun x i j k => ?_, fun x => ?_, fun i x => ?_, fun φ hφ => ?_, hP'.trans le_add_self⟩⟩
  · refine (hN x i j k).trans ((Real.le_coe_toNNReal N).trans (NNReal.coe_le_coe.2 ?_))
    simp only [add_assoc]
    exact le_self_add
  · refine (norm_deformationPotential_le (hN x) fun i => hK i x).trans
      ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 ?_))
    simp only [add_assoc]
    exact le_add_left le_self_add
  · rw [eq_neg_of_add_eq_zero_left (z.isSolution.selfDualCurvature_add i x), norm_neg]
    have h1 : ‖(P z.time).toFun z.form i x‖ₑ ≤ L := (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans ((P z.time).formSize_le x z.isSolution.isConnection)
    have h2 : ‖(P z.time).toFun z.form i x‖₊ ≤ L := by exact_mod_cast h1
    refine (NNReal.coe_le_coe.2 h2).trans (NNReal.coe_le_coe.2 ?_)
    rw [add_assoc, add_assoc]
    exact le_add_left le_self_add
  · refine (hgap φ hφ).trans (mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl)
    rw [add_assoc]
    exact le_add_left le_self_add

/-- The difference of the equations at the solution `z` for the time `t` and the time of `z`. -/
private def defect (t : Λ) : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  ∑ m, (c m t - c m z.time) • perturbationForm z.isSolution.isConnection (hP.support_ne_top m)

private theorem continuous_defect : Continuous (z.defect hP) :=
  continuous_finsetSum _ fun m _ => ((hP.contDiff m).continuous.sub continuous_const).smul
    continuous_const

private theorem coeFn_defect {t : Λ} {P' : Perturbation (I := I) e q}
    (hP' : P'.toFun z.form = (P t).toFun z.form) :
    (z.defect hP t).1 =ᵐ[frameVolume e]
      selfDualForm (selfDualCurvature he z.form + P'.toFun z.form) := by
  have hA := z.isSolution.isConnection
  filter_upwards [coeFn_sum_smul (fun m => c m t - c m z.time) fun m =>
      perturbationForm hA (hP.support_ne_top m),
    ae_all_iff.2 fun m => (memLp_perturbation hA (hP.support_ne_top m)).coeFn_toLp] with x h1 h2
  refine h1.trans ?_
  have h3 : ∀ m, (perturbationForm hA (hP.support_ne_top m)).1 x =
      selfDualForm ((Q m).toFun z.form) x := h2
  have h4 : selfDualCurvature he z.form + P'.toFun z.form =
      ∑ m, (c m t - c m z.time) • (Q m).toFun z.form := by
    funext i x
    rw [Pi.add_apply, Pi.add_apply, hP', hP.toFun_eq z.time t hA, Pi.add_apply, Pi.add_apply,
      eq_neg_of_add_eq_zero_left (z.isSolution.selfDualCurvature_add i x), neg_add_cancel_left]
  rw [h4, selfDualForm_sum_smul]
  simp only [h3]

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {C : ℝ≥0}
  (ht : IsTwist e q) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
private theorem exists_enorm_defect_le :
    ∃ L : ℝ≥0, ∀ᶠ t in 𝓝 z.time, ‖z.defect hP t‖ₑ ≤ L * edist t z.time := by
  have h1 : DifferentiableAt ℝ (z.defect hP) z.time := DifferentiableAt.fun_sum fun m _ =>
    (((hP.contDiff m).differentiable one_ne_zero _).sub_const _).smul_const _
  obtain ⟨L, hL, h⟩ := h1.hasFDerivAt.isBigO_sub.exists_nonneg
  refine ⟨L.toNNReal, h.bound.mono fun t ht => ?_⟩
  have h0 : z.defect hP z.time = 0 := by simp [defect]
  rw [h0, sub_zero] at ht
  rw [edist_eq_enorm_sub, ← ofReal_norm, ← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal ht).trans_eq (ENNReal.ofReal_mul hL)

omit [NormedSpace ℝ Λ] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- Solutions at distance zero are equal. -/
theorem eq_of_edist_eq_zero {y z : SolutionSpace he P A₀} (h : edist y z = 0) : y = z := by
  have := isOpenPosMeasure_frameVolume he
  rw [edist_def, ← nonpos_iff_eq_zero, max_le_iff, max_le_iff, nonpos_iff_eq_zero,
    nonpos_iff_eq_zero] at h
  have hc : ∀ y : SolutionSpace he P A₀, ∀ i, Continuous (y.form i) := fun y i =>
    (y.isSolution.isConnection i).1.continuous
  have hf : Continuous (toForm (y.form - z.form)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hc y i).sub (hc z i))
  have h1 : toForm (y.form - z.form) = 0 := (hf.ae_eq_iff_eq (frameVolume e) continuous_zero).1
    ((eLpNorm_eq_zero_iff hf.aestronglyMeasurable two_ne_zero).1 h.2.1)
  refine SolutionSpace.ext (edist_eq_zero.1 h.1) (funext fun i => funext fun x => ?_)
  exact sub_eq_zero.1 (congrArg (fun a : FormSpace => a i) (congrFun h1 x))

/-- **Solutions near `z`** are carried by gauge transformations to zeros of the equation whose norm
is at most proportional to the distance, if small zeros are jets of bounded smooth forms. -/
theorem exists_smul_norm_le [Fact (IsTwist e q)] {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {C₀ : ℝ≥0} (hgap : HasGap (I := I) e q z.form C₀) {r : ℝ}
    (hr : 0 < r) (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → z.equation hP hN hA₀ ht hC hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K) :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 z, ∃ (g : nearGauge e q A₀) (w : M → FormSpace)
      (J : TwistedJets (twistForm q) imaginaryForms he), IsSmoothJet J w ∧ ‖J‖ₑ ≤ K * edist y z ∧
      (g • y).form = z.form + components w ∧
      z.equation hP hN hA₀ ht hC hd (y.time - z.time, J) = 0 := by
  have hA := z.isSolution.isConnection
  have hm := z.memLp_deformationPotential hN hA₀
  -- the constants
  have hK : ∀ᶠ t in 𝓝 z.time, ∀ m, ‖c m t - c m z.time‖₊ ≤ 1 := eventually_all.2 fun m => by
    have h1 : ∀ᶠ t in 𝓝 z.time, ‖c m t - c m z.time‖₊ < 1 :=
      ((hP.contDiff m).continuous.sub continuous_const).nnnorm.continuousAt.eventually_lt_const
        (by simp)
    filter_upwards [h1] with t ht using ht.le
  obtain ⟨B, hB⟩ := exists_sum_perturbation Q 1
  obtain ⟨T, hBT, hT⟩ := z.exists_isSliceBound hN hA₀ hgap ((P z.time).majorant.bound + B + C)
  obtain ⟨L, hL⟩ := z.exists_enorm_defect_le hP
  set S : ℝ≥0 := 512 * (1 + T + ellipticBound T) ^ 6
  have hS : S ≠ 0 := by positivity
  refine ⟨S * (L + 1), ?_⟩
  have hlim : Tendsto (fun y : SolutionSpace he P A₀ => ((S * (L + 1) : ℝ≥0) : ℝ≥0∞) * edist y z)
      (𝓝 z) (𝓝 0) := by
    have h1 : ContinuousAt (fun y : SolutionSpace he P A₀ =>
        ((S * (L + 1) : ℝ≥0) : ℝ≥0∞) * edist y z) z :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.comp
        (continuous_id.edist continuous_const).continuousAt
    simpa [ContinuousAt] using h1
  have h2 : ∀ᶠ y : SolutionSpace he P A₀ in 𝓝 z, ‖y.time - z.time‖ < r :=
    (continuous_time.sub continuous_const).norm.continuousAt.eventually_lt_const (by simpa)
  filter_upwards [continuous_time.continuousAt.eventually hK,
    continuous_time.continuousAt.eventually hL, h2,
    hlim.eventually_lt_const (u := ENNReal.ofReal (min 1 r)) (by simpa using hr)]
    with y hyK hyL hyr hyη
  rcases eq_or_ne (edist y z) 0 with h0 | h0
  · obtain rfl := eq_of_edist_eq_zero h0
    refine ⟨1, 0, 0, .zero _ _ he, by simp, ?_, ?_⟩
    · rw [one_smul]
      exact (add_zero _).symm
    · rw [sub_self]
      exact (pathMap_inl hP ht _ hC hd _ _ 0).trans (by simp)
  obtain ⟨P₁, hP₁, hPB⟩ := hB (fun m => c m y.time - c m z.time) hyK
  set P' := P z.time + P₁
  have hP'B : P'.majorant.bound ≤ (P z.time).majorant.bound + B := add_le_add le_rfl hPB
  have hP' : ∀ {A}, IsConnection I q A → P'.toFun A = (P y.time).toFun A := fun hA => by
    rw [Perturbation.add_toFun, hP₁, hP.toFun_eq z.time y.time hA]
  -- the size of the form in the slice
  obtain ⟨d, hdy⟩ : ∃ d : ℝ≥0, (d : ℝ≥0∞) = edist y z := by
    refine ENNReal.canLift.prf _ fun h => ?_
    rw [h, ENNReal.mul_top (by simpa using hS)] at hyη
    exact not_top_lt hyη
  rw [← hdy, ← ENNReal.coe_mul] at hyη ⊢
  set η : ℝ≥0 := S * (L + 1) * d with hη
  have hη0 : 0 < η := by
    have h1 : d ≠ 0 := fun h => h0 (by rw [← hdy, h, ENNReal.coe_zero])
    positivity
  have hηr : (η : ℝ) < min 1 r := by
    rw [← ENNReal.ofReal_coe_nnreal] at hyη
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hyη
  have hr0 : sliceRadius T η = (L + 1) * d := by
    have h1 : η ≤ 1 := NNReal.coe_le_coe.1 (hηr.le.trans (min_le_left _ _))
    rw [sliceRadius, min_eq_right h1, hη, mul_assoc, mul_div_cancel_left₀ _ hS]
  have hdr : edist y z ≤ sliceRadius T η := by
    rw [hr0, ← hdy]
    exact_mod_cast le_mul_of_one_le_left' (le_add_self (a := 1) (b := L))
  have hyd : ‖z.defect hP y.time‖ₑ ≤ sliceRadius T η := by
    refine hyL.trans ?_
    rw [hr0, ENNReal.coe_mul, hdy]
    refine mul_le_mul' (by exact_mod_cast le_self_add) ?_
    rw [edist_def]
    exact le_max_left _ _
  have hy' := hdr
  rw [edist_def, max_le_iff, max_le_iff] at hy'
  have hsol : IsSolution he P' y.form := y.isSolution.congr (hP' y.isSolution.isConnection)
  have hκ := eLpNorm_congr_ae (p := 2) (z.coeFn_defect hP (hP' hA))
  obtain ⟨J, b, u, hJ, hJb, hbu, -, hJs⟩ := (hT P' (hP'B.trans le_self_add)).exists_sliceMap_eq ht
    hχ hτ hA hm hC (le_add_self.trans hBT) hd hη0 (hκ.symm.trans_le
      ((Lp.enorm_def (z.defect hP y.time).1).symm.trans_le hyd)) hsol.isLimitSolution
    (isWeakTransform_toForm he y.isSolution.isConnection hA (hy'.2.1.trans_lt ENNReal.coe_lt_top))
    hy'.2.1 hy'.2.2
  have hzero : z.equation hP hN hA₀ ht hC hd (y.time - z.time, J) = 0 := by
    have h4 : z.equation hP hN hA₀ ht hC hd (y.time - z.time, J) =
        sliceMap P' ht hA hm hC hd J + z.defect hP y.time := by
      rw [equation, pathMap, sliceMap, sliceMap, perturbationMap_eq_add ht hA hC hd (P' := P')
        (P := P z.time) fun _ => by rw [Perturbation.add_toFun, hP₁]]
      simp only [add_sub_cancel, smul_add, Finset.sum_add_distrib, defect]
      abel
    rw [h4, ← eq_neg_iff_add_eq_zero]
    refine Subtype.ext (Lp.ext (hJs.trans ?_))
    filter_upwards [z.coeFn_defect hP (hP' hA), Lp.coeFn_neg (z.defect hP y.time).1] with x h5 h6
    exact (h6.trans (congrArg Neg.neg h5)).symm
  obtain ⟨w, hw, hwb⟩ := hreg _ J hyr (hJ.trans_lt (hηr.trans_le (min_le_right _ _))) hzero
  obtain ⟨y', hy't, hy'f⟩ := z.exists_of_equation_eq_zero hP hN hA₀ ht hC hd hw hwb hzero
  obtain ⟨g, hg⟩ := exists_smul_eq_iff (z := y) (w := y').2 ⟨by rw [hy't, add_sub_cancel], by
    rw [hy'f]
    refine hbu.isGaugeEquivalent ht y.isSolution.isConnection hA hw.contMDiff (hJb.symm.trans ?_)
    filter_upwards [hw.ae_eq] with x hx
    rw [hx]⟩
  exact ⟨g, w, J, hw, by rw [← ofReal_norm]; exact ENNReal.ofReal_le_of_le_toReal hJ,
    by rw [hg, hy'f], hzero⟩

/-- **Solutions near `z`** are carried by gauge transformations to small zeros of the equation, if
small zeros are jets of bounded smooth forms. -/
theorem eventually_exists_smul [Fact (IsTwist e q)] {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    {τ : M → ℝ} (hτ : IsExhaustion e τ) {C₀ : ℝ≥0} (hgap : HasGap (I := I) e q z.form C₀) {r : ℝ}
    (hr : 0 < r) (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → z.equation hP hN hA₀ ht hC hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∃ (g : nearGauge e q A₀) (w : M → FormSpace)
      (J : TwistedJets (twistForm q) imaginaryForms he), IsSmoothJet J w ∧ ‖J‖ < ε ∧
      (g • y).form = z.form + components w ∧
      z.equation hP hN hA₀ ht hC hd (y.time - z.time, J) = 0 := by
  obtain ⟨K, hK⟩ := z.exists_smul_norm_le hP hN hA₀ ht hC hd hχ hτ hgap hr hreg
  have h1 : ContinuousAt (fun y : SolutionSpace he P A₀ => (K : ℝ≥0∞) * edist y z) z :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.comp
      (continuous_id.edist continuous_const).continuousAt
  have h2 : ∀ᶠ y in 𝓝 z, (K : ℝ≥0∞) * edist y z < ENNReal.ofReal ε :=
    h1.eventually_lt_const (by simpa using hε)
  filter_upwards [hK, h2] with y ⟨g, w, J, hw, hJ, h⟩ hy
  refine ⟨g, w, J, hw, ?_, h⟩
  have h3 := hJ.trans_lt hy
  rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at h3

/-- **Smooth zeros of the equation lie in the slice.** -/
theorem isCoclosed_of_equation_eq_zero {s : Λ}
    {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace} (hw : IsSmoothJet J w)
    (h : z.equation hP hN hA₀ ht hC hd (s, J) = 0) : IsCoclosed e q z.form w := by
  have hA := z.isSolution.isConnection
  have hm := z.memLp_deformationPotential hN hA₀
  have h1 : (pathMap hP ht hA hC hd hm z.time (s, J)).1 =ᵐ[frameVolume e] 0 := by
    rw [show pathMap hP ht hA hC hd hm z.time (s, J) = 0 from h]
    exact Lp.coeFn_zero _ _ _
  have h2 : IsCoclosed e q z.form fun x => (J.1.1 x).1 := by
    refine isCoclosed_of_divergence_eq_zero hA ?_
    filter_upwards [coeFn_pathMap hP ht hA hC hd hm z.isSolution.selfDualCurvature_add s hw, h1,
      hw.ae_eq] with x h2 h3 h4
    rw [h3, sliceEquation_eq hA hw.contMDiff, sliceEquation_zero] at h2
    have h5 := congrArg (fun a : FormSpace => a 0) h2
    have h6 : (formBracket (w x) (w x)) 0 = 0 := by
      simp [formBracket_apply_zero, Ring.lie_def]
    have h7 : ∀ f : Fin 3 → M → ℍ[ℝ], selfDualForm f x 0 = 0 := fun f => rfl
    simp only [PiLp.add_apply, PiLp.smul_apply, h6, h7, variation, smul_zero, add_zero,
      zero_add, Pi.zero_apply, PiLp.zero_apply] at h5
    rw [h4, PiLp.add_apply]
    exact h5.symm
  intro φ hφ
  rw [← h2 φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hw.ae_eq] with x hx
  rw [hx]

/-- **Small smooth zeros of the equation** which are gauge equivalent are equal. -/
theorem exists_eq_of_isGaugeEquivalent {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {C₀ S : ℝ≥0}
    (hgap : HasGap (I := I) e q z.form C₀) (hS : IsSobolevPiece I e univ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s : Λ) (J J' : TwistedJets (twistForm q) imaginaryForms he)
      (w w' : M → FormSpace), ‖J‖ < δ → ‖J'‖ < δ → IsSmoothJet J w → IsSmoothJet J' w' →
      z.equation hP hN hA₀ ht hC hd (s, J) = 0 → z.equation hP hN hA₀ ht hC hd (s, J') = 0 →
      IsGaugeEquivalent e q (z.form + components w) (z.form + components w') → J = J' := by
  have hA := z.isSolution.isConnection
  set D : ℝ≥0 := (S + 1) * (C₀ ^ 2 + 1)
  set R : ℝ≥0 := (4 * D * C + 1)⁻¹
  refine ⟨R, NNReal.coe_pos.2 (by positivity), fun s J J' w w' hJ hJ' hw hw' h h' hg => ?_⟩
  have hle : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}, ‖J‖ < R →
      IsSmoothJet J w → eLpNorm w 4 (frameVolume e) ≤ (C * R : ℝ≥0) := fun {J w} hJ hw => by
    have h1 : ‖J‖₊ ≤ R := NNReal.coe_le_coe.1 hJ.le
    rw [ENNReal.coe_mul]
    exact (hw.eLpNorm_le hC).trans (mul_le_mul' le_rfl (ENNReal.coe_le_coe.2 h1))
  have hmem : ∀ {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace},
      IsSmoothJet J w → MemLp w 2 (frameVolume e) := fun {J w} hw => by
    refine ((ContinuousLinearMap.fst ℝ FormSpace _).comp_memLp' (Lp.memLp J.1.1)).ae_eq ?_
    filter_upwards [hw.ae_eq] with x hx
    exact congrArg Prod.fst hx
  have h1 : w = w' := by
    refine eq_of_isGaugeEquivalent he ht hχ (fun i => (hA i).1.continuous)
      (fun f hf => hgap.eLpNorm_four_le hS hA hf) (fun x => hw.isCarried.mem x)
      (fun x => hw'.isCarried.mem x) (hmem hw) (hmem hw')
      (z.isCoclosed_of_equation_eq_zero hP hN hA₀ ht hC hd hw h)
      (z.isCoclosed_of_equation_eq_zero hP hN hA₀ ht hC hd hw' h') ?_ hg
    refine (mul_le_mul' le_rfl (add_le_add (hle hJ hw) (hle hJ' hw'))).trans ?_
    have h2 : 2 * D * (C * R + C * R) ≤ 1 := by
      rw [show 2 * D * (C * R + C * R) = 4 * D * C / (4 * D * C + 1) by ring]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le
    exact_mod_cast h2
  exact hw.jet_eq (h1 ▸ hw')

end SolutionSpace

end FurtherProofs.PropertyP
