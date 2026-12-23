/-
The derivative of the perturbations of a family on square-integrable pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.FamilyTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.NeckSections

/-!
# The derivative of the perturbations on square-integrable pairs

The perturbations of a family of equations act slice by slice on finitely many necks and on the
ends of the four-manifold.  At a pair which tends to limits at the ends their derivative is a
bounded operator on the square-integrable pairs.  Far out it commutes with the functions of the
time, and up to compact operators on the pairs of class `L²_1` it depends only on the limits.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isTermDeriv`: the derivative is an
  operator on the square-integrable pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsTermDeriv.isCompactOperator_sub`: the
  derivatives at two pairs with the same limits differ by a compact operator.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MonopoleFloer Filter MeasureTheory
open FurtherProofs.PropertyP (IsLayered)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

private theorem hasDerivAt_comp_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    {a : V} (h : HasDerivAt f a 0) (c : ℝ) : HasDerivAt (fun s => f (s * c)) (c • a) 0 :=
  HasDerivAt.scomp_of_eq 0 h (hasDerivAt_mul_const c) (zero_mul c).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u u' w v : M → PairSpace}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ}

/-- Far out on an end the derivative is that at the slices. -/
theorem Family.eq_pathEquiv_of_hasDerivAt {e : S.End} {t : ℝ} (ht : t ∈ e.times) {y : e.datum.Slice}
    (hP : ∀ v, P.term l v (e.map (t, y)) = e.term 1 v (e.map (t, y))) (hu : S.pairs.IsSmooth u)
    (hw : S.pairs.IsSmooth w) {a : PairSpace}
    (ha : HasDerivAt (fun s : ℝ => P.term l (u + s • w) (e.map (t, y))) a 0) :
    a = e.datum.pathEquiv (0, fun _ =>
      fieldDerivative e.datum.perturbation ![e.slice w t] (e.slice u t)) (t, y) := by
  simp only [hP] at ha
  obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := e.datum) (t, y)
  rw [ha.unique (e.hasDerivAt_term 1 hu hw ht y), hL, hL, Pi.one_apply, one_smul]

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → S.End}

/-- The perturbations up to a level depend only on the field up to some level. -/
theorem Family.exists_term_eq (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) (P : S.Family Λ)
    (R : ℝ) : ∃ R' ≥ R, ∀ l v w x,
    τ x ≤ R → (∀ z, τ z ≤ R' → v z = w z) → P.term l v x = P.term l w x := by
  choose J hJ hJt hJw using fun m => (P.neckTerm m).exists_isCompact_times (h.isCompact_le R)
  choose ρ hρ using fun m => (((hJ m).prod isCompact_univ).image_of_continuousOn
    ((P.neckTerm m).map.continuousOn.mono ((P.neckTerm m).source_map ▸
      prod_mono_left (hJt m)))).bddAbove_image h.contMDiff.continuous.continuousOn
  obtain ⟨R', hR'⟩ := Finite.bddAbove_range ρ
  refine ⟨max R R', le_max_left _ _, fun l v w x hx hvw => ?_⟩
  refine congrArg (P.form l x + ·) (Finset.sum_congr rfl fun m _ => congrArg _ ?_)
  exact (P.neckTerm m).term_congr fun hx' h0 y => hvw _ ((hρ m (mem_image_of_mem τ
    ⟨(_, y), ⟨hJw m x ⟨hx, hx'⟩ h0, trivial⟩, rfl⟩)).trans
      ((hR' (mem_range_self m)).trans (le_max_right _ _)))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Over a compact set the derivative of the perturbation on a neck is bounded. -/
private theorem NeckTerm.exists_eLpNorm_indicator_le [T2Space M] (N : S.NeckTerm)
    (hu : S.pairs.IsSmooth u) {L : Set M} (hL : IsCompact L) :
    ∃ C : ℝ≥0, ∀ w v, S.pairs.IsSmooth w → S.pairs.IsSmooth v →
      (∀ x, HasDerivAt (fun s : ℝ => N.term N.weight (u + s • w) x) (v x) 0) →
        eLpNorm (L.indicator v) 2 T.volume ≤ C * eLpNorm w 2 T.volume := by
  obtain ⟨J, hJ, hJt, hJw⟩ := N.exists_isCompact_times hL
  obtain ⟨C, hC⟩ := N.exists_fieldNorm_le hu hJ hJt
  obtain ⟨W, hW⟩ := hJ.exists_bound_of_continuousOn N.contDiff_weight.continuous.continuousOn
  refine ⟨2 * (W.toNNReal * C.toNNReal), fun w v hw hv hd => ?_⟩
  refine N.eLpNorm_le (hv.stronglyMeasurable.indicator hL.measurableSet).aestronglyMeasurable
    hw.stronglyMeasurable.aestronglyMeasurable (fun x hx => ?_) fun t ht => ?_
  · refine indicator_apply_eq_zero.2 fun _ => (hd x).unique ?_
    simpa only [Neck.term, if_neg hx] using hasDerivAt_const (0 : ℝ) (0 : PairSpace)
  · have h1 (y) := (hd (N.map (t, y))).unique (N.hasDerivAt_term N.weight hu hw ht y)
    have hwt := N.isSmoothField_slice hw ht
    have hd' := isSmoothField_fieldDerivative N.datum.isTame.smooth
      (N.isSmoothField_slice hu ht) hwt
    by_cases htJ : t ∈ J
    · refine (lintegral_mono fun y => pow_le_pow_left' (enorm_indicator_le_enorm_self _ _) 2).trans
        ((N.toNeck.lintegral_le hw ht (isSmoothField_smul hd' (N.weight t)) (fun y => ?_)
          (C := W.toNNReal * C.toNNReal) ?_).trans_eq (by push_cast; rfl))
      · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := N.datum) (t, y)
        rw [h1, hL, hL, ← map_smul]
        rfl
      · rw [fieldNorm_smul N.datum.isLocalFrameOn 0 hd', NNReal.coe_mul, mul_assoc]
        refine mul_le_mul ((hW t htJ).trans (Real.le_coe_toNNReal W)) ((hC t htJ _ hwt).trans
          (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (Real.sqrt_nonneg _)))
            (Real.sqrt_nonneg _) W.toNNReal.coe_nonneg
    · have h2 (y) : L.indicator v (N.map (t, y)) = 0 := by
        refine indicator_apply_eq_zero.2 fun hy => ?_
        have h3 : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
        have h4 := hJw _ ⟨hy, N.map.map_source h3⟩
        rw [N.map.left_inv h3] at h4
        rw [h1, not_imp_comm.1 h4 htJ, zero_smul]
      simp [h2]

/-- **The derivative of the perturbations** is a linear map on smooth fields, which is bounded over
compact sets. -/
private theorem Family.exists_deriv [T2Space M] (P : S.Family Λ) (l : Λ)
    (hu : S.pairs.IsSmooth u) :
    ∃ A : S.pairs.smoothSections →ₗ[ℝ] (M → PairSpace),
      (∀ w, AEStronglyMeasurable (A w) T.volume ∧
        ∀ x, HasDerivAt (fun s : ℝ => P.term l (u + s • w.1) x) (A w x) 0) ∧
      ∀ L, IsCompact L → ∃ C : ℝ≥0, ∀ w, eLpNorm (L.indicator (A w)) 2 T.volume ≤
        C * eLpNorm w.1 2 T.volume := by
  choose A hA using fun m => (P.neckTerm m).exists_deriv hu
  have h1 (w) : (∑ m, P.coefficient m l • A m) w = ∑ m, P.coefficient m l • A m w := by
    simp [LinearMap.sum_apply]
  refine ⟨∑ m, P.coefficient m l • A m, fun w => ⟨?_, fun x => ?_⟩, fun L hL => ?_⟩
  · rw [h1]
    exact Finset.aestronglyMeasurable_sum _ fun m _ =>
      (hA m w).1.stronglyMeasurable.aestronglyMeasurable.const_smul _
  · rw [h1, Finset.sum_apply]
    exact (HasDerivAt.fun_sum fun m _ =>
      ((hA m w).2 x).const_smul (P.coefficient m l)).const_add (P.form l x)
  · choose C hC using fun m => (P.neckTerm m).exists_eLpNorm_indicator_le hu hL
    refine ⟨∑ m, ‖P.coefficient m l‖₊ * C m, fun w => ?_⟩
    rw [h1, Finset.indicator_sum, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine (eLpNorm_sum_le (fun m _ => ?_) one_le_two).trans (Finset.sum_le_sum fun m _ => ?_)
    · exact ((hA m w).1.stronglyMeasurable.aestronglyMeasurable.const_smul _).indicator
        hL.measurableSet
    · have h2 : L.indicator (P.coefficient m l • A m w) = P.coefficient m l • L.indicator (A m w) :=
        indicator_const_smul L (P.coefficient m l) (A m w)
      rw [h2, eLpNorm_const_smul, ENNReal.coe_mul, mul_assoc]
      exact mul_le_mul' le_rfl (hC m _ _ w.2.choose_spec.isSmooth (hA m w).1 (hA m w).2)

variable {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice}
  {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P' : S.Family Λ'} {l' : Λ'}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- Far out the derivatives at two fields with the same limits are close. -/
private theorem Family.exists_eLpNorm_sub_le [Finite κ] (hP : P.IsAdapted Φ)
    (hP' : P'.IsAdapted Φ) (hu : S.pairs.IsSmooth u) (hu' : S.pairs.IsSmooth u')
    (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (hux' : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x k) r δ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ R, ∀ w v v', S.pairs.IsSmooth w → (∀ x, τ x ≤ R → w x = 0) →
      AEStronglyMeasurable v T.volume → AEStronglyMeasurable v' T.volume →
      (∀ x, HasDerivAt (fun s : ℝ => P.term l (u + s • w) x) (v x) 0) →
      (∀ x, HasDerivAt (fun s : ℝ => P'.term l' (u' + s • w) x) (v' x) 0) →
        eLpNorm (v - v') 2 T.volume ≤ ε * eLpNorm w 2 T.volume := by
  obtain ⟨R₀, hR₀⟩ := hP
  obtain ⟨R₀', hR₀'⟩ := hP'
  choose r δ hδ hux using hux
  choose r' δ' hδ' hux' using hux'
  have hη : (0 : ℝ) < ε / 4 := by positivity
  choose ρ hρ using fun k => (hux k).exists_fieldNorm_sub_le (hδ k) hu (hx k) hη
  choose ρ' hρ' using fun k => (hux' k).exists_fieldNorm_sub_le (hδ' k) hu' (hx k) hη
  obtain ⟨σ, hσ⟩ := Finite.bddAbove_range ρ
  obtain ⟨σ', hσ'⟩ := Finite.bddAbove_range ρ'
  obtain ⟨R, hR⟩ : ∃ R, R = max (max R₀ R₀') (max (max σ σ') 0) := ⟨_, rfl⟩
  obtain ⟨R₁, h1, hR₁⟩ := P.exists_term_eq h R
  obtain ⟨R₁', h1', hR₁'⟩ := P'.exists_term_eq h R
  refine ⟨max R₁ R₁', fun w v v' hw h0 hv hv' hd hd' => ?_⟩
  have h2 : (ε : ℝ≥0∞) = (2 * (ε / 2) : ℝ≥0) := by
    rw [mul_div_cancel₀ _ two_ne_zero]
  rw [h2]
  refine eLpNorm_le_of_isEndSystem h (hv.sub hv') hw.stronglyMeasurable.aestronglyMeasurable
    (R := R) (hR ▸ (le_max_right _ _).trans (le_max_right _ _)) (fun x hx => ?_) fun k t ht => ?_
  · have h3 (s : ℝ) : P.term l (u + s • w) x = P.term l u x :=
      hR₁ l _ _ x hx fun z hz => by simp [h0 z (hz.trans (le_max_left _ _))]
    have h4 (s : ℝ) : P'.term l' (u' + s • w) x = P'.term l' u' x :=
      hR₁' l' _ _ x hx fun z hz => by simp [h0 z (hz.trans (le_max_right _ _))]
    have h5 := hd x
    have h6 := hd' x
    simp only [h3] at h5
    simp only [h4] at h6
    rw [Pi.sub_apply, h5.unique (hasDerivAt_const _ _), h6.unique (hasDerivAt_const _ _), sub_zero]
  · obtain ⟨⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ : (R₀ < (Φ k).sign * t ∧ R₀' < (Φ k).sign * t) ∧
        (σ < (Φ k).sign * t ∧ σ' < (Φ k).sign * t) ∧ 0 < (Φ k).sign * t := by
      simpa only [hR, max_lt_iff] using ht
    have ht' : t ∈ (Φ k).times := ((Φ k).mem_times t).2 h7
    have hwt := (Φ k).isSmoothField_slice hw ht'
    have hs {y} (hy : IsSmoothField y) := isSmoothField_fieldDerivative (Φ k).datum.isTame.smooth
      hy hwt
    have e1 := hs ((Φ k).isSmoothField_slice hu ht')
    have e2 := hs ((Φ k).isSmoothField_slice hu' ht')
    have e3 := hs (hx k)
    refine (Φ k).toNeck.lintegral_le hw ht' (show IsSmoothField (_ - _) from
      ⟨e1.1.sub e2.1, e1.2.sub e2.2⟩) (fun y => ?_) ?_
    · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := (Φ k).datum) (t, y)
      rw [Pi.sub_apply, Family.eq_pathEquiv_of_hasDerivAt ht' (hR₀ k l · t y h3) hu hw (hd _),
        Family.eq_pathEquiv_of_hasDerivAt ht' (hR₀' k l' · t y h4) hu' hw (hd' _), hL, hL, hL,
          ← map_sub]
      rfl
    · have h8 := hρ k t ((hσ (mem_range_self k)).trans_lt h5) _ hwt
      have h9 := hρ' k t ((hσ' (mem_range_self k)).trans_lt h6) _ hwt
      rw [fieldNorm_sub_comm (Φ k).datum.isLocalFrameOn e2 e3] at h9
      refine (fieldNorm_sub_le (Φ k).datum.isLocalFrameOn e1 e3 e2 0).trans
        ((add_le_add h8 h9).trans_eq ?_)
      push_cast
      ring

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {B B' : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}

/-- The derivative of the perturbations commutes far out with the functions of the time. -/
private theorem Family.IsTermDeriv.isLayered (hP : P.IsAdapted Φ) (hB : P.IsTermDeriv l u B) :
    IsLayered τ B := by
  obtain ⟨R₀, hR₀⟩ := hP
  obtain ⟨R', hR', h1⟩ := P.exists_term_eq h (max R₀ 0)
  refine ⟨R', fun ψ hψ h0 f => ?_⟩
  refine S.pairs.denseRange_jetValue.induction_on f (isClosed_eq (by fun_prop) (by fun_prop))
    fun K => ?_
  refine MetricBundle.jets_induction (P := fun K => B (PropertyP.lpSmul _ hψ (S.pairs.jetValue K)) =
    PropertyP.lpSmul _ hψ (B (S.pairs.jetValue K))) (isClosed_eq (by fun_prop) (by fun_prop))
      (fun K v hv hK => ?_) K
  rw [← MetricBundle.jetValue_jetSmul]
  refine Lp.ext ?_
  filter_upwards [hB K v hK, hB (S.pairs.jetSmul hψ K) (fun x => ψ (τ x) • v x) (hK.smulJet hψ),
    PropertyP.coeFn_lpSmul hψ (B (S.pairs.jetValue K))] with x h2 h3 h4
  rw [h4]
  refine h3.unique ?_
  rcases le_or_gt (τ x) (max R₀ 0) with hx | hx
  · have h5 (s : ℝ) : P.term l (u + s • fun x => ψ (τ x) • v x) x = P.term l u x :=
      h1 l _ _ x hx fun z hz => by simp [h0 _ hz]
    simp only [h5, h0 _ (hx.trans hR'), zero_smul]
    exact hasDerivAt_const _ _
  · obtain ⟨k, t, y, hp, rfl⟩ : ∃ k t y, (t, y) ∈ (Φ k).map.source ∧ (Φ k).map (t, y) = x := by
      obtain ⟨k, p, hp, hx⟩ := h.exists_map_eq ((le_max_right _ _).trans_lt hx)
      exact ⟨k, p.1, p.2, hp, hx⟩
    have h5 (y' : (Φ k).datum.Slice) : τ ((Φ k).map (t, y')) = (Φ k).sign * t :=
      h.apply_map k (t, y') (((Φ k).toMetricEnd.mem_source_map (t, y')).2
        (((Φ k).toMetricEnd.mem_source_map (t, y)).1 hp))
    have h6 : R₀ < (Φ k).sign * t := h5 y ▸ (le_max_left _ _).trans_lt hx
    have h7 (s : ℝ) : P.term l (u + s • fun x => ψ (τ x) • v x) ((Φ k).map (t, y)) =
        P.term l (u + (s * ψ (τ ((Φ k).map (t, y)))) • v) ((Φ k).map (t, y)) := by
      rw [hR₀ k l _ t y h6, hR₀ k l _ t y h6]
      refine (Φ k).term_congr fun _ _ y' => ?_
      rw [(Φ k).map.left_inv hp]
      simp [h5, mul_smul]
    simp only [h7]
    exact hasDerivAt_comp_mul h2 _

variable [Finite κ]

/-- **The derivative of the perturbations** at a field with limits. -/
theorem Family.exists_isTermDeriv (hP : P.IsAdapted Φ) (l : Λ) (hu : S.pairs.IsSmooth u)
    (hx : ∀ k, IsSmoothField (x k)) (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ) :
    ∃ B, P.IsTermDeriv l u B ∧ IsLayered τ B := by
  obtain ⟨R₀, hR₀⟩ := id hP
  have hR : 0 < max R₀ 1 := by positivity
  obtain ⟨A, hA, hL⟩ := P.exists_deriv l hu
  obtain ⟨C, hC⟩ := hL _ (h.isCompact_le (max R₀ 1))
  choose r δ hδ hux using hux
  choose D hD using fun k => (hux k).exists_fieldNorm_le (hδ k) hu (hx k) hR
  obtain ⟨D', hD'⟩ := Finite.bddAbove_range D
  obtain ⟨B, hB⟩ := S.pairs.exists_extension A (fun w => (hA w).1) (C := C + 2 * D'.toNNReal)
    fun w => by
      have hw := w.2.choose_spec.isSmooth
      have h0 := (h.isCompact_le (max R₀ 1)).measurableSet
      have h1 : eLpNorm ({x | τ x ≤ max R₀ 1}ᶜ.indicator (A w)) 2 T.volume ≤
          (2 * D'.toNNReal : ℝ≥0) * eLpNorm w.1 2 T.volume := by
        refine eLpNorm_le_of_isEndSystem h ((hA w).1.indicator h0.compl)
          hw.stronglyMeasurable.aestronglyMeasurable hR.le
            (fun x hx => indicator_of_notMem (not_not.2 hx) _) fun k t ht => ?_
        have ht' : t ∈ (Φ k).times := ((Φ k).mem_times t).2 (hR.trans ht)
        have hwt := (Φ k).isSmoothField_slice hw ht'
        refine (lintegral_mono fun y =>
          pow_le_pow_left' (enorm_indicator_le_enorm_self _ _) 2).trans
            (((Φ k).toNeck.lintegral_le hw ht' (isSmoothField_fieldDerivative
              (Φ k).datum.isTame.smooth ((Φ k).isSmoothField_slice hu ht') hwt)
                (fun y => Family.eq_pathEquiv_of_hasDerivAt ht' (hR₀ k l · t y
                  ((le_max_left _ _).trans_lt ht)) hu hw ((hA w).2 _))
                    ((hD k t ht _ hwt).trans (mul_le_mul_of_nonneg_right
                      ((hD' (mem_range_self k)).trans (Real.le_coe_toNNReal D'))
                        (Real.sqrt_nonneg _)))).trans_eq (by push_cast; rfl))
      rw [← indicator_self_add_compl {x | τ x ≤ max R₀ 1} (A w), ENNReal.coe_add, add_mul]
      exact (eLpNorm_add_le ((hA w).1.indicator h0) ((hA w).1.indicator h0.compl) one_le_two).trans
        (add_le_add (hC w) h1)
  have hB' : P.IsTermDeriv l u B := fun J w hJ => by
    have h1 := hB ⟨w, J, hJ⟩
    rw [Subtype.ext ((MetricBundle.isJet_smoothJet ⟨w, J, hJ⟩).eq hJ)] at h1
    filter_upwards [h1] with x hx
    exact hx ▸ (hA ⟨w, J, hJ⟩).2 x
  exact ⟨B, hB', hB'.isLayered h hP⟩

/-- The derivatives at two fields with the same limits differ by a compact operator. -/
theorem Family.IsTermDeriv.isCompactOperator_sub (hP : P.IsAdapted Φ) (hP' : P'.IsAdapted Φ)
    (hu : S.pairs.IsSmooth u) (hu' : S.pairs.IsSmooth u') (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (hux' : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x k) r δ)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B') :
    IsCompactOperator ((B - B') ∘L S.pairs.jetValue) := by
  refine S.pairs.isCompactOperator_comp_jetValue h.contMDiff h.isCompact_le fun ε hε => ?_
  obtain ⟨A, hA, -⟩ := P.exists_deriv l hu
  obtain ⟨A', hA', -⟩ := P'.exists_deriv l' hu'
  obtain ⟨R, hR⟩ := Family.exists_eLpNorm_sub_le h hP hP' hu hu' hx hux hux' (l := l) (l' := l')
    (Real.toNNReal_pos.2 hε)
  have h1 (w : S.pairs.smoothSections) (hw : ∀ x, τ x ≤ R → w.1 x = 0) :
      ‖(B - B') (S.pairs.jetValue (S.pairs.smoothJet w))‖ ≤
        ε * ‖S.pairs.jetValue (S.pairs.smoothJet w)‖ := by
    have h2 := hR w.1 (A w) (A' w) w.2.choose_spec.isSmooth hw (hA w).1 (hA' w).1 (hA w).2 (hA' w).2
    have h3 : (B - B') (S.pairs.jetValue (S.pairs.smoothJet w)) =ᵐ[T.volume] A w - A' w := by
      filter_upwards [hB _ _ (MetricBundle.isJet_smoothJet w), hB' _ _
        (MetricBundle.isJet_smoothJet w), Lp.coeFn_sub (B (S.pairs.jetValue (S.pairs.smoothJet w)))
          (B' (S.pairs.jetValue (S.pairs.smoothJet w)))] with x h4 h5 h6
      exact h6.trans (congrArg₂ (· - ·) (h4.unique ((hA w).2 x)) (h5.unique ((hA' w).2 x)))
    rw [← eLpNorm_congr_ae h3, ← eLpNorm_congr_ae (MetricBundle.isJet_smoothJet w).fst_ae_eq] at h2
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h2
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hε.le] at h4
  have hφ : IsBoundedCutoff T.frame fun x => PropertyP.stepCutoff R (τ x) :=
    MetricBundle.isBoundedCutoff_of_hasCompactSupport T
      ((PropertyP.contDiff_stepCutoff R).contMDiff.comp h.contMDiff)
        (.intro (h.isCompact_le (R + 1)) fun x hx => PropertyP.stepCutoff_eq_zero (not_le.1 hx).le)
  have h2 (f : Lp PairSpace 2 T.volume) : ‖(B - B') (f - PropertyP.lpSmul PairSpace hφ f)‖ ≤
      ε * ‖f - PropertyP.lpSmul PairSpace hφ f‖ := by
    refine (S.pairs.denseRange_jetValue.comp S.pairs.denseRange_smoothJet
      S.pairs.jetValue.continuous).induction_on f (isClosed_le (by fun_prop) (by fun_prop))
        fun w => ?_
    let w' : S.pairs.smoothSections := ⟨fun x => PropertyP.stepCutoff R (τ x) • w.1 x,
      S.pairs.jetSmul hφ (S.pairs.smoothJet w), (MetricBundle.isJet_smoothJet w).smulJet hφ⟩
    have h3 : S.pairs.smoothJet w' = S.pairs.jetSmul hφ (S.pairs.smoothJet w) :=
      Subtype.ext ((MetricBundle.isJet_smoothJet w').eq
        ((MetricBundle.isJet_smoothJet w).smulJet hφ))
    have h4 := h1 (w - w') fun x hx => by
      simp [w', PropertyP.stepCutoff_eq_one hx]
    rwa [map_sub, map_sub, h3, MetricBundle.jetValue_jetSmul] at h4
  refine ⟨R + 1, fun f hf => ?_⟩
  have h3 : PropertyP.lpSmul PairSpace hφ f = 0 := by
    refine Lp.ext ?_
    filter_upwards [hf, PropertyP.coeFn_lpSmul hφ f, Lp.coeFn_zero PairSpace 2 T.volume]
      with x h4 h5 h6
    rw [h5, h6]
    rcases le_or_gt (τ x) (R + 1) with hx | hx
    · rw [h4 hx, smul_zero, Pi.zero_apply]
    · rw [PropertyP.stepCutoff_eq_zero hx.le, zero_smul, Pi.zero_apply]
  simpa [h3] using h2 f

end FurtherProofs.MonopoleKnot.SpincBundle
