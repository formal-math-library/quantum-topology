/-
Fields on four-manifolds which tend to their limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndFunctions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FarOut
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineNorm

/-!
# Fields with limits at the ends

A field on a four-manifold with cylindrical ends which tends exponentially to pairs on the slices
tends to them uniformly, so it is bounded.  The linearised Seiberg-Witten equations at two fields
with the same limits differ by a compact operator.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasLimit D σ p x`: a path of pairs tends to the pair `x`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_contMDiff_path`: fields on an end as paths.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.exists_norm_sub_le`: uniform limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isSmooth_eq`: fields with given limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_norm_le_of_isAsymptotic`: fields with limits are
  bounded.
* `FurtherProofs.MonopoleKnot.SpincBundle.isCompactOperator_fieldMulL_pairProduct_sub`: the
  difference of the linearised equations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The norm on the unit interval only depends on the path near this interval. -/
theorem pathNormNat_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (k : ℕ)
    {z w : ℝ → MonopoleFloer.Field Y}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, z =ᶠ[𝓝 t] w) : pathNormNat e k z = pathNormNat e k w := by
  have h1 (j : ℕ) {t : ℝ} (ht : z =ᶠ[𝓝 t] w) : timeDeriv j z t = timeDeriv j w t :=
    Prod.ext (funext fun y => Filter.EventuallyEq.iteratedDeriv_eq j
      (ht.mono fun s hs => congrFun (congrArg Prod.fst hs) y))
      (funext fun y => Filter.EventuallyEq.iteratedDeriv_eq j
        (ht.mono fun s hs => congrFun (congrArg Prod.snd hs) y))
  rw [pathNormNat, pathNormNat]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => setIntegral_congr_fun measurableSet_Icc
    fun t ht => ?_)
  simp only [h1 j (h t ht)]

/-- Far out in the direction `σ` the path `p` of functions and pairs on the slice is in temporal
gauge, and it tends to the pair `x` exponentially, with all derivatives. -/
def SliceDatum.HasLimit (D : SliceDatum) (σ : ℝ)
    (p : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice))
    (x : MonopoleFloer.Field D.Slice) : Prop :=
  ∃ r, ∃ δ > 0, (∀ t, r < σ * t → p.1 t = 0) ∧ ∀ k, ∃ C, ∀ s > r,
    pathNormNat D.frame k (fun t => p.2 (σ * (s + t)) - x) ≤ C * Real.exp (-δ * s)

/-- **Paths which are equal up to a shift of the time** have the same limits. -/
theorem SliceDatum.HasLimit.shift {D : SliceDatum} {σ : ℝ}
    {p p' : (ℝ → D.Slice → ℝ) × (ℝ → MonopoleFloer.Field D.Slice)}
    {x : MonopoleFloer.Field D.Slice} (h : D.HasLimit σ p x) (hσ : σ * σ = 1) {a R : ℝ}
    (h' : ∀ t, R < σ * t → p'.1 t = p.1 (t + a) ∧ p'.2 t = p.2 (t + a)) : D.HasLimit σ p' x := by
  obtain ⟨r, δ, hδ, h1, h2⟩ := h
  refine ⟨max R (r - σ * a), δ, hδ, fun t ht => ?_, fun k => ?_⟩
  · obtain ⟨h3, h4⟩ := max_lt_iff.1 ht
    exact (h' t h3).1.trans (h1 _ (by linarith [mul_add σ t a]))
  · obtain ⟨C, hC⟩ := h2 k
    refine ⟨C * Real.exp (-δ * (σ * a)), fun s hs => ?_⟩
    obtain ⟨h3, h4⟩ := max_lt_iff.1 hs
    refine ((pathNormNat_congr k fun t ht => ?_).trans_le
      (hC (s + σ * a) (sub_lt_iff_lt_add.1 h4))).trans_eq ?_
    · filter_upwards [lt_mem_nhds (show R - s < t by linarith [ht.1])] with q hq
      have h5 : σ * (s + σ * a + q) = σ * (s + q) + a := by linear_combination a * hσ
      rw [h5, (h' _ (by rw [← mul_assoc, hσ]; linarith)).2]
    · rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- The norm of a pair on the cylinder without a component in the direction of the line. -/
theorem SliceDatum.norm_pathEquiv_zero_le (D : SliceDatum) (z : ℝ → MonopoleFloer.Field D.Slice)
    (p : ℝ × D.Slice) :
    ‖D.pathEquiv (0, z) p‖ ≤ ‖(z p.1).1 p.2‖ + ‖(z p.1).2 p.2‖ := by
  rw [← slicePair.norm_map, D.slicePair_pathEquiv, D.norm_toSection]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_extendedSection]
  have h1 (k : Fin 3) : (z p.1).1 p.2 k * (z p.1).1 p.2 k ≤ ‖(z p.1).1 p.2‖ ^ 2 := by
    have h2 := norm_le_pi_norm ((z p.1).1 p.2) k
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h3 := h1 0
  have h4 := h1 1
  have h5 := h1 2
  simp only [Fin.sum_univ_three, Pi.zero_apply, real_inner_self_eq_norm_sq, mul_zero]
  nlinarith [norm_nonneg ((z p.1).1 p.2), norm_nonneg ((z p.1).2 p.2)]

/-- Smooth pairs as constant paths. -/
theorem SliceDatum.isSmooth_pathEquiv_const (D : SliceDatum) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) : D.spinc.pairs.IsSmooth (D.pathEquiv (0, fun _ => x)) :=
  (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (c := 0)).2
    ((contMDiff_const (c := (0 : ℝ))).prodMk_space
      ((hx.1.comp contMDiff_snd).prodMk_space (hx.2.comp contMDiff_snd)))

private theorem exists_norm_toContinuousLinearMap_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) : ∃ C > 0, ∀ v, ‖(B v).toContinuousLinearMap‖ ≤ C * ‖v‖ :=
  B.toContinuousBilinearMap.bound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u u' : M → PairSpace}

/-- The paths of a field at a time are determined by its values on the slice. -/
theorem SpincBundle.Neck.time_slice_eq (N : S.Neck) {t : ℝ} {c : ℝ → N.datum.Slice → ℝ}
    {z : ℝ → MonopoleFloer.Field N.datum.Slice}
    (h : ∀ y, u (N.map (t, y)) = N.datum.pathEquiv (c, z) (t, y)) :
    N.time u t = c t ∧ N.slice u t = z t := by
  have h1 := N.datum.pathEquiv.injective (a₁ := (fun _ => N.time u t, fun _ => N.slice u t))
    (a₂ := (fun _ => c t, fun _ => z t))
      (funext fun p => (N.toPath_time_slice u (t, p.2)).trans (h p.2))
  exact ⟨congrFun (congrArg Prod.fst h1) 0, congrFun (congrArg Prod.snd h1) 0⟩

namespace SpincBundle.End

/-- **A smooth field on an end** is a smooth path on the slice from the time one on. -/
theorem exists_contMDiff_path (e : S.End) (hu : S.pairs.IsSmooth u) :
    ∃ (c : ℝ → e.datum.Slice → ℝ) (z : ℝ → MonopoleFloer.Field e.datum.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × e.datum.Slice => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) ∧
      ∀ t, 1 ≤ e.sign * t → c t = e.time u t ∧ z t = e.slice u t := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * (e.sign * t) - 1)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.mul contDiff_id)).sub contDiff_const)
  refine ⟨fun t => χ t • e.time u t, fun t => χ t • e.slice u t, (isSmooth_toPath
    e.datum.isLocalFrameOn e.datum.contMDiff_field e.datum.field_ne_zero
      (c := fun s => χ s • e.time u s) (z := fun s => χ s • e.slice u s)).1 ?_, fun t ht => ?_⟩
  · have h1 : e.datum.spinc.pairs.IsSmooth fun p => χ p.1 • u (e.map p) := by
      refine MetricBundle.isSmooth_iff.2 fun p => ?_
      rcases lt_or_ge (e.sign * p.1) (1 / 2) with hp | hp
      · refine (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_const.mul continuous_fst)
          continuous_const).mem_nhds hp] with q (hq : e.sign * q.1 < 1 / 2)
        have h2 : χ q.1 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [h2, zero_smul]
        rfl
      · exact MetricBundle.IsSmoothAt.smul ((hχ.contMDiff.comp contMDiff_fst) p)
          (((isIdentification_pairs e.isIdentification_plus).isSmoothAt_comp_iff
            ((e.toMetricEnd.mem_source_map p).2 (one_half_pos.trans_le hp))).2 (hu.isSmoothAt _))
    refine Eq.subst (motive := e.datum.spinc.pairs.IsSmooth) (funext fun p => ?_) h1
    exact ((toPath_smul _ _ _ _ _ _ _).trans (congrArg _ (e.toPath_time_slice u p))).symm
  · have h1 : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [h1]

variable {e : S.End} {x : MonopoleFloer.Field e.datum.Slice} {r R δ : ℝ}

/-- The limit of a field at an end is that of its path. -/
theorem hasLimit_iff : e.datum.HasLimit e.sign (e.time u, e.slice u) x ↔
    ∃ r, ∃ δ > 0, e.IsAsymptotic u x r δ :=
  ⟨fun ⟨r, δ, hδ, h1, h2⟩ => ⟨r, δ, hδ, h1, h2⟩,
    fun ⟨r, δ, hδ, h⟩ => ⟨r, δ, hδ, h.time_eq_zero, h.pathNorm_le⟩⟩

/-- A field which is constant far out tends to its limit. -/
theorem isAsymptotic_of_eq (h : ∀ t, R < e.sign * t → e.time u t = 0 ∧ e.slice u t = x) (δ : ℝ) :
    e.IsAsymptotic u x R δ where
  time_eq_zero t ht := (h t ht).1
  pathNorm_le k := ⟨0, fun s hs => by
    rw [zero_mul, pathNormNat, Finset.sum_eq_zero, Real.sqrt_zero]
    refine fun j _ => setIntegral_eq_zero_of_forall_eq_zero fun t ht =>
      fieldNorm_timeDeriv_eq_zero e.datum.isLocalFrameOn ?_ j _
    filter_upwards [lt_mem_nhds (show R - s < t by linarith [ht.1])] with q hq
    rw [(h _ (by rw [← mul_assoc, e.sign_mul_self]; linarith)).2, sub_self]⟩

/-- **A field tends to its limit uniformly.** -/
theorem IsAsymptotic.exists_norm_sub_le (h : e.IsAsymptotic u x r δ) (hδ : 0 < δ)
    (hu : S.pairs.IsSmooth u) (hx : IsSmoothField x) {η : ℝ} (hη : 0 < η) :
    ∃ R, ∀ t, R < e.sign * t → ∀ y, ‖u (e.map (t, y)) -
      e.datum.pathEquiv (0, fun _ => x) (t, y)‖ ≤ η := by
  obtain ⟨c, z, hz, hcz⟩ := e.exists_contMDiff_path hu
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  obtain ⟨A, hA, h1⟩ := exists_norm_le_fieldNorm e.datum.isLocalFrameOn
  obtain ⟨B, hB, h2⟩ := exists_fieldNorm_le_pathNormNat e.datum.isLocalFrameOn 2
  obtain ⟨C, hC⟩ := h.pathNorm_le 3
  have h3 : Tendsto (fun s => 2 * A * (B * (C * Real.exp (-δ * s)))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun s => Real.exp (-δ * s)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))
    simpa using ((h4.const_mul C).const_mul B).const_mul (2 * A)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h3.eventually_le_const hη)
  refine ⟨max R (max r 1), fun t ht y => ?_⟩
  obtain ⟨htR, htr, ht1⟩ : R < e.sign * t ∧ r < e.sign * t ∧ 1 < e.sign * t := by
    simpa using ht
  set s := e.sign * t
  have hts : e.sign * s = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have h5 : IsSmoothFamily fun q => z (e.sign * (s + q)) - x := by
    have h6 := isSmoothFamily_comp hzs (contDiff_const.mul (contDiff_const.add contDiff_id) :
      ContDiff ℝ ∞ fun q : ℝ => e.sign * (s + q))
    exact ⟨h6.1.sub (hx.1.comp contMDiff_snd), h6.2.sub (hx.2.comp contMDiff_snd)⟩
  have h6 : pathNormNat e.datum.frame 3 (fun q => z (e.sign * (s + q)) - x) =
      pathNormNat e.datum.frame 3 fun q => e.slice u (e.sign * (s + q)) - x := by
    refine pathNormNat_congr 3 fun q hq => ?_
    filter_upwards [lt_mem_nhds (show 1 - s < q by linarith [hq.1])] with q' hq'
    rw [(hcz _ (by rw [← mul_assoc, e.sign_mul_self]; linarith)).2]
  have h7 := (h2 _ h5 0 ⟨le_rfl, zero_le_one⟩).trans
    (mul_le_mul_of_nonneg_left (h6.trans_le (hC s htr)) hB)
  have h8 : z (e.sign * (s + 0)) = e.slice u t := by rw [add_zero, hts, (hcz t ht1.le).2]
  rw [h8] at h7
  have h9 : u (e.map (t, y)) - e.datum.pathEquiv (0, fun _ => x) (t, y) =
      e.datum.pathEquiv (0, fun _ => e.slice u t - x) (t, y) := by
    refine sub_eq_of_eq_add ?_
    rw [← e.toPath_time_slice u (t, y)]
    refine Eq.trans ?_ (toPath_add e.datum.isLocalFrameOn e.datum.contMDiff_field
      e.datum.field_ne_zero 0 0 (fun _ => e.slice u t - x) (fun _ => x) (t, y))
    simp only [toPath, h.time_eq_zero t htr, Pi.add_apply, sub_add_cancel, Pi.zero_apply, add_zero]
  have h10 := h1 (e.slice u t - x) (h8 ▸ isSmoothField_slice h5 0) y
  rw [h9]
  refine (e.datum.norm_pathEquiv_zero_le _ _).trans ((add_le_add h10.1 h10.2).trans ?_)
  linarith [mul_le_mul_of_nonneg_left h7 hA, hR s htR.le]

end SpincBundle.End

namespace SpincBundle

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → S.End}
  {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- **Fields with given limits.**  There are smooth fields which are constant far out, with given
values. -/
theorem exists_isSmooth_eq (hx : ∀ k, IsSmoothField (x k)) :
    ∃ u₀ R, S.pairs.IsSmooth u₀ ∧
      ∀ k t, R < (Φ k).sign * t → (Φ k).time u₀ t = 0 ∧ (Φ k).slice u₀ t = x k := by
  classical
  set f : ∀ k, ℝ × (Φ k).datum.Slice → PairSpace := fun k p =>
    Real.smoothTransition (2 * ((Φ k).sign * p.1) - 1) • (Φ k).datum.pathEquiv (0, fun _ => x k) p
  have : Inhabited PairSpace := ⟨0⟩
  obtain ⟨B₀, hB₀⟩ := h.exists_map_eq_apply f
  set B : M → PairSpace := fun x => if τ x < 1 / 2 then 0 else B₀ x
  have hB (k : κ) (p) (hp : p ∈ (Φ k).toMetricEnd.map.source) :
      B ((Φ k).toMetricEnd.map p) = f k p := by
    show (if τ _ < 1 / 2 then (0 : PairSpace) else B₀ _) = _
    rw [h.apply_map k p hp]
    split_ifs with h1
    · show _ = Real.smoothTransition (2 * ((Φ k).toMetricEnd.sign * p.1) - 1) • _
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
    · exact hB₀ k p hp
  have hf (k : κ) : (Φ k).datum.spinc.pairs.IsSmooth (f k) :=
    ((Φ k).datum.isSmooth_pathEquiv_const (hx k)).smul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_const.mul contDiff_id)).sub
        contDiff_const) |>.contMDiff.comp contMDiff_fst)
  refine ⟨B, 1, MetricBundle.isSmooth_iff.2 fun x => ?_, fun k t ht => ?_⟩
  · rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      exact if_pos hy
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith)
      refine ((isIdentification_pairs (Φ k).isIdentification_plus).isSmoothAt_comp_iff hp).1
        (((hf k).isSmoothAt p).congr_of_eventuallyEq ?_)
      filter_upwards [(Φ k).toMetricEnd.map.open_source.mem_nhds hp] with q hq using hB k q hq
  · refine (Φ k).time_slice_eq (c := 0) (z := fun _ => x k) fun y => ?_
    refine (hB k (t, y) (((Φ k).toMetricEnd.mem_source_map _).2 (one_pos.trans ht))).trans ?_
    show Real.smoothTransition _ • _ = _
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    rfl

variable [Finite κ]

/-- **Fields with limits are bounded.** -/
theorem exists_norm_le_of_isAsymptotic (hu : S.pairs.IsSmooth u)
    (hx : ∀ k, IsSmoothField (x k)) (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ) :
    ∃ C, ∀ y, ‖u y‖ ≤ C := by
  choose r δ hδ hr using hux
  choose R hR using fun k => (hr k).exists_norm_sub_le (hδ k) hu (hx k) one_pos
  choose C hC using fun k => (isCompact_range (((Φ k).datum.isSmooth_pathEquiv_const
    (hx k)).continuous_norm.comp (Continuous.prodMk_right (0 : ℝ)))).bddAbove
  obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
  obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
  obtain ⟨D, hD⟩ := (h.isCompact_le (max R' 0)).exists_bound_of_continuousOn
    hu.continuous_norm.continuousOn
  refine ⟨max D (1 + C'), fun y => ?_⟩
  rcases le_or_gt (τ y) (max R' 0) with hy | hy
  · exact ((norm_norm _).symm.trans_le (hD y hy)).trans (le_max_left _ _)
  · obtain ⟨hyR, hy0⟩ := max_lt_iff.1 hy
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
    rw [h.apply_map k p hp] at hyR
    have h1 := hR k p.1 ((hR' ⟨k, rfl⟩).trans_lt hyR) p.2
    refine ((norm_le_norm_sub_add _ _).trans (add_le_add h1 ?_)).trans (le_max_right _ _)
    exact (hC k ⟨p.2, rfl⟩).trans (hC' ⟨k, rfl⟩)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **The linearised equations at two fields with the same limits** differ by a compact operator. -/
theorem isCompactOperator_fieldMulL_pairProduct_sub (hu : S.pairs.IsSmooth u)
    (hu' : S.pairs.IsSmooth u') (hx : ∀ k, IsSmoothField (x k))
    (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (hux' : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u' (x k) r δ)
    (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
    (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T.volume) :
    IsCompactOperator ((fieldMulL T.volume _ hm - fieldMulL T.volume _ hm') ∘L
      S.pairs.jetValue) := by
  refine S.pairs.isCompactOperator_comp_jetValue h.contMDiff h.isCompact_le fun ε hε => ?_
  obtain ⟨D, hD, hDv⟩ := exists_norm_toContinuousLinearMap_le pairProduct
  have hη : 0 < ε / (2 * D) := by positivity
  choose r δ hδ hr using hux
  choose r' δ' hδ' hr' using hux'
  choose R hR using fun k => (hr k).exists_norm_sub_le (hδ k) hu (hx k) hη
  choose R' hR' using fun k => (hr' k).exists_norm_sub_le (hδ' k) hu' (hx k) hη
  obtain ⟨C, hC⟩ := (finite_range R).bddAbove
  obtain ⟨C', hC'⟩ := (finite_range R').bddAbove
  refine ⟨max 0 (max C C'), fun f hf => ?_⟩
  have h1 : fieldMulL T.volume _ hm - fieldMulL T.volume _ hm' =
      fieldMulL T.volume _ (hm.sub hm') :=
    (map_sub _ _ _).symm.trans (congrArg _ (MemLp.toLp_sub hm hm').symm)
  rw [h1]
  refine norm_fieldMulL_apply_le _ f ?_
  filter_upwards [hf] with y hy hfy
  have hyC := not_le.1 fun h2 => hfy (hy h2)
  obtain ⟨hy0, hyC, hyC'⟩ : 0 < τ y ∧ C < τ y ∧ C' < τ y := by simpa using hyC
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
  rw [h.apply_map k p hp] at hyC hyC'
  have h2 := hR k p.1 ((hC ⟨k, rfl⟩).trans_lt hyC) p.2
  have h3 := hR' k p.1 ((hC' ⟨k, rfl⟩).trans_lt hyC') p.2
  have h4 := (norm_sub_le_norm_sub_add_norm_sub (u ((Φ k).map p))
    ((Φ k).datum.pathEquiv (0, fun _ => x k) p) (u' ((Φ k).map p))).trans
      (add_le_add h2 ((norm_sub_rev _ _).trans_le h3))
  have h5 : (pairProduct (u ((Φ k).map p))).toContinuousLinearMap -
      (pairProduct (u' ((Φ k).map p))).toContinuousLinearMap =
        (pairProduct (u ((Φ k).map p) - u' ((Φ k).map p))).toContinuousLinearMap := by
    rw [map_sub, map_sub]
  refine (congrArg norm h5).trans_le ((hDv _).trans ((mul_le_mul_of_nonneg_left h4 hD.le).trans ?_))
  field_simp
  norm_num

end SpincBundle

end FurtherProofs.MonopoleKnot
