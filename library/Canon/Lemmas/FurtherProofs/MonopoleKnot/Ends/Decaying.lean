/-
Fields on four-manifolds with limits at the ends are bounded with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Exponential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Smooth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.PathLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.PathOrders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits

/-!
# Decay with all derivatives

Let `u` be a smooth field on a four-manifold with cylindrical ends which tends to pairs on the
slices, exponentially in the Sobolev norms of paths.  Then all covariant derivatives of `u` are
bounded.  If the limits are zero, then they decay exponentially, so `u` is of class `L²_2`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.End.exists_orderSize_le`: the derivatives at a time are
  bounded by the Sobolev norms of the slices at the times near it.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_orderSize_le_exp`: fields which tend to zero.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_orderSize_le_of_isAsymptotic`: fields with
  limits.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isSecondJet_of_isAsymptotic`: fields which tend
  to zero are of class `L²_2`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot hiding cylinderFrame isLocalFrameOn_cylinderFrame

/-- The covariant derivatives of a path of pairs are bounded by the Sobolev norms of the path. -/
theorem SliceDatum.exists_orderSize_le_pathNormNat (D : SliceDatum) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ z, IsSmoothFamily z → ∀ p : ℝ × D.Slice,
      D.spinc.pairs.orderSize m (D.pathEquiv (0, z)) p ≤
        C * ENNReal.ofReal (pathNormNat D.frame (m + 4) fun s => z (p.1 - 1 / 2 + s)) := by
  have he := isLocalFrameOn_cylinderFrame D.isLocalFrameOn
  have hd : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
  have hL : ({1 / 2} : Set ℝ) ×ˢ (univ : Set D.Slice) ⊆ interior (Icc 0 1 ×ˢ univ) := by
    rw [interior_prod_eq, interior_Icc, interior_univ]
    exact prod_mono (by norm_num) subset_rfl
  obtain ⟨C₁, h1⟩ := D.exists_orderSize_pathEquiv_le m
  obtain ⟨C₂, h2⟩ := exists_supSize_le he (isCompact_singleton.prod isCompact_univ) hL m
    ((Fin 3 → ℝ) × ℍ[ℝ])
  obtain ⟨C₃, h3⟩ := exists_pathNormNat_le D.isLocalFrameOn (m + 4)
  rw [hd] at h2
  set B := ContinuousLinearMap.inr ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])
  refine ⟨C₁ * (‖B‖₊ * (C₂ * C₃)), fun z hz p => ?_⟩
  have hz' : IsSmoothFamily fun s => z (p.1 - 1 / 2 + s) :=
    isSmoothFamily_comp hz (contDiff_const.add contDiff_id)
  have h4 : D.spinc.pairs.orderSize m (D.pathEquiv (0, z)) p =
      D.spinc.pairs.orderSize m (D.pathEquiv (0, fun s => z (p.1 - 1 / 2 + s))) (1 / 2, p.2) := by
    have h5 := orderSize_comp_add ((isSmooth_pathEquiv (w := (0, z))).2
      ((contMDiff_const (c := (0 : ℝ))).prodMk_space (hz.1.prodMk_space hz.2))) m (p.1 - 1 / 2)
        (1 / 2, p.2)
    rw [add_sub_cancel] at h5
    refine h5.symm.trans (congrFun (congrArg _ (funext fun q => ?_)) _)
    exact congrArg (fun t => D.pathEquiv (0, fun _ => z t) (0, q.2)) (add_comm q.1 (p.1 - 1 / 2))
  rw [h4, ENNReal.coe_mul, mul_assoc, ENNReal.coe_mul, mul_assoc, ENNReal.coe_mul, mul_assoc]
  refine (h1 _ ((contMDiff_const (c := (0 : ℝ))).prodMk_space
    (hz'.1.prodMk_space hz'.2)) _).trans (mul_le_mul' le_rfl ?_)
  have hc := contMDiff_cylinderField hz'
  exact (supSize_clm_le he B hc).trans (mul_le_mul' le_rfl ((supSize_mono (by simp)).trans
    ((h2 _ hc).trans (mul_le_mul' le_rfl (h3 _ hz').2))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u w : M → PairSpace}

/-- **The covariant derivatives of a field on an end** are bounded by the Sobolev norms of the path
of its slices, where the component in the direction of the time vanishes. -/
theorem SpincBundle.End.exists_orderSize_le (e : S.End) (m : ℕ) : ∃ C : ℝ≥0, ∀ w,
    S.pairs.IsSmooth w → ∀ s > (1 : ℝ), (∀ t ∈ Icc s (s + 1), e.time w (e.sign * t) = 0) → ∀ y,
      S.pairs.orderSize m w (e.map (e.sign * (s + 1 / 2), y)) ≤ C * ENNReal.ofReal
        (pathNormNat e.datum.frame (m + 4) fun t => e.slice w (e.sign * (s + t))) := by
  obtain ⟨C, hC⟩ := e.datum.exists_orderSize_le_pathNormNat m
  refine ⟨C, fun w hw s hs ht y => ?_⟩
  obtain ⟨c, z, hz, hcz⟩ := e.exists_contMDiff_path hw
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  set p : ℝ × e.datum.Slice := (e.sign * (s + 1 / 2), y)
  have hes (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have hp : e.sign * p.1 = s + 1 / 2 := hes _
  have hps : p ∈ e.toMetricEnd.map.source := (e.toMetricEnd.mem_source_map p).2 (by
    show 0 < e.sign * p.1
    linarith)
  have h1 : w ∘ e.map =ᶠ[𝓝 p] e.datum.pathEquiv (0, z) := by
    have h2 : Continuous fun q : ℝ × e.datum.Slice => e.sign * q.1 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const h2).mem_nhds (show s < e.sign * p.1 by linarith),
      (isOpen_lt h2 continuous_const).mem_nhds (show e.sign * p.1 < s + 1 by linarith)]
        with q (hq : s < e.sign * q.1) (hq1 : e.sign * q.1 < s + 1)
    refine (e.toPath_time_slice w q).symm.trans ?_
    have h3 := ht _ ⟨hq.le, hq1.le⟩
    rw [hes] at h3
    show toPath _ _ _ _ _ q = toPath _ _ _ 0 z q
    simp only [toPath, h3, (hcz q.1 (hs.trans hq).le).2, Pi.zero_apply]
  rw [← (isIdentification_pairs e.isIdentification_plus).orderSize_comp m hps (hw.isSmoothAt _)]
  refine (MetricBundle.orderSize_congr_of_eventuallyEq m h1).trans_le ((hC z hzs p).trans
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)))
  have h2 {f g : ℝ → ℝ} (hf : Continuous f) (hfg : ∀ q, f q = g q) {t : ℝ}
      (ht : 1 < e.sign * f t) : (fun q => z (f q)) =ᶠ[𝓝 t] fun q => e.slice w (g q) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul hf)).mem_nhds ht] with q hq
    rw [(hcz _ (le_of_lt hq)).2, hfg]
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with h4 | h4
  · refine (pathNormNat_congr _ fun t ht => h2 (by fun_prop) (fun q => ?_) ?_).le
    · simp only [p, h4]; ring
    · simp only [p, h4]; linarith [ht.1]
  · refine ((pathNormNat_reverse e.datum.isLocalFrameOn _
      (isSmoothFamily_comp hzs (contDiff_const.add contDiff_id))).symm.trans
        (pathNormNat_congr _ fun t ht => h2 (by fun_prop) (fun q => ?_) ?_)).le
    · simp only [p, h4, id]; ring
    · simp only [p, h4, id]; linarith [ht.1]

/-- The slices of a sum. -/
theorem SpincBundle.Neck.time_slice_add (N : S.Neck) (u w : M → PairSpace) (t : ℝ) :
    N.time (u + w) t = N.time u t + N.time w t ∧
      N.slice (u + w) t = N.slice u t + N.slice w t :=
  N.time_slice_eq (c := N.time u + N.time w) (z := N.slice u + N.slice w) fun y =>
    (congrArg₂ (· + ·) (N.toPath_time_slice u (t, y)) (N.toPath_time_slice w (t, y))).symm.trans
      (toPath_add _ _ _ _ _ _ _ (t, y)).symm

/-- A field which tends to a pair is a constant field and one which tends to zero. -/
theorem SpincBundle.End.IsAsymptotic.sub_of_eq {e : S.End} {x : MonopoleFloer.Field e.datum.Slice}
    {r R δ : ℝ} (h : e.IsAsymptotic (u + w) x r δ)
    (hu : ∀ t, R < e.sign * t → e.time u t = 0 ∧ e.slice u t = x) :
    e.IsAsymptotic w 0 (max r R) δ := by
  have h1 (t : ℝ) (ht : max r R < e.sign * t) :
      e.time w t = 0 ∧ e.slice w t = e.slice (u + w) t - x := by
    obtain ⟨h2, h3⟩ := e.time_slice_add u w t
    obtain ⟨h4, h5⟩ := hu t ((le_max_right _ _).trans_lt ht)
    rw [h4, zero_add, h.time_eq_zero t ((le_max_left _ _).trans_lt ht)] at h2
    exact ⟨h2.symm, by rw [h3, h5, add_sub_cancel_left]⟩
  refine ⟨fun t ht => (h1 t ht).1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h.pathNorm_le k
  refine ⟨C, fun s hs => (pathNormNat_congr k fun t ht => ?_).trans_le
    (hC s ((le_max_left _ _).trans_lt hs))⟩
  filter_upwards [lt_mem_nhds (show max r R - s < t by linarith [ht.1])] with q hq
  rw [sub_zero, (h1 _ (by rw [← mul_assoc, e.sign_mul_self]; linarith)).2]

/-- The covariant derivatives of a smooth field are bounded on compact sets. -/
private theorem exists_orderSize_le (hu : S.pairs.IsSmooth u) {K : Set M} (hK : IsCompact K)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ y ∈ K, S.pairs.orderSize m u y ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (ENNReal.continuousOn_toNNReal.comp_continuous
    (hu.continuous_orderSize m) (S.pairs.orderSize_ne_top u m)).continuousOn
  exact ⟨C, fun y hy => (ENNReal.coe_toNNReal (S.pairs.orderSize_ne_top u m y)).symm.trans_le
    (ENNReal.coe_le_coe.2 (hC ⟨y, hy, rfl⟩))⟩

/-- The norms of a section and of its first two covariant derivatives are at most their sum. -/
theorem enorm_le_orderSize_two {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) (f : M → V) (x : M) :
    ‖f x‖ₑ ≤ F.orderSize 2 f x ∧ ‖F.gradient f x‖ₑ ≤ F.orderSize 2 f x ∧
      ‖F.forms.gradient (F.gradient f) x‖ₑ ≤ F.orderSize 2 f x := by
  rw [F.orderSize_succ, F.forms.orderSize_succ, F.forms.forms.orderSize_zero]
  exact ⟨le_self_add, le_self_add.trans le_add_self, le_add_self.trans le_add_self⟩

namespace SpincBundle

variable {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → S.End}
  (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
include h

/-- **Fields which tend to zero at the ends** do so with all covariant derivatives. -/
theorem exists_orderSize_le_exp (hw : S.pairs.IsSmooth w)
    (h0 : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic w 0 r δ) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ y,
      S.pairs.orderSize m w y ≤ C * ENNReal.ofReal (Real.exp (-δ * τ y)) := by
  choose r δ hδ hr using h0
  obtain ⟨δ₀, hδ₀', hδ₀⟩ : ∃ δ₀, (∀ k, δ₀ ≤ δ k) ∧ 0 < δ₀ :=
    ((Filter.eventually_all.2 fun k => Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iic_mem_nhds (hδ k))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  obtain ⟨R, hR⟩ := (finite_range r).bddAbove
  refine ⟨δ₀, hδ₀, fun m => ?_⟩
  choose A hA using fun k => (Φ k).exists_orderSize_le m
  choose B hB using fun k => (hr k).pathNorm_le (m + 4)
  obtain ⟨C, hC⟩ := (finite_range fun k => A k * (B k * Real.exp (δ k / 2)).toNNReal).bddAbove
  obtain ⟨D, hD⟩ := exists_orderSize_le hw (h.isCompact_le (max R 1 + 1 / 2)) m
  have hk (k : κ) (p : ℝ × (Φ k).datum.Slice) (hp : max R 1 + 1 / 2 < (Φ k).sign * p.1) :
      S.pairs.orderSize m w ((Φ k).map p) ≤
        C * ENNReal.ofReal (Real.exp (-δ₀ * ((Φ k).sign * p.1))) := by
    obtain ⟨s, hs⟩ : ∃ s, (Φ k).sign * p.1 = s + 1 / 2 := ⟨_, (sub_add_cancel _ _).symm⟩
    rw [hs] at hp ⊢
    obtain ⟨hsR, hs1⟩ := max_lt_iff.1 (lt_of_add_lt_add_right hp)
    have hsr : r k < s := (hR ⟨k, rfl⟩).trans_lt hsR
    have h1 := hA k w hw s hs1 (fun t ht => (hr k).time_eq_zero _ (by
      rw [← mul_assoc, (Φ k).sign_mul_self]; linarith [ht.1])) p.2
    rw [← hs, ← mul_assoc, (Φ k).sign_mul_self, one_mul] at h1
    refine h1.trans (le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (hC ⟨k, rfl⟩)) le_rfl))
    have h2 : B k * Real.exp (-δ k * s) =
        B k * Real.exp (δ k / 2) * Real.exp (-δ k * (s + 1 / 2)) := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    have h3 := hB k s hsr
    simp only [sub_zero] at h3
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ((ENNReal.ofReal_le_ofReal (h3.trans_eq h2)).trans ?_)
    rw [ENNReal.ofReal_mul' (Real.exp_pos _).le]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith [hδ₀' k]
  refine ⟨max C (D * (Real.exp (δ₀ * (max R 1 + 1 / 2))).toNNReal), fun y => ?_⟩
  rcases le_or_gt (τ y) (max R 1 + 1 / 2) with hy | hy
  · refine (hD y hy).trans (le_trans ?_ (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _))
      le_rfl))
    rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    refine le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_))
    nlinarith
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := y) (by linarith [le_max_right R 1])
    rw [h.apply_map k p hp] at hy ⊢
    exact (hk k p hy).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl)

variable {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice}

/-- **Fields which are constant far out** are bounded with all covariant derivatives. -/
theorem exists_orderSize_le_of_eq (hu : S.pairs.IsSmooth u) {R : ℝ}
    (hx : ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ y, S.pairs.orderSize m u y ≤ C := by
  have hx' (k : κ) : IsSmoothField (x k) := by
    have h1 : (Φ k).sign * ((Φ k).sign * (|R| + 1)) = |R| + 1 := by
      rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
    rw [← (hx k ((Φ k).sign * (|R| + 1)) (by linarith [le_abs_self R])).2]
    refine (Φ k).isSmoothField_slice hu ?_
    rw [(Φ k).mem_times, h1]
    positivity
  have hc (k : κ) := (Φ k).datum.isSmooth_pathEquiv_const (hx' k)
  choose D hD using fun k => exists_orderSize_le (hc k)
    (isCompact_singleton (x := (0 : ℝ)).prod isCompact_univ) m
  obtain ⟨C, hC⟩ := (finite_range D).bddAbove
  have hk (k : κ) (p : ℝ × (Φ k).datum.Slice) (hp : max R 0 < (Φ k).sign * p.1) :
      S.pairs.orderSize m u ((Φ k).map p) ≤ C := by
    obtain ⟨hpR, hp0⟩ := max_lt_iff.1 hp
    have h1 : u ∘ (Φ k).map =ᶠ[𝓝 p] (Φ k).datum.pathEquiv (0, fun _ => x k) := by
      filter_upwards [(isOpen_lt continuous_const
        (continuous_const.mul continuous_fst)).mem_nhds hpR] with q (hq : R < (Φ k).sign * q.1)
      refine ((Φ k).toPath_time_slice u q).symm.trans ?_
      simp only [toPath, hx k q.1 hq]
      rfl
    have h2 := SliceDatum.orderSize_comp_add (hc k) m p.1 (0, p.2)
    rw [zero_add] at h2
    rw [← (isIdentification_pairs (Φ k).isIdentification_plus).orderSize_comp m
      (((Φ k).toMetricEnd.mem_source_map p).2 hp0) (hu.isSmoothAt _),
      MetricBundle.orderSize_congr_of_eventuallyEq m h1]
    exact h2.symm.trans_le ((hD k (0, p.2) ⟨rfl, trivial⟩).trans
      (ENNReal.coe_le_coe.2 (hC ⟨k, rfl⟩)))
  obtain ⟨C', hC'⟩ := exists_orderSize_le hu (h.isCompact_le (max R 0)) m
  refine ⟨max C' C, fun y => ?_⟩
  rcases le_or_gt (τ y) (max R 0) with hy | hy
  · exact (hC' y hy).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := y) ((le_max_right _ _).trans_lt hy)
    rw [h.apply_map k p hp] at hy
    exact (hk k p hy).trans (ENNReal.coe_le_coe.2 (le_max_right _ _))

/-- **Fields with limits** are bounded with all covariant derivatives. -/
theorem exists_orderSize_le_of_isAsymptotic (hu : S.pairs.IsSmooth u)
    (hx : ∀ k, IsSmoothField (x k)) (hux : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ y, S.pairs.orderSize m u y ≤ C := by
  obtain ⟨v, R, hv, hvR⟩ := exists_isSmooth_eq h hx
  have hw : S.pairs.IsSmooth (u - v) := hu.sub hv
  obtain ⟨δ, hδ, h1⟩ := exists_orderSize_le_exp h hw fun k => by
    obtain ⟨r, δ, hδ, hr⟩ := hux k
    exact ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := v) (by rwa [add_sub_cancel]) (hvR k)⟩
  obtain ⟨C, hC⟩ := h1 m
  obtain ⟨C', hC'⟩ := exists_orderSize_le_of_eq h hv hvR m
  obtain ⟨A, hA⟩ := exists_orderSize_le hw (h.isCompact_le 0) m
  refine ⟨max A C + C', fun y => ?_⟩
  have h2 := MetricBundle.orderSize_add_le m hw hv y
  simp only [Pi.sub_apply, sub_add_cancel] at h2
  refine h2.trans ((add_le_add ?_ (hC' y)).trans_eq (ENNReal.coe_add _ _).symm)
  rcases le_or_gt (τ y) 0 with hy | hy
  · exact (hA y hy).trans (ENNReal.coe_le_coe.2 (le_max_left _ _))
  · refine (hC y).trans ((mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.2
      (Real.exp_le_one_iff.2 ?_))).trans (ENNReal.coe_le_coe.2 (le_max_right _ _)))
    nlinarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Fields which tend to zero at the ends** are of class `L²_2`. -/
theorem exists_isSecondJet_of_isAsymptotic (hw : S.pairs.IsSmooth w)
    (h0 : ∀ k, ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic w 0 r δ) :
    ∃ J : S.pairs.secondJets, S.pairs.IsSecondJet J.1 w := by
  obtain ⟨δ, hδ, h1⟩ := exists_orderSize_le_exp h hw h0
  obtain ⟨C, hC⟩ := h1 2
  have hc : Continuous fun y => Real.exp (-δ * τ y) :=
    Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
  have h2 : MemLp (fun y => Real.exp (-δ * τ y)) 2 T.volume := by
    refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
      ((h.integrable_exp (mul_pos two_pos hδ)).congr (.of_forall fun y => ?_))
    simp only [sq, ← Real.exp_add]
    ring_nf
  have h3 {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {F : MetricBundle T V} {g : M → V} (hg : F.IsSmooth g)
      (h4 : ∀ y, ‖g y‖ₑ ≤ S.pairs.orderSize 2 w y) : MemLp g 2 T.volume := by
    refine (h2.const_mul (C : ℝ)).mono' hg.stronglyMeasurable.aestronglyMeasurable
      (.of_forall fun y => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
    rw [ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact (h4 y).trans (hC y)
  have hg := MetricBundle.isSmooth_gradient hw
  exact MetricBundle.exists_isSecondJet_of_memLp h.isSecondExhaustion hw
    (h3 hw fun y => (enorm_le_orderSize_two _ _ y).1)
    (h3 hg fun y => (enorm_le_orderSize_two _ _ y).2.1)
    (h3 (MetricBundle.isSmooth_gradient hg) fun y => (enorm_le_orderSize_two _ _ y).2.2)

end SpincBundle

end FurtherProofs.MonopoleKnot
