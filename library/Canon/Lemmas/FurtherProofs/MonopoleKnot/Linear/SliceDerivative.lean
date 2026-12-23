/-
The derivative of the perturbation of the slices of a neck.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Asymptotic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialLinear
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The derivative of the perturbation of the slices

On a neck the Seiberg-Witten equations are perturbed slice by slice.  The derivative of this term is
bounded over compact sets of times for the norm of square-integrable pairs, and on an end it tends
to the derivative at the limit.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_term`: the derivative.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_fieldNorm_le`: it is bounded.
* `FurtherProofs.MonopoleKnot.SpincBundle.End.IsAsymptotic.exists_fieldNorm_sub_le`: it converges
  on the ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MonopoleFloer Filter MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {u w : M → PairSpace}

namespace Neck

variable (N : S.Neck)

/-- The slices of a field depend linearly on it. -/
theorem slice_add_smul (u w : M → PairSpace) (s t : ℝ) :
    N.slice (u + s • w) t = N.slice u t + s • N.slice w t := by
  have h : N.datum.pathEquiv.symm (fun p => (u + s • w) (N.map p)) =
      (N.time u + fun t => s • N.time w t, N.slice u + fun t => s • N.slice w t) := by
    refine N.datum.pathEquiv.symm_apply_eq.2 (funext fun p => ?_)
    refine Eq.trans ?_ (toPath_add _ _ _ _ _ _ _ p).symm
    rw [toPath_time_slice, toPath_smul _ _ _ _ _ _ fun _ => s, toPath_time_slice]
    rfl
  exact congrFun (congrArg Prod.snd h) t

theorem slice_add (u w : M → PairSpace) (t : ℝ) :
    N.slice (u + w) t = N.slice u t + N.slice w t := by
  simpa only [one_smul] using N.slice_add_smul u w 1 t

theorem slice_smul (c : ℝ) (w : M → PairSpace) (t : ℝ) :
    N.slice (c • w) t = c • N.slice w t := by
  have h : N.slice 0 t = 0 := by simpa using N.slice_add 0 0 t
  simpa [h] using N.slice_add_smul 0 w c t

/-- **The derivative of the perturbation** of the slices of a neck. -/
theorem hasDerivAt_term (β : ℝ → ℝ) (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) {t : ℝ}
    (ht : t ∈ N.times) (y : N.datum.Slice) :
    HasDerivAt (fun s : ℝ => N.term β (u + s • w) (N.map (t, y)))
      (β t • N.datum.pathEquiv (0, fun t => fieldDerivative N.datum.perturbation ![N.slice w t]
        (N.slice u t)) (t, y)) 0 := by
  have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
  have h1 (s : ℝ) : N.term β (u + s • w) (N.map (t, y)) = β t • N.datum.pathEquiv
      (0, fun t => N.datum.perturbation (N.slice u t + s • N.slice w t)) (t, y) := by
    rw [term, if_pos (N.map.map_source hy), N.map.left_inv hy]
    simp only [slice_add_smul]
  have h2 := IsSmoothMap.hasDerivAt_line N.datum.isTame.smooth (isSmoothField_slice hu ht)
    (isSmoothField_slice hw ht) y
  simp only [h1]
  exact (hasDerivAt_toPath _ _ _ h2.1 h2.2).const_smul (β t)

/-- Over a compact set of times a smooth field is a smooth path. -/
theorem exists_isSmoothFamily (hu : S.pairs.IsSmooth u) {J : Set ℝ} (hJ : IsCompact J)
    (hJ' : J ⊆ N.times) : ∃ z, IsSmoothFamily z ∧ ∀ᶠ t in 𝓝ˢ J, z t = N.slice u t := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ) (n := ⊤)
    N.isOpen_times.isClosed_compl hJ.isClosed (disjoint_compl_left_iff_subset.2 hJ')
  have h2 (t : ℝ) : ∃ z, IsSmoothFamily z ∧ ∀ᶠ s in 𝓝 t, χ s • N.slice u s = z s := by
    by_cases ht : t ∈ N.times
    · obtain ⟨c, z, hz, hcz⟩ := exists_path hu (N.isOpen_times.mem_nhds ht)
      exact ⟨_, isSmoothFamily_smul ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
        (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩ χ.contMDiff.contDiff,
          hcz.mono fun s hs => by rw [hs.2]⟩
    · refine ⟨0, ⟨contMDiff_const, contMDiff_const⟩, (h0.filter_mono (nhds_le_nhdsSet ht)).mono
        fun s hs => ?_⟩
      rw [hs, zero_smul]
      rfl
  refine ⟨fun t => χ t • N.slice u t, ⟨fun p => ?_, fun p => ?_⟩, h1.mono fun t ht =>
    (congrArg (· • N.slice u t) ht).trans (one_smul _ _)⟩ <;> obtain ⟨z, hz, h⟩ := h2 p.1
  · exact (hz.1 p).congr_of_eventuallyEq ((continuousAt_fst.eventually h).mono fun q hq => by
      simp only [hq])
  · exact (hz.2 p).congr_of_eventuallyEq ((continuousAt_fst.eventually h).mono fun q hq => by
      simp only [hq])

/-- The derivatives are bounded over compact sets of times. -/
theorem exists_fieldNorm_le (hu : S.pairs.IsSmooth u) {J : Set ℝ} (hJ : IsCompact J)
    (hJ' : J ⊆ N.times) : ∃ C : ℝ, ∀ t ∈ J, ∀ x, IsSmoothField x →
      fieldNorm N.datum.frame 0 (fieldDerivative N.datum.perturbation ![x] (N.slice u t)) ≤
        C * fieldNorm N.datum.frame 0 x := by
  obtain ⟨z, hz, h1⟩ := N.exists_isSmoothFamily hu hJ hJ'
  let b (C t : ℝ) : Prop := ∀ x, IsSmoothField x →
    fieldNorm N.datum.frame 0 (fieldDerivative N.datum.perturbation ![x] (z t)) ≤
      C * fieldNorm N.datum.frame 0 x
  have hb {C C' t : ℝ} (h : C ≤ C') (hC : b C t) : b C' t := fun x hx =>
    (hC x hx).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ J, b C t := by
    refine hJ.induction_on ⟨0, fun _ h => h.elim⟩ (fun s t hst ⟨C, hC⟩ => ⟨C, fun r hr =>
      hC r (hst hr)⟩) (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun r hr => hr.elim
        (fun hr => hb (le_max_left _ _) (hC r hr)) fun hr => hb (le_max_right _ _) (hC' r hr)⟩)
      fun t _ => ?_
    obtain ⟨ε, hε, C, hC⟩ := exists_le_of_extendsContinuously N.datum.isLocalFrameOn
      N.datum.isTame.smooth (N.datum.isTame.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0)
        (MonopoleKnot.isSmoothField_slice hz t)
    have h3 := MonopoleKnot.isSmoothField_slice hz t
    have h4 := (continuous_fieldNorm_family (z := fun s => z s - z t) N.datum.isLocalFrameOn
      ⟨hz.1.sub (h3.1.comp contMDiff_snd), hz.2.sub (h3.2.comp contMDiff_snd)⟩ 2).tendsto' t 0 (by
        rw [sub_self, ← zero_smul ℝ (z t), fieldNorm_smul N.datum.isLocalFrameOn 2 h3, abs_zero,
          zero_mul])
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h4.eventually_le_const hε), C, fun s hs x hx => ?_⟩
    have h5 := hC _ (MonopoleKnot.isSmoothField_slice hz s) hs ![x] fun i => by
      fin_cases i; exact hx
    simpa [pathNormNat_const] using h5
  exact ⟨C, fun t ht x hx => by rw [← h1.self_of_nhdsSet t ht]; exact hC t ht x hx⟩

end Neck

/-- The norm of a path depends only on the path near the interval. -/
private theorem pathNormNat_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {z w : ℝ → MonopoleFloer.Field Y} (h : ∀ᶠ t in 𝓝ˢ (Icc 0 1), z t = w t) (k : ℕ) :
    pathNormNat e k z = pathNormNat e k w := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ =>
    setIntegral_congr_fun measurableSet_Icc fun t ht => ?_)
  have h1 : ∀ᶠ s in 𝓝 t, z s = w s := h.filter_mono (nhds_le_nhdsSet ht)
  have h2 : timeDeriv j z t = timeDeriv j w t := Prod.ext
    (funext fun y => Filter.EventuallyEq.iteratedDeriv_eq j (h1.mono fun s hs => by simp only [hs]))
    (funext fun y => Filter.EventuallyEq.iteratedDeriv_eq j (h1.mono fun s hs => by simp only [hs]))
  simp only [h2]

namespace End.IsAsymptotic

variable {e : S.End} {x : MonopoleFloer.Field e.datum.Slice} {r δ : ℝ} (h : e.IsAsymptotic u x r δ)
include h

/-- The slices tend to the limit exponentially, with all derivatives. -/
theorem exists_fieldNorm_slice_sub_le (hu : S.pairs.IsSmooth u) (hx : IsSmoothField x) (k : ℕ) :
    ∃ C, ∀ t, max r 0 < e.sign * t →
      fieldNorm e.datum.frame k (e.slice u t - x) ≤ C * Real.exp (-δ * (e.sign * t)) := by
  obtain ⟨C, hC, h1⟩ := exists_fieldNorm_le_pathNormNat e.datum.isLocalFrameOn k
  obtain ⟨C', h2⟩ := h.pathNorm_le (k + 1)
  refine ⟨C * C', fun t ht => ?_⟩
  obtain ⟨hr, h0⟩ := max_lt_iff.1 ht
  let φ (s : ℝ) : ℝ := e.sign * (e.sign * t + s)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_const.add contDiff_id)
  have h3 (s : ℝ) : e.sign * φ s = e.sign * t + s := by
    rw [← mul_assoc, e.sign_mul_self, one_mul]
  obtain ⟨z, hz, h4⟩ := e.exists_isSmoothFamily hu (isCompact_Icc.image hφ.continuous)
    (image_subset_iff.2 fun s (hs : s ∈ Icc (0 : ℝ) 1) => (e.mem_times _).2 (by
      rw [h3]; exact add_pos_of_pos_of_nonneg h0 hs.1))
  have h5 : IsSmoothFamily fun s => z (φ s) - x :=
    ⟨(isSmoothFamily_comp hz hφ).1.sub (hx.1.comp contMDiff_snd),
      (isSmoothFamily_comp hz hφ).2.sub (hx.2.comp contMDiff_snd)⟩
  have h6 : ∀ᶠ s in 𝓝ˢ (Icc (0 : ℝ) 1), z (φ s) = e.slice u (φ s) :=
    (hφ.continuous.tendsto_nhdsSet (mapsTo_image _ _)).eventually h4
  have h7 := h1 _ h5 0 ⟨le_rfl, zero_le_one⟩
  have h8 : φ 0 = t := by rw [← one_mul (φ 0), ← e.sign_mul_self, mul_assoc, h3, add_zero,
    ← mul_assoc, e.sign_mul_self, one_mul]
  rw [pathNormNat_congr (h6.mono fun s hs => by rw [hs]), h6.self_of_nhdsSet 0
    ⟨le_rfl, zero_le_one⟩, h8] at h7
  rw [mul_assoc]
  exact h7.trans (mul_le_mul_of_nonneg_left (h2 _ hr) hC)

/-- Far out the slices are close to the limit. -/
theorem exists_fieldNorm_slice_sub_le_of_pos (hδ : 0 < δ) (hu : S.pairs.IsSmooth u)
    (hx : IsSmoothField x) (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ R, 0 ≤ R ∧ ∀ t, R < e.sign * t →
      fieldNorm e.datum.frame k (e.slice u t - x) ≤ ε := by
  obtain ⟨C, h2⟩ := h.exists_fieldNorm_slice_sub_le hu hx k
  have h3 : Tendsto (fun s => C * Real.exp (-δ * s)) atTop (𝓝 0) :=
    mul_zero C ▸ (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul C
  obtain ⟨R, h4⟩ := eventually_atTop.1 (h3.eventually_le_const hε)
  refine ⟨max R (max r 0), (le_max_right _ _).trans (le_max_right _ _), fun t ht => ?_⟩
  obtain ⟨h5, h6⟩ := max_lt_iff.1 ht
  exact (h2 t h6).trans (h4 _ h5.le)

/-- On an end the derivatives of the perturbation tend to that at the limit. -/
theorem exists_fieldNorm_sub_le (hδ : 0 < δ) (hu : S.pairs.IsSmooth u) (hx : IsSmoothField x)
    {η : ℝ} (hη : 0 < η) : ∃ R, ∀ t, R < e.sign * t → ∀ y, IsSmoothField y →
      fieldNorm e.datum.frame 0 (fieldDerivative e.datum.perturbation ![y] (e.slice u t) -
        fieldDerivative e.datum.perturbation ![y] x) ≤ η * fieldNorm e.datum.frame 0 y := by
  obtain ⟨ε, hε, h1⟩ := exists_near_of_extendsContinuously e.datum.isLocalFrameOn
    (e.datum.isTame.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) hx hη
  obtain ⟨R, hR, h2⟩ := h.exists_fieldNorm_slice_sub_le_of_pos hδ hu hx 2 hε
  refine ⟨R, fun t ht y hy => ?_⟩
  have h7 := h1 _ (e.isSmoothField_slice hu ((e.mem_times t).2 (hR.trans_lt ht))) (h2 t ht) ![y]
    fun i => by fin_cases i; exact hy
  simpa [pathNormNat_const] using h7

/-- The derivatives of the perturbation are bounded along an end. -/
theorem exists_fieldNorm_le (hδ : 0 < δ) (hu : S.pairs.IsSmooth u) (hx : IsSmoothField x)
    {R : ℝ} (hR : 0 < R) : ∃ C, ∀ t, R < e.sign * t → ∀ y, IsSmoothField y →
      fieldNorm e.datum.frame 0 (fieldDerivative e.datum.perturbation ![y] (e.slice u t)) ≤
        C * fieldNorm e.datum.frame 0 y := by
  obtain ⟨ε, hε, C, h1⟩ := exists_le_of_extendsContinuously e.datum.isLocalFrameOn
    e.datum.isTame.smooth (e.datum.isTame.derivative_sobolev 2 le_rfl 0 (Nat.zero_le _) 0) hx
  obtain ⟨R', -, h2⟩ := h.exists_fieldNorm_slice_sub_le_of_pos hδ hu hx 2 hε
  obtain ⟨C', h3⟩ := e.toNeck.exists_fieldNorm_le hu (J := (e.sign * ·) '' Icc R R')
    (isCompact_Icc.image (by fun_prop)) (by
      rintro _ ⟨s, hs, rfl⟩
      rw [e.mem_times, ← mul_assoc, e.sign_mul_self, one_mul]
      exact hR.trans_le hs.1)
  refine ⟨max C C', fun t ht y hy => ?_⟩
  rcases le_or_gt (e.sign * t) R' with h4 | h4
  · exact (h3 t ⟨_, ⟨ht.le, h4⟩, by simp only [← mul_assoc, e.sign_mul_self, one_mul]⟩ y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · have h5 := h1 _ (e.isSmoothField_slice hu ((e.mem_times t).2 (hR.trans ht))) (h2 t h4) ![y]
      fun i => by fin_cases i; exact hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    simpa [pathNormNat_const] using h5

end End.IsAsymptotic

end FurtherProofs.MonopoleKnot.SpincBundle
