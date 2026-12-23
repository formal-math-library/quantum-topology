/-
The integrals over the common part of two parametrised pieces.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The common part of two pieces

Two injective maps of open sets of `ℝᵏ` into a set without any structure are compared through
functions on this set: the functions separate its points, their values along both maps are
continuously differentiable, and the derivatives along the second map vanish together in no
direction.  Then the parameters of the common points form measurable sets, and the integrals over
them of two densities agree which change by the determinant of the change of parameters.

## Main definitions

* `FurtherProofs.InstantonKnot.commonPart K K' φ φ'`: the parameters of the common points.

## Main results

* `FurtherProofs.InstantonKnot.ae_uniqueDiffWithinAt`: derivatives within a measurable set are
  unique almost everywhere.
* `FurtherProofs.InstantonKnot.exists_localChange`: the change of parameters near a common point.
* `FurtherProofs.InstantonKnot.integral_common_eq`: the integrals over the common part.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped Pointwise

namespace FurtherProofs.InstantonKnot

/-- **At almost every point of a measurable set derivatives within the set are unique.** -/
theorem ae_uniqueDiffWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : Set E} (hs : MeasurableSet s) : ∀ᵐ x ∂μ.restrict s, UniqueDiffWithinAt ℝ s x := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div μ s, ae_restrict_mem hs] with x hx hxs
  refine ⟨dense_iff_closure_eq.2 (eq_univ_of_forall fun z =>
    subset_closure (Submodule.subset_span ?_)), subset_closure hxs⟩
  have h (n : ℕ) : ∃ r a, 0 < r ∧ r < 1 / (n + 1 : ℝ) ∧ a ∈ closedBall z (1 / (n + 1 : ℝ)) ∧
      x + r • a ∈ s := by
    have hn : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    obtain ⟨r, ⟨y, hys, hy⟩, hr⟩ := ((Measure.eventually_nonempty_inter_smul_of_density_one μ s x hx
      _ measurableSet_closedBall (measure_closedBall_pos μ z hn).ne').and
        (Ioo_mem_nhdsGT hn)).exists
    rw [singleton_add] at hy
    obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hy
    exact ⟨r, a, hr.1, hr.2, ha, hys⟩
  choose r a h1 h2 h3 h4 using h
  have h5 : Tendsto r atTop (𝓝 0) := squeeze_zero (fun n => (h1 n).le) (fun n => (h2 n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h6 : Tendsto a atTop (𝓝 z) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun n => dist_nonneg) h3 tendsto_one_div_add_atTop_nhds_zero_nat)
  refine mem_tangentConeAt_of_seq atTop (fun n => (r n)⁻¹) (fun n => r n • a n) ?_
    (.of_forall h4) ?_
  · simpa using h5.smul h6
  · exact h6.congr fun n => (inv_smul_smul₀ (h1 n).ne' _).symm

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι X : Type*}

/-- Linear forms which vanish together only at zero determine each vector linearly. -/
theorem exists_sum_smul_eq {l : ι → E →L[ℝ] ℝ} (h : ∀ c, (∀ i, l i c = 0) → c = 0) :
    ∃ (J : Finset ι) (a : ι → E), ∀ c, ∑ i ∈ J, l i c • a i = c := by
  classical
  set W : Submodule ℝ (Dual ℝ E) := Submodule.span ℝ (range fun i => (l i : E →ₗ[ℝ] ℝ))
  have hW : W = ⊤ := by
    have h1 : W.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun c hc => h c fun i =>
      (Submodule.mem_dualCoannihilator c).1 hc _ (Submodule.subset_span (mem_range_self i))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h1,
      Submodule.dualAnnihilator_bot]
  let b := finBasis ℝ E
  have h2 (j) : ∃ a : ι →₀ ℝ, (a.sum fun i r => r • (l i : E →ₗ[ℝ] ℝ)) = b.coord j :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (by
      show b.coord j ∈ W
      exact hW ▸ Submodule.mem_top)
  choose a ha using h2
  refine ⟨Finset.univ.biUnion fun j => (a j).support, fun i => ∑ j, a j i • b j, fun c => ?_⟩
  have h3 (j) : ∑ i ∈ Finset.univ.biUnion fun j => (a j).support, a j i * l i c = b.coord j c := by
    rw [← ha j, Finsupp.sum, LinearMap.sum_apply]
    refine (Finset.sum_subset (Finset.subset_biUnion_of_mem (fun j => (a j).support)
      (Finset.mem_univ j)) fun i _ hi => ?_).symm
    rw [Finsupp.notMem_support_iff.1 hi, zero_mul]
  simp only [Finset.smul_sum, smul_smul, mul_comm (l _ c)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h3]
  exact b.sum_repr c

/-- **The change of parameters near a common point** of two pieces. -/
theorem exists_localChange {e : ι → X → ℝ} {V V' : Set E} {φ φ' : E → X} (hV : IsOpen V)
    (hV' : IsOpen V') (hφ : ∀ i, ContDiffOn ℝ 1 (fun s => e i (φ s)) V)
    (hφ' : ∀ i, ContDiffOn ℝ 1 (fun s => e i (φ' s)) V') {s t : E} (hs : s ∈ V) (ht : t ∈ V')
    (hst : φ s = φ' t) (h : ∀ c, (∀ i, fderiv ℝ (fun s => e i (φ' s)) t c = 0) → c = 0) :
    ∃ (Θ : E → E) (W N : Set E), IsOpen W ∧ IsOpen N ∧ s ∈ W ∧ t ∈ N ∧ ContDiffOn ℝ 1 Θ W ∧
      ∀ u ∈ W, ∀ v ∈ N, φ u = φ' v → Θ u = v := by
  obtain ⟨J, a, ha⟩ := exists_sum_smul_eq h
  let Q (x : X) : E := ∑ i ∈ J, e i x • a i
  have h1 : ContDiffAt ℝ 1 (fun u => Q (φ u)) s := .sum fun i _ =>
    ((hφ i).contDiffAt (hV.mem_nhds hs)).smul contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (fun u => Q (φ' u)) t := .sum fun i _ =>
    ((hφ' i).contDiffAt (hV'.mem_nhds ht)).smul contDiffAt_const
  have h3 : HasFDerivAt (fun u => Q (φ' u)) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) t := by
    have h4 : HasFDerivAt (fun u => Q (φ' u))
        (∑ i ∈ J, (fderiv ℝ (fun s => e i (φ' s)) t).smulRight (a i)) t := .fun_sum fun i _ =>
      (((hφ' i).contDiffAt (hV'.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt.smul_const _
    convert h4
    ext c
    simp [ha]
  let P := h2.toOpenPartialHomeomorph _ h3 one_ne_zero
  have h4 : ContDiffAt ℝ 1 P.symm (Q (φ s)) := by
    rw [hst]
    exact h2.to_localInverse h3 one_ne_zero
  have h5 : ContDiffAt ℝ 1 (fun u => P.symm (Q (φ u))) s := h4.comp s h1
  obtain ⟨W, hW, hWo, hsW⟩ := _root_.eventually_nhds_iff.1 (h5.eventually (by simp))
  refine ⟨fun u => P.symm (Q (φ u)), W, P.source, hWo, P.open_source, hsW,
    h2.mem_toOpenPartialHomeomorph_source h3 one_ne_zero, fun u hu => (hW u hu).contDiffWithinAt,
    fun u _ v hv huv => ?_⟩
  show P.symm (Q (φ u)) = v
  rw [huv]
  exact P.left_inv hv

end

/-- The parameters in `K` of the points which have a parameter in `K'` too. -/
def commonPart {E X : Type*} (K K' : Set E) (φ φ' : E → X) : Set E :=
  {s ∈ K | ∃ t ∈ K', φ s = φ' t}

variable {k : ℕ} {X ι : Type*} {e : ι → X → ℝ}
  {V V' K K' : Set (EuclideanSpace ℝ (Fin k))} {φ φ' : EuclideanSpace ℝ (Fin k) → X}

/-- **The integrals over the common part of two pieces agree**, and one exists when the other
does. -/
theorem integral_common_eq (he : ∀ s ∈ V, ∀ t ∈ V', (∀ i, e i (φ s) = e i (φ' t)) → φ s = φ' t)
    (hV : IsOpen V) (hV' : IsOpen V') (hK : K ⊆ V) (hK' : K' ⊆ V') (hKm : MeasurableSet K)
    (hKm' : MeasurableSet K') (hi : InjOn φ V) (hi' : InjOn φ' V')
    (hφ : ∀ i, ContDiffOn ℝ 1 (fun s => e i (φ s)) V)
    (hφ' : ∀ i, ContDiffOn ℝ 1 (fun s => e i (φ' s)) V')
    (h0 : ∀ t ∈ V', ∀ c, (∀ i, fderiv ℝ (fun s => e i (φ' s)) t c = 0) → c = 0)
    {g g' : EuclideanSpace ℝ (Fin k) → ℝ} (hg' : IntegrableOn g' K')
    (hgg' : ∀ s ∈ K, ∀ t ∈ K', φ s = φ' t →
      ∀ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
        (∀ i, fderiv ℝ (fun s => e i (φ s)) s = (fderiv ℝ (fun s => e i (φ' s)) t).comp L) →
          g s = |L.det| * g' t) :
    MeasurableSet (commonPart K K' φ φ') ∧ MeasurableSet (commonPart K' K φ' φ) ∧
      IntegrableOn g (commonPart K K' φ φ') ∧
        ∫ s in commonPart K K' φ φ', |g s| = ∫ s in commonPart K' K φ' φ, |g' s| ∧
          ∫ s in commonPart K K' φ φ', g s = ∫ s in commonPart K' K φ' φ, g' s := by
  set C := commonPart K K' φ φ'
  set C' := commonPart K' K φ' φ
  set R : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
    {p | p.1 ∈ V ∧ p.2 ∈ V' ∧ φ p.1 = φ' p.2}
  have h1 (p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :
      ∃ (Θ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
        (W N : Set (EuclideanSpace ℝ (Fin k))), IsOpen W ∧ IsOpen N ∧ ContDiffOn ℝ 1 Θ W ∧
          (∀ u ∈ W, ∀ v ∈ N, φ u = φ' v → Θ u = v) ∧ (p ∈ R → p.1 ∈ W ∧ p.2 ∈ N) := by
    by_cases hp : p ∈ R
    · obtain ⟨Θ, W, N, h1, h2, h3, h4, h5, h6⟩ := exists_localChange hV hV' hφ hφ' hp.1 hp.2.1
        hp.2.2 (h0 _ hp.2.1)
      exact ⟨Θ, W, N, h1, h2, h5, h6, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨id, ∅, ∅, isOpen_empty, isOpen_empty, contDiffOn_id, fun u hu => hu.elim,
        fun h => absurd h hp⟩
  choose Θ W N hW hN hΘ hΘ' hR using h1
  obtain ⟨T, -, hTc, hT⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := R)
    (f := fun p => W p ×ˢ N p) fun p hp => mem_nhdsWithin_of_mem_nhds
      (((hW p).prod (hN p)).mem_nhds (hR p hp))
  obtain ⟨c, hc⟩ := (hTc.insert 0).exists_eq_range (insert_nonempty 0 T)
  have hcov : ∀ p ∈ R, ∃ n, p.1 ∈ W (c n) ∧ p.2 ∈ N (c n) := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hT hp)
    obtain ⟨n, rfl⟩ : q ∈ range c := hc ▸ mem_insert_of_mem 0 hq
    exact ⟨n, hpq⟩
  -- the parameters for which the change is the map `Θ (c n)`
  let D (n : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
    {s ∈ K | s ∈ W (c n) ∧ Θ (c n) s ∈ N (c n) ∩ K' ∧ φ s = φ' (Θ (c n) s)}
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have hc := (hΘ (c n)).continuousOn
    have h1 : MeasurableSet (W (c n) ∩ Θ (c n) ⁻¹' (N (c n) ∩ K')) := by
      rw [← Subtype.image_preimage_coe]
      exact (hW _).measurableSet.subtype_image ((continuousOn_iff_continuous_domRestrict.1
        hc).measurable ((hN _).measurableSet.inter hKm'))
    have h2 : IsOpen (V ∩ (W (c n) ∩ Θ (c n) ⁻¹' V')) :=
      hV.inter (hc.isOpen_inter_preimage (hW _) hV')
    have h3 : ContinuousOn (fun s i => e i (φ s) - e i (φ' (Θ (c n) s)))
        (V ∩ (W (c n) ∩ Θ (c n) ⁻¹' V')) := continuousOn_pi.2 fun i =>
      ((hφ i).continuousOn.mono inter_subset_left).sub ((hφ' i).continuousOn.comp
        (hc.mono fun s hs => hs.2.1) fun s hs => hs.2.2)
    obtain ⟨F, hF, h4⟩ := continuousOn_iff_isClosed.1 h3 {0} isClosed_singleton
    have h5 : D n = K ∩ (W (c n) ∩ Θ (c n) ⁻¹' (N (c n) ∩ K')) ∩
        (F ∩ (V ∩ (W (c n) ∩ Θ (c n) ⁻¹' V'))) := by
      rw [← h4]
      ext s
      refine ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, funext fun i => ?_, hK h.1, h.2.1, hK' h.2.2.1.2⟩,
        fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, he _ h.2.2.1 _ h.2.2.2.2 fun i => ?_⟩⟩
      · simp only [h.2.2.2, sub_self, Pi.zero_apply]
      · exact sub_eq_zero.1 (congrFun h.2.1 i)
    rw [h5]
    exact (hKm.inter h1).inter (hF.measurableSet.inter h2.measurableSet)
  have hDC : ⋃ n, D n = C := by
    refine subset_antisymm (iUnion_subset fun n s hs => ⟨hs.1, _, hs.2.2.1.2, hs.2.2.2⟩)
      fun s hs => ?_
    obtain ⟨hsK, t, ht, hst⟩ := hs
    obtain ⟨n, h1, h2⟩ := hcov (s, t) ⟨hK hsK, hK' ht, hst⟩
    have h3 := hΘ' _ s h1 t h2 hst
    exact mem_iUnion.2 ⟨n, hsK, h1, by rw [h3]; exact ⟨h2, ht⟩, by rw [h3]; exact hst⟩
  set B := disjointed D
  have hB (n : ℕ) : MeasurableSet (B n) := .disjointed hD n
  have hBD (n : ℕ) : B n ⊆ D n := disjointed_subset D n
  have hBC : ⋃ n, B n = C := iUnion_disjointed.trans hDC
  have hd (n : ℕ) : ∀ s ∈ B n, HasFDerivWithinAt (Θ (c n)) (fderiv ℝ (Θ (c n)) s) (B n) s :=
    fun s hs => (((hΘ (c n)).contDiffAt ((hW _).mem_nhds (hBD n hs).2.1)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hinj (n : ℕ) : InjOn (Θ (c n)) (B n) := fun s hs t ht hst => hi (hK (hBD n hs).1)
    (hK (hBD n ht).1) (by rw [(hBD n hs).2.2.2, (hBD n ht).2.2.2, hst])
  have hB' (n : ℕ) : MeasurableSet (Θ (c n) '' B n) :=
    measurable_image_of_fderivWithin (hB n) (hd n) (hinj n)
  have hBC' : ⋃ n, Θ (c n) '' B n = C' := by
    refine subset_antisymm (iUnion_subset fun n => ?_) fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(hBD n hs).2.2.1.2, s, (hBD n hs).1, (hBD n hs).2.2.2.symm⟩
    · obtain ⟨ht', s, hs, hst⟩ := ht
      have h1 : s ∈ ⋃ n, B n := hBC ▸ ⟨hs, t, ht', hst.symm⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨n, s, hn, hi' (hK' (hBD n hn).2.2.1.2) (hK' ht')
        ((hBD n hn).2.2.2.symm.trans hst.symm)⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun n => Θ (c n) '' B n) := fun m n hmn => by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', hss'⟩
    have h1 : s = s' := hi (hK (hBD m hs).1) (hK (hBD n hs').1)
      (by rw [(hBD m hs).2.2.2, (hBD n hs').2.2.2, hss'])
    exact disjoint_left.1 (disjoint_disjointed D hmn) hs (h1 ▸ hs')
  have hCm : MeasurableSet C := hBC ▸ .iUnion hB
  have hCm' : MeasurableSet C' := hBC' ▸ .iUnion hB'
  have hgB (n : ℕ) : ∀ᵐ s ∂volume.restrict (B n),
      g s = |(fderiv ℝ (Θ (c n)) s).det| • g' (Θ (c n) s) := by
    filter_upwards [ae_uniqueDiffWithinAt volume (hB n), ae_restrict_mem (hB n)] with s hs hsB
    have h4 := hBD n hsB
    refine hgg' s h4.1 _ h4.2.2.1.2 h4.2.2.2 _ fun i => ?_
    have h5 := ((hφ i).contDiffAt (hV.mem_nhds (hK h4.1))).differentiableAt one_ne_zero
    have h6 := ((hφ' i).contDiffAt (hV'.mem_nhds (hK' h4.2.2.1.2))).differentiableAt one_ne_zero
    exact hs.eq h5.hasFDerivAt.hasFDerivWithinAt ((h6.hasFDerivAt.comp_hasFDerivWithinAt s
      (hd n s hsB)).congr_of_eventuallyEq (eventually_mem_nhdsWithin.mono fun u hu =>
        congrArg (e i) (hBD n hu).2.2.2) (congrArg (e i) h4.2.2.2))
  have hgC' : IntegrableOn g' (⋃ n, Θ (c n) '' B n) := by
    rw [hBC']
    exact hg'.mono_set fun s hs => hs.1
  have hgi (n : ℕ) : IntegrableOn g (B n) :=
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hB n) (hd n) (hinj n) g').1
      (hgC'.mono_set (subset_iUnion (fun n => Θ (c n) '' B n) n))).congr_fun_ae
        ((hgB n).mono fun s hs => hs.symm)
  have h1 (n : ℕ) : ∫ s in Θ (c n) '' B n, g' s = ∫ s in B n, g s := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hB n) (hd n) (hinj n)]
    exact integral_congr_ae ((hgB n).mono fun s hs => hs.symm)
  have h2 (n : ℕ) : ∫ s in Θ (c n) '' B n, |g' s| = ∫ s in B n, |g s| := by
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume (hB n) (hd n) (hinj n)]
    refine integral_congr_ae ((hgB n).mono fun s hs => ?_)
    simp only [hs, smul_eq_mul, abs_mul, abs_abs]
  have h3 := hasSum_integral_iUnion hB' hdisj hgC'
  have h4 := hasSum_integral_iUnion hB' hdisj hgC'.abs
  simp only [h1, h2] at h3 h4
  have hgC := integrableOn_iUnion_of_summable_integral_norm hgi h4.summable
  have h5 := (hasSum_integral_iUnion hB (disjoint_disjointed D) hgC).unique h3
  have h6 := (hasSum_integral_iUnion hB (disjoint_disjointed D) hgC.abs).unique h4
  rw [hBC, hBC'] at h5 h6
  exact ⟨hCm, hCm', hBC ▸ hgC, h6, h5⟩

end FurtherProofs.InstantonKnot
