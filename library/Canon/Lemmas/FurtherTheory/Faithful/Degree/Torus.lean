/-
A map of the surface to the torus has an integral degree.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.FurtherTheory.Faithful.Degree.Stair
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The degree of a map of the surface to the torus

A map of the half-plane to the plane whose values change by Gaussian integers under a cocompact
group that acts freely is a map of the surface to the torus.  The integral over the surface of the
pull-back of a form of total mass one, concentrated near a regular value, is the number of
preimages, counted with the signs of the Jacobian.

## Main results

* `FurtherTheory.Faithful.exists_int_integral_stairDensity`: the degree is an integer.
-/

open Complex Set MeasureTheory Filter Topology LowDimensionalTopology.TwistedHodge
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The points of the plane with integral coordinates. -/
def integerPoints : Set ℂ :=
  {w | w.re ∈ range ((↑) : ℤ → ℝ) ∧ w.im ∈ range ((↑) : ℤ → ℝ)}

/-- The integral points form a closed set. -/
theorem isClosed_integerPoints : IsClosed integerPoints :=
  (Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_re).inter
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage continuous_im)

/-- Sums and differences of integral points are integral. -/
theorem add_mem_integerPoints {v w : ℂ} (hv : v ∈ integerPoints) :
    v + w ∈ integerPoints ↔ w ∈ integerPoints := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hv
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a - m, by push_cast; rw [ha, hm, add_re]; ring⟩,
      ⟨b - n, by push_cast; rw [hb, hn, add_im]; ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨m + a, by push_cast; rw [ha, hm, add_re]⟩, ⟨n + b, by push_cast; rw [hb, hn, add_im]⟩⟩

/-- A small integral point is zero. -/
theorem eq_zero_of_mem_integerPoints {w : ℂ} (h : w ∈ integerPoints) (hw : ‖w‖ < 1) : w = 0 := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := h
  have h1 : |(m : ℝ)| < 1 := hm ▸ (abs_re_le_norm w).trans_lt hw
  have h2 : |(n : ℝ)| < 1 := hn ▸ (abs_im_le_norm w).trans_lt hw
  have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  exact Complex.ext (by rw [← hm, h3]; simp) (by rw [← hn, h4]; simp)

/-- **Regular values**: a differentiable map of an open set has a value that is, up to integral
points, taken at points with non-zero Jacobian only. -/
theorem exists_regularValue {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℝ F U) :
    ∃ w₀, ∀ z ∈ U, F z - w₀ ∈ integerPoints → (fderiv ℝ F z).det ≠ 0 := by
  set A : Set ℂ := F '' {z ∈ U | (fderiv ℝ F z).det = 0} with hA
  have h0 : volume A = 0 := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun z hz => (hF.differentiableAt (hU.mem_nhds hz.1)).hasFDerivAt.hasFDerivWithinAt)
    fun z hz => hz.2
  have h1 : volume (⋃ p : ℤ × ℤ, (fun w => w + (p.1 + p.2 * I : ℂ)) ⁻¹' A) = 0 :=
    measure_iUnion_null fun p => by rw [measure_preimage_add_right, h0]
  obtain ⟨w₀, hw₀⟩ := (measure_eq_zero_iff_ae_notMem.1 h1).exists
  refine ⟨w₀, fun z hz ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ hdet => hw₀ (mem_iUnion.2 ⟨(m, n), z, ⟨hz, hdet⟩, ?_⟩)⟩
  apply Complex.ext
  · simp only [add_re, mul_re, intCast_re, intCast_im, I_re, I_im]
    rw [hm, sub_re]; ring
  · simp only [add_im, mul_im, intCast_re, intCast_im, I_re, I_im]
    rw [hn, sub_im]; ring

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}

/-- An invariant set with finite intersections with compact sets has finitely many representatives,
no two of them equivalent. -/
theorem exists_orbitRepresentatives (h : IsProperCocompact ι) {Z : Set ℂ} (hZU : Z ⊆ upperHalfPlaneSet)
    (hZ : ∀ γ, ∀ z ∈ Z, moebius (ι γ) z ∈ Z)
    (hfin : ∀ K, IsCompact K → K ⊆ upperHalfPlaneSet → (K ∩ Z).Finite) :
    ∃ T : Finset ℂ, (T : Set ℂ) ⊆ Z ∧ (∀ z ∈ Z, ∃ γ, moebius (ι γ) z ∈ T) ∧
      ∀ t ∈ T, ∀ γ, moebius (ι γ) t ∈ T → moebius (ι γ) t = t := by
  classical
  obtain ⟨K, hK, hKU, hcov⟩ := h.2
  set E := (hfin K hK hKU).toFinset with hE
  have hEcov : ∀ z ∈ Z, ∃ γ, moebius (ι γ) z ∈ E := fun z hz => by
    obtain ⟨γ, hγ⟩ := hcov z (hZU hz)
    exact ⟨γ, by simpa [hE] using ⟨hγ, hZ γ z hz⟩⟩
  obtain ⟨T, hT, hmin⟩ := Finset.exists_min_image
    (E.powerset.filter fun T => ∀ z ∈ Z, ∃ γ, moebius (ι γ) z ∈ T) Finset.card
    ⟨E, by simpa using hEcov⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  refine ⟨T, fun t ht => ((hfin K hK hKU).mem_toFinset.1 (hT.1 ht)).2, hT.2, fun t ht γ hγ => ?_⟩
  by_contra hne
  refine (Finset.card_erase_lt_of_mem ht).not_ge (hmin _ (Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hT.1), fun z hz => ?_⟩))
  obtain ⟨δ, hδ⟩ := hT.2 z hz
  rcases eq_or_ne (moebius (ι δ) z) t with h1 | h1
  · exact ⟨γ * δ, Finset.mem_erase.2
      (by rw [map_mul, moebius_mul _ _ (hZU hz), h1]; exact ⟨hne, hγ⟩)⟩
  · exact ⟨δ, Finset.mem_erase.2 ⟨h1, hδ⟩⟩

/-- At a point with non-zero Jacobian a smooth map is injective nearby and open. -/
theorem exists_injOn_of_det_ne_zero {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 1 F z)
    (hd : (fderiv ℝ F z).det ≠ 0) :
    (∃ U ∈ 𝓝 z, InjOn F U) ∧ ∀ V ∈ 𝓝 z, F '' V ∈ 𝓝 (F z) := by
  have h : HasStrictFDerivAt F
      (((fderiv ℝ F z).toContinuousLinearEquivOfDetNeZero hd : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hF.hasStrictFDerivAt one_ne_zero
  refine ⟨⟨_, (h.toOpenPartialHomeomorph F).open_source.mem_nhds
    (h.mem_toOpenPartialHomeomorph_source), (h.toOpenPartialHomeomorph F).injOn⟩, fun V hV => ?_⟩
  rw [← h.map_nhds_eq_of_equiv]
  exact image_mem_map hV

/-- A regular value is taken, up to integral points, finitely often on a compact set. -/
theorem finite_inter_of_regularValue {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {w₀ : ℂ}
    (hreg : ∀ z ∈ U, F z - w₀ ∈ integerPoints → (fderiv ℝ F z).det ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) : (K ∩ {z ∈ U | F z - w₀ ∈ integerPoints}).Finite := by
  refine hK.induction_on (p := fun s => (s ∩ {z ∈ U | F z - w₀ ∈ integerPoints}).Finite) (by simp)
    (fun s t hst ht => ht.subset (inter_subset_inter_left _ hst))
    (fun s t hs ht => by rw [union_inter_distrib_right]; exact hs.union ht) fun x hx => ?_
  have hxU := hU.mem_nhds (hKU hx)
  have hc : ContinuousAt F x := (hF.contDiffAt hxU).continuousAt
  by_cases h0 : F x - w₀ ∈ integerPoints
  · obtain ⟨V, hV, hinj⟩ := (exists_injOn_of_det_ne_zero (hF.contDiffAt hxU)
      (hreg x (hKU hx) h0)).1
    refine ⟨V ∩ F ⁻¹' Metric.ball (F x) 1, mem_nhdsWithin_of_mem_nhds
      (inter_mem hV (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos))),
      (finite_singleton x).subset fun z hz => hinj hz.1.1 (mem_of_mem_nhds hV) ?_⟩
    refine sub_eq_zero.1 (eq_zero_of_mem_integerPoints ?_ (mem_ball_iff_norm.1 hz.1.2))
    exact (add_mem_integerPoints h0).1 (by simpa using hz.2.2)
  · refine ⟨{z | F z - w₀ ∉ integerPoints}, mem_nhdsWithin_of_mem_nhds
      ((hc.sub continuousAt_const).preimage_mem_nhds
        (isClosed_integerPoints.isOpen_compl.mem_nhds h0)), ?_⟩
    convert finite_empty
    exact eq_empty_of_forall_notMem fun z hz => hz.1 hz.2.2

/-- The product of the derivatives of two stairs at a point of the plane. -/
def stairDensity (r : ℝ) (w : ℂ) : ℝ :=
  deriv (stair r) w.re * deriv (stair r) w.im

/-- Near an integral point the density lives close to that point. -/
theorem dist_le_of_stairDensity_ne_zero {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) {v w : ℂ}
    (hv : v ∈ integerPoints) (h1 : |(w - v).re| ≤ 1 / 2) (h2 : |(w - v).im| ≤ 1 / 2)
    (h : stairDensity r w ≠ 0) : dist w v ≤ 2 * r := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hv
  have key : ∀ x : ℝ, ∀ m : ℤ, |x - m| ≤ 1 / 2 → Int.fract x ≤ r → |x - m| ≤ r := by
    intro x m hx hf
    have h3 : Int.fract (x - m) ≤ r := by rwa [Int.fract_sub_intCast]
    have h4 := Int.floor_add_fract (x - m)
    have h5 := Int.fract_nonneg (x - m)
    have h6 : ⌊x - m⌋ = 0 := by
      have h7 : (⌊x - m⌋ : ℝ) < 1 := by linarith [(abs_le.1 hx).2]
      have h8 : (-1 : ℝ) < ⌊x - m⌋ := by linarith [(abs_le.1 hx).1]
      have h9 : ⌊x - m⌋ < 1 := by exact_mod_cast h7
      have h10 : -1 < ⌊x - m⌋ := by exact_mod_cast h8
      omega
    rw [h6, Int.cast_zero, zero_add] at h4
    rw [← h4, abs_of_nonneg h5]
    exact h3
  rw [stairDensity, mul_ne_zero_iff] at h
  rw [sub_re, ← hm] at h1
  rw [sub_im, ← hn] at h2
  have h3 := key _ m h1 (fract_le_of_deriv_stair_ne_zero hr h.1)
  have h4 := key _ n h2 (fract_le_of_deriv_stair_ne_zero hr h.2)
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im, ← hm, ← hn]
  linarith

/-- The integral of the pull-back of the density over a set that a map carries injectively onto a
neighbourhood of an integral point is the sign of the Jacobian. -/
theorem setIntegral_stairDensity_mul_det {F : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ F z) (hinj : InjOn F s) {σ : SignType}
    (hσ : ∀ z ∈ s, SignType.sign (fderiv ℝ F z).det = σ) {w₀ c : ℂ} (hc : c - w₀ ∈ integerPoints)
    (hsmall : ∀ z ∈ s, dist (F z) c < 1 / 2) {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2)
    (hcov : Metric.closedBall c (2 * r) ⊆ F '' s) :
    ∫ z in s, stairDensity r (F z - w₀) * (fderiv ℝ F z).det = (σ : ℝ) := by
  have e1 : ∫ z in s, stairDensity r (F z - w₀) * (fderiv ℝ F z).det =
      σ * ∫ z in s, |(fderiv ℝ F z).det| • stairDensity r (F z - w₀) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs fun z hz => ?_
    simp only [smul_eq_mul]
    rw [← hσ z hz, ← mul_assoc, sign_mul_abs, mul_comm]
  rw [e1, ← integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hinj fun w => stairDensity r (w - w₀)]
  have hQ : F '' s ⊆ Ioc (c.re - 1 / 2) (c.re - 1 / 2 + 1) ×ℂ
      Ioc (c.im - 1 / 2) (c.im - 1 / 2 + 1) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 := (abs_re_le_norm _).trans_lt ((dist_eq_norm _ _).symm.trans_lt (hsmall z hz))
    have h2 := (abs_im_le_norm _).trans_lt ((dist_eq_norm _ _).symm.trans_lt (hsmall z hz))
    rw [sub_re, abs_lt] at h1
    rw [sub_im, abs_lt] at h2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have e2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := fun w => stairDensity r (w - w₀)) (μ := volume)
    ((measurable_re measurableSet_Ioc).inter (measurable_im measurableSet_Ioc)) hQ fun w hw => by
      by_contra hne
      refine hw.2 (hcov (Metric.mem_closedBall.2 ?_))
      have h1 := hw.1.1
      have h2 := hw.1.2
      have := dist_le_of_stairDensity_ne_zero hr hr1 hc (w := w - w₀)
        (by rw [sub_sub_sub_cancel_right, sub_re, abs_le]; constructor <;> linarith [h1.1, h1.2])
        (by rw [sub_sub_sub_cancel_right, sub_im, abs_le]; constructor <;> linarith [h2.1, h2.2])
        hne
      rwa [dist_sub_right] at this
  have e3 := setIntegral_deriv_stair_mul hr (by linarith) (c.re - 1 / 2) (c.im - 1 / 2) w₀.re w₀.im
  simp only [← sub_re, ← sub_im] at e3
  rw [← e2]
  exact (congrArg _ e3).trans (mul_one _)

/-- Small discs about a point lie in a given neighbourhood. -/
theorem eventually_ball_subset {t : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 t) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Metric.ball t s ⊆ U := by
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_ball.mem_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs using (Metric.ball_subset_ball hs.2.le).trans h

/-- Small discs about finitely many inequivalent points do not meet the translates of one
another. -/
theorem eventually_ball_disjoint (h : IsProperCocompact ι) {T : Finset ℂ}
    (hTU : (T : Set ℂ) ⊆ upperHalfPlaneSet)
    (hT : ∀ t ∈ T, ∀ γ, moebius (ι γ) t ∈ T → γ = 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t ∈ T, ∀ t' ∈ T, ∀ γ, ∀ z ∈ Metric.ball t s,
      moebius (ι γ) z ∈ Metric.ball t' s → γ = 1 ∧ t = t' := by
  obtain ⟨K, hK, hTK, hKU⟩ := exists_compact_between T.finite_toSet.isCompact
    isOpen_upperHalfPlaneSet hTU
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hK hKU
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t ∈ T, Metric.ball t s ⊆ K := (Finset.eventually_all T).2
    fun t ht => eventually_ball_subset (mem_interior_iff_mem_nhds.1 (hTK ht))
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t ∈ T, ∀ t' ∈ T, ∀ γ ∈ S, ∀ z ∈ Metric.ball t s,
      moebius (ι γ) z ∈ Metric.ball t' s → γ = 1 ∧ t = t' := by
    refine (Finset.eventually_all T).2 fun t ht => (Finset.eventually_all T).2 fun t' ht' =>
      (Finset.eventually_all S).2 fun γ _ => ?_
    by_cases hγ : γ = 1 ∧ t = t'
    · exact Eventually.of_forall fun s z _ _ => hγ
    have hne : moebius (ι γ) t ≠ t' := fun e => hγ (by
      have h1 := hT t ht γ (e ▸ ht')
      refine ⟨h1, ?_⟩
      rwa [h1, map_one, moebius_one (hTU ht)] at e)
    have hδ := half_pos (dist_pos.2 hne)
    filter_upwards [eventually_ball_subset (((differentiableAt_moebius (ι γ)
      (hTU ht)).continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)),
      Ioo_mem_nhdsGT hδ] with s hs hs' z hz hz'
    have e1 := Metric.mem_ball.1 (hs hz)
    have e2 := Metric.mem_ball.1 hz'
    have e3 := dist_triangle_left (moebius (ι γ) t) t' (moebius (ι γ) z)
    linarith [hs'.2]
  filter_upwards [h1, h2] with s h1 h2 t ht t' ht' γ z hz hγz
  exact h2 t ht t' ht' γ (hS z (h1 t ht hz) γ (h1 t' ht' hγz)) z hz hγz

/-- On a compact set the density of a small stair lives near the points with integral values. -/
theorem eventually_mem_of_stairDensity_ne_zero {K G : Set ℂ} (hK : IsCompact K) (hG : IsOpen G)
    {f : ℂ → ℂ} (hf : ContinuousOn f K) (h : ∀ z ∈ K, f z ∈ integerPoints → z ∈ G) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ K, stairDensity r (f z) ≠ 0 → z ∈ G := by
  have h0 : (0 : ℂ) ∈ integerPoints := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  obtain ⟨δ, hδ, hle⟩ := (hK.diff hG).exists_forall_le'
    (((Metric.continuous_infDist_pt integerPoints).comp_continuousOn hf).mono sdiff_subset)
    (a := 0) fun z hz => (isClosed_integerPoints.notMem_iff_infDist_pos ⟨0, h0⟩).1
      fun hm => hz.2 (h z hz.1 hm)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr z hz hne
  by_contra hzG
  rw [stairDensity, mul_ne_zero_iff] at hne
  have h1 := fract_le_of_deriv_stair_ne_zero hr.1 hne.1
  have h2 := fract_le_of_deriv_stair_ne_zero hr.1 hne.2
  have h3 := Metric.infDist_le_dist_of_mem (x := f z) (s := integerPoints)
    (y := ⌊(f z).re⌋ + ⌊(f z).im⌋ * I) ⟨⟨_, by simp; rfl⟩, ⟨_, by simp; rfl⟩⟩
  rw [dist_eq_norm] at h3
  have h4 := norm_le_abs_re_add_abs_im (f z - (⌊(f z).re⌋ + ⌊(f z).im⌋ * I))
  have e1 : (f z - (⌊(f z).re⌋ + ⌊(f z).im⌋ * I)).re = Int.fract (f z).re := by
    simp
  have e2 : (f z - (⌊(f z).re⌋ + ⌊(f z).im⌋ * I)).im = Int.fract (f z).im := by
    simp
  rw [e1, e2, abs_of_nonneg (Int.fract_nonneg _), abs_of_nonneg (Int.fract_nonneg _)] at h4
  have h5 : δ ≤ Metric.infDist (f z) integerPoints := hle z ⟨hz, hzG⟩
  linarith [hr.2]

/-- **The degree of a map of the surface to the torus is an integer.**  For a map of the half-plane
whose values change by integral points, the pull-back of the form of two small stairs about a
regular value has an integral over the surface that is an integer. -/
theorem exists_int_integral_stairDensity (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {F : ℂ → ℂ} {c : Γ → ℂ}
    (hF : IsAffineEquivariant ι 1 c F) (hc : ∀ γ, c γ ∈ integerPoints)
    (hd : ContDiffOn ℝ 1 F upperHalfPlaneSet) :
    ∃ (w₀ : ℂ) (r : ℝ), 0 < r ∧ r < 1 / 2 ∧ ∃ N : ℤ,
      ∫ z, (χ z : ℂ) * ((stairDensity r (F z - w₀) * (fderiv ℝ F z).det : ℝ) : ℂ) = N := by
  have hU := isOpen_upperHalfPlaneSet
  have hFa : ∀ {z}, z ∈ upperHalfPlaneSet → ContDiffAt ℝ 1 F z := fun hz =>
    hd.contDiffAt (hU.mem_nhds hz)
  obtain ⟨w₀, hreg⟩ := exists_regularValue hU (hd.differentiableOn one_ne_zero)
  have hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, F (moebius (ι γ) z) - w₀ = c γ + (F z - w₀) :=
    fun γ z hz => by rw [hF γ z hz]; simp [add_sub_assoc]
  -- representatives of the preimages
  obtain ⟨T, hTZ, hTcov, hTe⟩ := exists_orbitRepresentatives h
    (Z := {z ∈ upperHalfPlaneSet | F z - w₀ ∈ integerPoints}) (fun z hz => hz.1)
    (fun γ z hz => ⟨moebius_mem _ hz.1, by
      rw [hinv γ z hz.1]; exact (add_mem_integerPoints (hc γ)).2 hz.2⟩)
    fun K hK hKU => finite_inter_of_regularValue hU hd hreg hK hKU
  have hTU : (T : Set ℂ) ⊆ upperHalfPlaneSet := fun t ht => (hTZ ht).1
  have hT1 : ∀ t ∈ T, ∀ γ, moebius (ι γ) t ∈ T → γ = 1 := fun t ht γ hγ =>
    hfree γ t (hTU ht) (hTe t ht γ hγ)
  -- the discs
  have hloc : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ t ∈ T, Metric.ball t s ⊆ {z ∈ upperHalfPlaneSet |
      dist (F z) (F t) < 1 / 2 ∧ SignType.sign (fderiv ℝ F z).det =
        SignType.sign (fderiv ℝ F t).det} ∧ InjOn F (Metric.ball t s) := by
    refine (Finset.eventually_all T).2 fun t ht => ?_
    have hne := hreg t (hTU ht) (hTZ ht).2
    obtain ⟨V, hV, hinj⟩ := (exists_injOn_of_det_ne_zero (hFa (hTU ht)) hne).1
    have h1 : ContinuousAt (fun z => SignType.sign (fderiv ℝ F z).det) t :=
      ContinuousAt.comp (f := fun z => (fderiv ℝ F z).det) (continuousAt_sign_of_ne_zero hne)
        (ContinuousLinearMap.continuous_det.continuousAt.comp
          ((hFa (hTU ht)).continuousAt_fderiv one_ne_zero))
    filter_upwards [eventually_ball_subset (inter_mem (hU.mem_nhds (hTU ht)) (inter_mem
      ((hFa (hTU ht)).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ one_half_pos))
      (h1.preimage_mem_nhds ((isOpen_discrete {_}).mem_nhds rfl)))), eventually_ball_subset hV]
      with s h1 h2 using ⟨fun z hz => ⟨(h1 hz).1, (h1 hz).2.1, (h1 hz).2.2⟩, hinj.mono h2⟩
  obtain ⟨s, hs, hsep, hs0⟩ := (hloc.and ((eventually_ball_disjoint h hTU hT1).and
    self_mem_nhdsWithin)).exists
  replace hs0 : 0 < s := hs0
  have hs4 : 0 < s / 4 := by positivity
  set G : Set ℂ := ⋃ γ : Γ, ⋃ t ∈ T, upperHalfPlaneSet ∩ moebius (ι γ) ⁻¹' Metric.ball t (s / 4)
    with hG
  have hGo : IsOpen G := isOpen_iUnion fun γ => isOpen_biUnion fun t _ =>
    (contDiffOn_moebius (ι γ)).continuousOn.isOpen_inter_preimage hU Metric.isOpen_ball
  obtain ⟨r, hr0, hrT, hrG⟩ := ((eventually_of_mem (Ioo_mem_nhdsGT one_half_pos) fun r hr => hr).and
    (((Finset.eventually_all T).2 fun t ht => show ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Metric.closedBall (F t) (2 * r) ⊆ F '' Metric.ball t (s / 4) from by
        obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
          ((exists_injOn_of_det_ne_zero (hFa (hTU ht)) (hreg t (hTU ht) (hTZ ht).2)).2 _
            (Metric.ball_mem_nhds t hs4))
        filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
        exact (Metric.closedBall_subset_closedBall (by linarith [hr.2])).trans hsub).and
    (eventually_mem_of_stairDensity_ne_zero (K := tsupport χ) hχ.hasCompactSupport.isCompact hGo
      (f := fun z => F z - w₀) ((hd.continuousOn.mono hχ.tsupport_subset).sub continuousOn_const)
      fun z hz hzΛ => by
        have hzU := hχ.tsupport_subset hz
        obtain ⟨γ, hγ⟩ := hTcov z ⟨hzU, hzΛ⟩
        exact mem_iUnion.2 ⟨γ, mem_biUnion hγ ⟨hzU, Metric.mem_ball_self hs4⟩⟩))).exists
  refine ⟨w₀, r, hr0.1, hr0.2, ∑ t ∈ T, (SignType.sign (fderiv ℝ F t).det : ℤ), ?_⟩
  -- the invariant density
  set q : ℂ → ℝ := fun z => stairDensity r (F z - w₀) * (fderiv ℝ F z).det with hq
  have hqc : ContinuousOn q upperHalfPlaneSet := by
    have h1 := (contDiff_stair hr0.1 (by linarith [hr0.2])).continuous_deriv (by norm_num)
    have h2 := hd.continuousOn.sub (continuousOn_const (c := w₀))
    exact ((h1.comp_continuousOn (continuous_re.comp_continuousOn h2)).mul
      (h1.comp_continuousOn (continuous_im.comp_continuousOn h2))).mul
      (ContinuousLinearMap.continuous_det.comp_continuousOn
        (hd.continuousOn_fderiv_of_isOpen hU le_rfl))
  have hqi : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      ‖deriv (moebius (ι γ)) z‖ ^ 2 * q (moebius (ι γ) z) = q z := fun γ z hz => by
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hc γ
    obtain ⟨h1, h2⟩ := hF.dz_moebius hd γ hz
    have h3 : stairDensity r (F (moebius (ι γ) z) - w₀) = stairDensity r (F z - w₀) := by
      rw [hinv γ z hz, stairDensity, add_re, add_im, ← hm, ← hn, add_comm (m : ℝ),
        add_comm (n : ℝ), deriv_stair_add_intCast, deriv_stair_add_intCast, stairDensity]
    have h4 : ‖deriv (moebius (ι γ)) z‖ ^ 2 * (fderiv ℝ F (moebius (ι γ) z)).det =
        (fderiv ℝ F z).det := by
      rw [dz_eq_wirtinger] at h1
      rw [dzbar_eq_wirtingerBar] at h2
      have e1 : deriv (moebius (ι γ)) z * wirtinger F (moebius (ι γ) z) = wirtinger F z := h1
      have e2 : conj (deriv (moebius (ι γ)) z) * wirtingerBar F (moebius (ι γ) z) =
          wirtingerBar F z := h2
      rw [det_fderiv, det_fderiv, ← e1, ← e2, normSq_mul, normSq_mul, normSq_conj,
        normSq_eq_norm_sq (deriv _ _)]
      ring
    simp only [hq]
    rw [h3, ← h4]
    ring
  have hqT : ∀ t ∈ T, ∀ z ∈ Metric.ball t s, q z ≠ 0 → z ∈ Metric.ball t (s / 4) := by
    intro t ht z hz hne
    have h1 := ((hs t ht).1 hz).2.1
    rw [dist_eq_norm] at h1
    have h2 := dist_le_of_stairDensity_ne_zero hr0.1 hr0.2 (hTZ ht).2 (w := F z - w₀)
      (by rw [sub_sub_sub_cancel_right]; exact (abs_re_le_norm _).trans h1.le)
      (by rw [sub_sub_sub_cancel_right]; exact (abs_im_le_norm _).trans h1.le)
      (left_ne_zero_of_mul hne)
    rw [dist_sub_right] at h2
    obtain ⟨z', hz', he⟩ := hrT t ht (Metric.mem_closedBall.2 h2)
    rwa [← (hs t ht).2 (Metric.ball_subset_ball (by linarith) hz') hz he]
  -- the discs, smoothed
  let ρ (t : ℂ) : ContDiffBump t := ⟨s / 4, s / 2, hs4, by linarith⟩
  have hρ : ∀ t, tsupport (ρ t) ⊆ Metric.ball t s := fun t =>
    (ρ t).tsupport_eq.subset.trans (Metric.closedBall_subset_ball (half_lt_self hs0))
  have hρU : ∀ t ∈ T, tsupport (fun z => ((ρ t z * q z : ℝ) : ℂ)) ⊆ Metric.ball t s := fun t _ =>
    (closure_mono fun z (hz : ((ρ t z * q z : ℝ) : ℂ) ≠ 0) (h0 : ρ t z = 0) =>
      hz (by simp [h0])).trans (hρ t)
  have hρc : ∀ t ∈ T, Continuous fun z => ((ρ t z * q z : ℝ) : ℂ) := fun t ht =>
    ContinuousOn.continuous_of_tsupport_subset (continuous_ofReal.comp_continuousOn
      ((ρ t).continuous.continuousOn.mul hqc)) hU ((hρU t ht).trans fun z hz => ((hs t ht).1 hz).1)
  have hρs : ∀ t ∈ T, HasCompactSupport fun z => ((ρ t z * q z : ℝ) : ℂ) := fun t ht =>
    (isCompact_closedBall t s).of_isClosed_subset (isClosed_tsupport _)
      ((hρU t ht).trans Metric.ball_subset_closedBall)
  have hint : ∀ t ∈ T, ∫ z, ((ρ t z * q z : ℝ) : ℂ) = (SignType.sign (fderiv ℝ F t).det : ℤ) := by
    intro t ht
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball t s) fun z hz =>
      image_eq_zero_of_notMem_tsupport fun hm => hz (hρU t ht hm), integral_complex_ofReal]
    rw [setIntegral_congr_fun (g := q) measurableSet_ball fun z hz => ?_]
    · rw [hq, setIntegral_stairDensity_mul_det measurableSet_ball
        (fun z hz => (hFa ((hs t ht).1 hz).1).differentiableAt one_ne_zero) (hs t ht).2
        (fun z hz => ((hs t ht).1 hz).2.2) (hTZ ht).2 (fun z hz => ((hs t ht).1 hz).2.1) hr0.1 hr0.2
        ((hrT t ht).trans (image_mono (Metric.ball_subset_ball (by linarith))))]
      generalize SignType.sign (fderiv ℝ F t).det = σ
      cases σ <;> simp
    · by_cases h0 : q z = 0
      · simp [h0]
      · simp only [(ρ t).one_of_mem_closedBall (Metric.ball_subset_closedBall (hqT t ht z hz h0)),
          one_mul]
  have hpt : ∀ z, (χ z : ℂ) * (q z : ℂ) = χ z • ∑ᶠ γ, ‖deriv (moebius (ι γ)) z‖ ^ 2 •
      ∑ t ∈ T, ((ρ t (moebius (ι γ) z) * q (moebius (ι γ) z) : ℝ) : ℂ) := by
    intro z
    by_cases hz : χ z = 0
    · simp [hz]
    have hzU := hχ.tsupport_subset (subset_tsupport _ hz)
    rw [Complex.real_smul]
    congr 1
    rw [finsum_congr fun γ => show _ = (((∑ t ∈ T, ρ t (moebius (ι γ) z)) * q z : ℝ) : ℂ) by
      rw [← hqi γ z hzU, ← ofReal_sum, ← Finset.sum_mul, Complex.real_smul, ← ofReal_mul]
      congr 1; ring]
    by_cases hq0 : q z = 0
    · simp [hq0]
    obtain ⟨γ₀, hγ₀⟩ := mem_iUnion.1 (hrG z (subset_tsupport _ hz) (left_ne_zero_of_mul hq0))
    obtain ⟨t₀, ht₀, hm⟩ := mem_iUnion₂.1 hγ₀
    have hone : ∀ γ, ∀ t ∈ T, ρ t (moebius (ι γ) z) ≠ 0 → γ = γ₀ ∧ t = t₀ := fun γ t ht hne => by
      have h1 := hsep t₀ ht₀ t ht (γ * γ₀⁻¹) _ (Metric.ball_subset_ball (by linarith) hm.2) (by
        rw [← moebius_mul _ _ hzU, ← map_mul, inv_mul_cancel_right]
        exact hρ t (subset_tsupport _ hne))
      exact ⟨mul_inv_eq_one.1 h1.1, h1.2.symm⟩
    rw [finsum_eq_single _ γ₀ fun γ hγ => ?_, Finset.sum_eq_single_of_mem t₀ ht₀ fun t ht hne => ?_,
      (ρ t₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hm.2), one_mul]
    · by_contra h0
      exact hne (hone γ₀ t ht h0).2
    · rw [Finset.sum_eq_zero fun t ht => by_contra fun h0 => hγ (hone γ t ht h0).1, zero_mul,
        ofReal_zero]
  rw [Int.cast_sum, ← Finset.sum_congr rfl hint, ← integral_finsetSum _ fun t ht =>
    (hρc t ht).integrable_of_hasCompactSupport (hρs t ht)]
  have hL : IsCompact (⋃ t ∈ T, tsupport (ρ t)) :=
    T.isCompact_biUnion fun t _ => (ρ t).hasCompactSupport.isCompact
  have hLs : tsupport (fun z => ∑ t ∈ T, ((ρ t z * q z : ℝ) : ℂ)) ⊆ ⋃ t ∈ T, tsupport (ρ t) := by
    refine closure_minimal (fun z hz => ?_) hL.isClosed
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact mem_biUnion ht (subset_tsupport _ fun h0 => hne (by simp [h0]))
  exact (integral_congr_ae (Eventually.of_forall hpt)).trans
    (h.integral_cutoff_periodize (q := fun z => ∑ t ∈ T, ((ρ t z * q z : ℝ) : ℂ))
      hχ.contDiff.continuous hχ.hasCompactSupport hχ.tsupport_subset hχ.periodize_eq
      (continuous_finsetSum _ hρc) (hL.of_isClosed_subset (isClosed_tsupport _) hLs)
      (hLs.trans (iUnion₂_subset fun t ht => (hρ t).trans fun z hz => ((hs t ht).1 hz).1)))

end FurtherTheory.Faithful
