/-
A solution of the linearised equations on `T³ × [0, 1]`.
-/
import Canon.Lemmas.FurtherTheory.NahmPole.TransposePairing
import Canon.Lemmas.Gauge.NahmPole.Slab.Solution
import Canon.Lemmas.StatementNotions.NahmPole.PowerIntegral

/-!
# A kernel element on the slab

Flat charts form atlases of the slab `T³ × [0, 1]`.  At the solution in the rough gauge the pair
`(0, sin (π t) (T₁ dx¹ - T₂ dx²))`, with `T₁, T₂` members of the turned triple, solves the
linearised equations.  It vanishes to first order at the ends, so it lies in `y^λ L²` for
`λ < 3/2`.

## Main results

* `KapustinWitten.NahmSlab.exists_atlas`: atlases of flat charts.
* `KapustinWitten.NahmSlab.isKernelElement_kernel`: the solution of the linearised equations.
-/

open Set Filter MeasureTheory Real FurtherTheory.IntervalProduct
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.NahmSlab

/-- **Flat charts form atlases.** -/
theorem exists_atlas {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸) :
    ∃ 𝒰 : Atlas (bundle G) orientation, ∀ c, ∃ σ, IsFlatChart σ (𝒰.chart c) := by
  choose φ hpφ _ hφ using fun p : Slab => exists_isFlatChart p univ_mem
  choose t ht htc hts using fun p : Slab =>
    exists_mem_nhds_isClosed_subset ((φ p).open_source.mem_nhds (hpφ p))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun p => interior (t p))
    (fun _ => isOpen_interior) fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (ht p)⟩
  let e := s.equivFin.symm
  refine ⟨⟨s.card, fun k => φ (e k), fun _ => PUnit.unit, fun k => interior (t (e k)),
    fun k => (hφ _).isOrientedChart, fun _ => subset_univ _, fun _ => isOpen_interior,
    fun _ => isClosed_closure.isCompact,
    fun k => (closure_minimal interior_subset (htc _)).trans (hts _), fun x => ?_⟩,
    fun k => ⟨_, hφ _⟩⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hs (mem_univ x))
  exact ⟨s.equivFin ⟨p, hp⟩, by simpa [e] using hx⟩

/-- The kernel element vanishes to first order. -/
theorem norm_kernel_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (t : Fin 3 → 𝔸) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : ‖kernel t s‖ ≤ π * (‖t 1‖ + ‖t 2‖) * s := by
  have h1 : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ‖a • t 1 + b • t 2‖ ≤ ‖t 1‖ + ‖t 2‖ :=
    fun a b ha hb => (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha)
        (mul_le_of_le_one_left (norm_nonneg _) hb))
  have hs0 : 0 ≤ π * s := by have := hs.1; positivity
  have h0 : 0 ≤ π * (‖t 1‖ + ‖t 2‖) * s := by have := hs.1; positivity
  have h2 : ∀ T : 𝔸, ‖T‖ ≤ ‖t 1‖ + ‖t 2‖ →
      ‖sin (π * s) • T‖ ≤ π * (‖t 1‖ + ‖t 2‖) * s := fun T hT => by
    rw [norm_smul, norm_of_nonneg (sin_pos hs).le]
    calc _ ≤ π * s * (‖t 1‖ + ‖t 2‖) := by gcongr; exact sin_le hs0
      _ = _ := by ring
  refine (pi_norm_le_iff_of_nonneg h0).2 fun ν => ?_
  fin_cases ν
  · simpa [kernel] using h0
  · exact h2 _ (h1 _ _ (abs_cos_le_one _) (abs_sin_le_one _))
  · refine (norm_neg _).trans_le (h2 _ (h1 _ _ ?_ (abs_cos_le_one _)))
    rw [abs_neg]
    exact abs_sin_le_one _
  · simpa [kernel] using h0

/-- A function that is `O(y^p)`, `-1/2 < p`, in the region of a chart is square integrable. -/
theorem memLp_of_norm_le {𝔸 V : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
    [NormedAddCommGroup V] {𝒰 : Atlas (bundle G) orientation} {c : Fin 𝒰.size} {f : Coord → V}
    (hf : ContinuousOn f (𝒰.region c)) {C p : ℝ} (hp : -(1 / 2) < p)
    (h : ∀ z ∈ 𝒰.region c, ‖f z‖ ≤ C * z 3 ^ p) : MemLp f 2 (volume.restrict (𝒰.region c)) := by
  have hm := (𝒰.isOpen_region c).measurableSet
  obtain ⟨R, hR, hKR⟩ := ((𝒰.isCompact_closure_core c).image_of_continuousOn
    ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono
      (𝒰.closure_core_subset c))).isBounded.subset_ball_lt 0 (0 : Coord)
  have hb : 𝒰.region c ⊆ BoundaryPower.box 0 R := fun z hz => by
    have hn := hKR ⟨_, subset_closure hz.1.2, coords_param hz.1.1⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hR] at hn
    refine BoundaryPower.mem_box_iff.2 ⟨⟨hz.2, ?_⟩, fun μ _ => ?_⟩
    · simpa [Real.dist_eq, abs_of_pos (show 0 < z 3 from hz.2)] using hn 3
    · simpa [Real.dist_eq] using hn μ
  refine ((((BoundaryPower.memLp_rpow_box_iff 0 hR p).2 hp).mono_measure
    (Measure.restrict_mono hb le_rfl)).const_mul C).of_le (hf.aestronglyMeasurable hm) ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  exact (h z hz).trans (le_abs_self _)

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
  (ht : Gauge.IsPrincipalTriple G t)

/-- **A solution of the linearised equations** in `y^λ L²` for `λ < 3/2`. -/
theorem isKernelElement_kernel {𝒰 : Atlas (bundle G) orientation}
    (h𝒰 : ∀ c, ∃ σ, IsFlatChart σ (𝒰.chart c)) {lam : ℝ} (hlam : lam < 3 / 2) :
    IsKernelElement flatMetric (solution hG ht) 𝒰 lam fun _ z => (0, kernel t (z 3)) where
  memLp c := by
    obtain ⟨σ, hσ⟩ := h𝒰 c
    have h01 : ∀ z ∈ 𝒰.region c, z 3 ∈ Ioo (0 : ℝ) 1 := fun z hz => hσ.mem_Ioo hz.1.1 hz.2
    refine memLp_of_norm_le (C := π * (‖t 1‖ + ‖t 2‖)) (p := 1 - lam) ?_ (by linarith)
      fun z hz => ?_
    · exact ((continuous_apply 3).continuousOn.rpow_const fun z hz => Or.inl (h01 z hz).1.ne').smul
        (continuousOn_const.prodMk ((contDiffOn_profiles t).2.2.continuousOn.comp
          (continuous_apply 3).continuousOn h01))
    · have hz := h01 z hz
      rw [norm_smul, norm_of_nonneg (rpow_nonneg hz.1.le _), Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (norm_kernel_le t hz) (rpow_nonneg hz.1.le _)).trans_eq ?_
      rw [sub_eq_add_neg, rpow_add hz.1, rpow_one]
      ring
  mem_fieldValues c := Eventually.of_forall fun z κ =>
    ⟨zero_mem _, (profiles_mem t (fun a => Submodule.subset_span (ht.1 a)) _ κ).2.2⟩
  change_eq c d := by
    filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hd μ
    obtain ⟨σ, hσ⟩ := h𝒰 c
    obtain ⟨τ, hτ⟩ := h𝒰 d
    have hc : ∀ X : Matrix n n ℂ, 𝒰.carry c d z X = X := fun X => by
      change (1 : Matrix n n ℂ) * X * 1 = X
      simp
    have hO : domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source ∈ 𝓝 z :=
      mem_of_superset ((𝒰.isOpen_overlap c d).mem_nhds ⟨hz, hd⟩) fun w hw =>
        ⟨hw.1.1.1, 𝒰.mem_source_of_mem_core hw.2⟩
    have h := component_eq_sum (heightForm (kernel t)) hσ.mem hτ.mem hz.1.1 hz.2
      (𝒰.mem_source_of_mem_core hd) μ
    have hz' := 𝒰.change_mem_region ⟨hz, hd⟩
    rw [fderivWithin_of_mem_nhds hO,
      hσ.component_heightForm (isReflected_profiles t).2.2 hz.1.1 hz.2] at h
    refine ⟨by simp [hc], h.trans (Finset.sum_congr rfl fun ν _ => ?_)⟩
    rw [hc]
    exact congrArg (_ • ·) (congrFun
      (hτ.component_heightForm (isReflected_profiles t).2.2 hz'.1.1 hz'.2) ν)
  integral_eq_zero c η h1 h2 h3 := by
    obtain ⟨σ, hσ⟩ := h𝒰 c
    have h01 : ∀ z ∈ 𝒰.region c, z 3 ∈ Ioo (0 : ℝ) 1 := fun z hz => hσ.mem_Ioo hz.1.1 hz.2
    rw [FurtherTheory.TransposePairing.integral_pairing _ _ 𝒰 c
      (u := fun z => (0, kernel t (z 3))) (contDiffOn_const.prodMk
        (((contDiffOn_profiles t).2.2.of_le (by simp)).comp
          (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn h01)) h1 h2 h3]
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    obtain ⟨e1, e2⟩ := components_solution hG ht hσ (𝒰.triv c) hz.1.1 hz.2
    have h0 : jet (fun _ : Coord => (0 : Fin 4 → Matrix n n ℂ)) z = (0, 0) := by
      simp [jet]
      rfl
    rw [linearization, e1, e2, hσ.gram_eq_one hz.1.1, hσ.divCoeff_eq_zero hz.1.1]
    exact (congrArg (η z) ((congrArg (fun j => jetLinearization 1 0 (connection t (z 3))
      (pole t (z 3)) (j, jet (fun v => kernel t (v 3)) z)) h0).trans
        (jetEquations_pole ht.2.1.1 ht.2.1.2.1 ht.2.1.2.2 (h01 z hz)).2)).trans (map_zero (η z))

end KapustinWitten.NahmSlab

end
