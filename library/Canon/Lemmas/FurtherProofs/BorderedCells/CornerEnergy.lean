/-
The weighted energy of the map of a cell.
-/
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FurtherProofs.BorderedCells.CellMap
import Canon.Lemmas.FurtherProofs.BorderedCells.CornerDecay

/-!
# Finite energy

The map of a cell to the strip takes every value at most twice, so against a function of its values
that is integrable on the strip its energy is finite.  A weight on the disc that vanishes at the
corners like a root of the distance is bounded by such a function.

## Main results

* `FurtherProofs.BorderedCells.IsCellMap.sq_norm_fderiv_re_le`: the energy and the area.
* `FurtherProofs.BorderedCells.integrableOn_weight_mul`: the weighted energy is finite.
-/

open Set Metric MeasureTheory HeegaardFloer BorderedFloer BorderedFloer.Strips
  FloerTheory.BorderedNice
open scoped Manifold ENNReal

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {V : Set H.Surface} {f₀ : H.Surface → ℂ} {j : H.StructureFamily}
  (hj : (j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hj

/-- **The energy is bounded by the area.** -/
theorem IsCellMap.sq_norm_fderiv_re_le (hf₀ : IsCellMap C j f₀) {Φ : ℂ → H.Surface}
    (hΦ : C.IsDiscParam Φ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ r ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), ‖(show ℂ from j r a v)‖ ≤ M * ‖v‖)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ (fun z => (f₀ (Φ z)).re) z‖ ^ 2 ≤
      4 * M * |(fderiv ℝ (fun z => f₀ (Φ z)) z).det| := by
  have hr := Ioo_subset_Icc_self (hf₀.re_mem _ (hΦ.bijOn_ball.mapsTo hz))
  have hd := (((hf₀.contDiffOn hΦ).differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have h1 : fderiv ℝ (fun z => (f₀ (Φ z)).re) z =
      Complex.reCLM.comp (fderiv ℝ (fun z => f₀ (Φ z)) z) :=
    (Complex.reCLM.hasFDerivAt.comp z hd).fderiv
  have h2 : fderiv ℝ (fun z => (f₀ (Φ z)).im) z =
      Complex.imCLM.comp (fderiv ℝ (fun z => f₀ (Φ z)) z) :=
    (Complex.imCLM.hasFDerivAt.comp z hd).fderiv
  have h3 := norm_sq_le_neg_wedge (fun v => (discStructure_sq hΦ hj hr hz v).1)
    (fun v => (discStructure_sq hΦ hj hr hz v).2)
    (norm_discStructure_le hΦ hz hM (hb _ hr _)) (fderiv ℝ (fun z => (f₀ (Φ z)).re) z)
  rw [← wedge_neg, ← hf₀.fderiv_im hΦ hz] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) (by positivity))
  rw [h1, h2, FloerAnalysis.det_eq_im_conj_mul]
  simp [wedge]
  ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- **Finite energy.**  For a weight that vanishes at the corners like a root of the distance the
weighted energy of the map of a cell is finite. -/
theorem integrableOn_weight_mul (h : H.IsEmbeddedCurve j x y ρs Pm Pp E u v) (hn : H.IsDomain u n)
    (hf₀ : IsCellMap C j f₀) (hf₀v : ∀ q, u q ∈ C.param '' ball 0 1 → f₀ (u q) = v q)
    {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ) {b : H.Surface → OpenPartialHomeomorph H.Surface ℂ}
    (hb : ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, IsFlatChart H (b a) ∧ a ∈ (b a).source) {w : ℂ → ℝ}
    (hwc : ContinuousOn w (ball 0 1)) (hw : ∀ z ∈ ball (0 : ℂ) 1, w z ∈ Icc (0 : ℝ) 1) {A : ℝ}
    (hA : ∀ z ∈ ball (0 : ℂ) 1, ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, Φ z ∈ (b a).source →
      w z ^ 2 ≤ A * ‖b a (Φ z)‖) :
    IntegrableOn (fun z => w z * ‖fderiv ℝ (fun z => (f₀ (Φ z)).re) z‖ ^ 2) (ball 0 1) := by
  obtain ⟨M, L, hM, -, hMb⟩ := exists_structure_bounds hj
  obtain ⟨δ, hδ, D, R, hdec⟩ := exists_corner_decay C h hn hj hf₀v hb
  have hsm := hf₀.contDiffOn hΦ
  set F : ℂ → ℂ := fun z => f₀ (Φ z)
  set S : Set ℂ := Complex.re ⁻¹' Ioo (0 : ℝ) 1
  have hS : MeasurableSet S := (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
  have hFS : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ S := fun z hz => hf₀.re_mem _ (hΦ.bijOn_ball.mapsTo hz)
  -- the weight is bounded by a function of the value
  set K := max (√(|A| * |D|)) (Real.exp (δ / 2 * R))
  set q : ℂ → ℝ := fun ζ => K * Real.exp (-(δ / 2) * |ζ.im|)
  have hK0 : 0 < K := lt_max_of_lt_right (Real.exp_pos _)
  have hwq : ∀ z ∈ ball (0 : ℂ) 1, w z ≤ q (F z) := fun z hz => by
    rcases le_or_gt |(F z).im| R with hR | hR
    · refine (hw z hz).2.trans ?_
      calc (1 : ℝ) = Real.exp (δ / 2 * R) * Real.exp (-(δ / 2) * R) := by
            rw [← Real.exp_add]; simp
        _ ≤ q (F z) := mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2
            (mul_le_mul_of_nonpos_left hR (by linarith))) (Real.exp_pos _).le hK0.le
    · obtain ⟨a, ha, hsrc, hle⟩ := hdec _ (hΦ.bijOn_ball.mapsTo hz) hR
      refine le_of_sq_le_sq ((hA z hz a ha hsrc).trans ?_) (by positivity)
      calc A * ‖b a (Φ z)‖ ≤ |A| * (|D| * Real.exp (-δ * |(F z).im|)) := by
            refine mul_le_mul (le_abs_self A) (hle.trans ?_) (norm_nonneg _) (abs_nonneg A)
            exact mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le
        _ = √(|A| * |D|) ^ 2 * Real.exp (-(δ / 2) * |(F z).im|) ^ 2 := by
            rw [Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
            ring_nf
        _ ≤ K ^ 2 * Real.exp (-(δ / 2) * |(F z).im|) ^ 2 := by
            gcongr
            exact le_max_left _ _
        _ = q (F z) ^ 2 := (mul_pow _ _ 2).symm
  -- the area formula
  have hg : Measurable (S.indicator fun ζ => ENNReal.ofReal (q ζ)) :=
    (by fun_prop : Measurable fun ζ => ENNReal.ofReal (q ζ)).indicator hS
  have harea := FloerAnalysis.lintegral_abs_det_mul_eq_lintegral_encard_mul volume
    isOpen_ball.measurableSet (fun z hz => ((hsm.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt) hg
  have hfin : ∫⁻ ζ, (ball (0 : ℂ) 1 ∩ F ⁻¹' {ζ}).encard *
      S.indicator (fun ζ => ENNReal.ofReal (q ζ)) ζ < ∞ := by
    have hle : ∀ ζ, ((ball (0 : ℂ) 1 ∩ F ⁻¹' {ζ}).encard : ℝ≥0∞) ≤ 2 := fun ζ => by
      rw [← (hΦ.bijOn_ball.injOn.mono inter_subset_left).encard_image]
      refine (ENat.toENNReal_mono ((encard_le_encard ?_).trans
        (encard_fibre_le C h hn hj hf₀v ζ))).trans_eq (by norm_num)
      rintro _ ⟨z, ⟨hz, hzζ⟩, rfl⟩
      exact ⟨hΦ.bijOn_ball.mapsTo hz, hzζ⟩
    refine (lintegral_mono fun ζ => mul_le_mul_left (hle ζ) _).trans_lt ?_
    rw [lintegral_const_mul _ hg, lintegral_indicator hS]
    exact ENNReal.mul_lt_top (by simp)
      (FloerAnalysis.EN.setLIntegral_strip_lt_top (half_pos hδ) fun ζ _ => le_rfl)
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable (hwc.mul (ContinuousOn.pow (ContinuousOn.norm ?_) 2))
      isOpen_ball.measurableSet
    exact (Complex.reCLM.contDiff.comp_contDiffOn hsm).continuousOn_fderiv_of_isOpen isOpen_ball
      (by simp)
  calc ∫⁻ z in ball (0 : ℂ) 1, ‖w z * ‖fderiv ℝ (fun z => (f₀ (Φ z)).re) z‖ ^ 2‖ₑ
      ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (4 * M) * (ENNReal.ofReal |(fderiv ℝ F z).det| *
          S.indicator (fun ζ => ENNReal.ofReal (q ζ)) (F z)) := by
        refine setLIntegral_mono' isOpen_ball.measurableSet fun z hz => ?_
        rw [indicator_of_mem (hFS z hz), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_mul (by linarith), Real.enorm_eq_ofReal
            (mul_nonneg (hw z hz).1 (sq_nonneg _))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ q (F z) * (4 * M * |(fderiv ℝ F z).det|) :=
              mul_le_mul (hwq z hz) (hf₀.sq_norm_fderiv_re_le hj hΦ (by linarith)
                (fun r hr a v => (hMb r hr a v).1) hz) (sq_nonneg _) (by positivity)
          _ = _ := by ring
    _ < ∞ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, harea]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

end FurtherProofs.BorderedCells
