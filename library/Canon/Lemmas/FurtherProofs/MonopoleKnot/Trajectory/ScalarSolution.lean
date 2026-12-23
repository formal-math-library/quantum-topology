/-
Scalar equations of second order with a gap.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GapEquation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame

/-!
# Scalar equations with a gap

On the cylinder over a closed framed three-manifold let a potential `m ≥ 0` be bounded, and on each
slice let the energy, the integral of `|df|² + m f²`, bound the square integral.  Then the equation
`-div (dθ) + m θ = g` has a smooth solution of class `L²_1` for each smooth and square integrable
`g`.

## Main results

* `FurtherProofs.MonopoleKnot.integral_sq_le_of_forall_slice`: the energy on the cylinder.
* `FurtherProofs.MonopoleKnot.exists_scalarSolution`: the solution.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace I x}

/-- On a cylinder the energy bounds the square integral of a test function if it does so on each
slice. -/
theorem integral_sq_le_of_forall_slice (he : IsLocalFrameOn I E ∞ e univ) {m : ℝ × Y → ℝ}
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ m) (hm0 : ∀ p, 0 ≤ m p) {K : ℝ}
    (hgap : ∀ t, ∀ f : Y → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∫ y, f y ^ 2 ∂frameVolume e ≤
      K * ∫ y, ∑ i, frameDeriv e i f y ^ 2 + m (t, y) * f y ^ 2 ∂frameVolume e)
    {φ : ℝ × Y → ℝ} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ p, φ p ^ 2 ∂frameVolume (cylinderFrame e) ≤
      |K| * ∫ p, ∑ i, frameDeriv (cylinderFrame e) i φ p ^ 2 + m p * φ p ^ 2
        ∂frameVolume (cylinderFrame e) := by
  have hce := isLocalFrameOn_cylinderFrame he
  have := isLocallyFiniteMeasure_frameVolume hce
  have := isLocallyFiniteMeasure_frameVolume he
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H Y
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hV : frameVolume (cylinderFrame e) = Measure.prod volume (frameVolume e) :=
    (InstantonKnot.MetricFrame.ofFrame he).volume_cylinder
  have hi {u : ℝ × Y → ℝ} (hu : Continuous u) (h : ∀ x ∉ tsupport φ, u x = 0) :
      Integrable u (frameVolume (cylinderFrame e)) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.intro hφc h)
  have hd (i : Fin 4) : Continuous (frameDeriv (cylinderFrame e) i φ) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hφ).continuous
  have hd0 (i : Fin 4) : ∀ p ∉ tsupport φ, frameDeriv (cylinderFrame e) i φ p ^ 2 = 0 :=
    fun p hp => by rw [frameDeriv_eq_zero_of_notMem_tsupport _ _ hp, zero_pow two_ne_zero]
  have i1 : Integrable (fun p => φ p ^ 2) (frameVolume (cylinderFrame e)) :=
    hi (hφ.continuous.pow 2) fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport hp, zero_pow two_ne_zero]
  have i2 : Integrable (fun p => ∑ i : Fin 3, frameDeriv (cylinderFrame e) i.succ φ p ^ 2 +
      m p * φ p ^ 2) (frameVolume (cylinderFrame e)) :=
    hi ((continuous_finsetSum _ fun i _ => (hd i.succ).pow 2).add
      (hm.continuous.mul (hφ.continuous.pow 2))) fun p hp => by
        rw [Finset.sum_eq_zero fun i _ => hd0 i.succ p hp, image_eq_zero_of_notMem_tsupport hp,
          zero_pow two_ne_zero, mul_zero, add_zero]
  have h1 : ∫ p, φ p ^ 2 ∂frameVolume (cylinderFrame e) ≤
      |K| * ∫ p, ∑ i : Fin 3, frameDeriv (cylinderFrame e) i.succ φ p ^ 2 + m p * φ p ^ 2
        ∂frameVolume (cylinderFrame e) := by
    rw [hV] at i1 i2 ⊢
    rw [integral_prod _ i1, integral_prod _ i2, ← integral_const_mul]
    refine integral_mono i1.integral_prod_left (i2.integral_prod_left.const_mul _) fun t => ?_
    have hφt : ContMDiff I 𝓘(ℝ) ∞ fun y => φ (t, y) :=
      hφ.comp (contMDiff_const.prodMk contMDiff_id)
    refine (hgap t _ hφt).trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
      (integral_nonneg fun y => add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
        (mul_nonneg (hm0 _) (sq_nonneg _)))).trans_eq ?_)
    simp only [frameDeriv_cylinderFrame_succ (hφ.mdifferentiableAt (by simp))]
  refine h1.trans (mul_le_mul_of_nonneg_left (integral_mono i2 ?_ fun p => ?_) (abs_nonneg K))
  · exact hi ((continuous_finsetSum _ fun i _ => (hd i).pow 2).add
      (hm.continuous.mul (hφ.continuous.pow 2))) fun p hp => by
        rw [Finset.sum_eq_zero fun i _ => hd0 i p hp, image_eq_zero_of_notMem_tsupport hp,
          zero_pow two_ne_zero, mul_zero, add_zero]
  · rw [Fin.sum_univ_succ (n := 3)]
    exact add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl

/-- **The scalar equation on the cylinder** with a potential which has a gap on each slice. -/
theorem exists_scalarSolution (he : IsLocalFrameOn I E ∞ e univ) {m : ℝ × Y → ℝ}
    (hm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ m) (hm0 : ∀ p, 0 ≤ m p) {C K : ℝ} (hC : ∀ p, m p ≤ C)
    (hgap : ∀ t, ∀ f : Y → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∫ y, f y ^ 2 ∂frameVolume e ≤
      K * ∫ y, ∑ i, frameDeriv e i f y ^ 2 + m (t, y) * f y ^ 2 ∂frameVolume e)
    {g : ℝ × Y → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ g)
    (hg2 : MemLp g 2 (frameVolume (cylinderFrame e))) :
    ∃ θ : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ θ ∧
      MemLp θ 2 (frameVolume (cylinderFrame e)) ∧
      (∀ i, MemLp (frameDeriv (cylinderFrame e) i θ) 2 (frameVolume (cylinderFrame e))) ∧
      ∀ p, -∑ i, (frameDeriv (cylinderFrame e) i (frameDeriv (cylinderFrame e) i θ) p +
        frameDivergence (isLocalFrameOn_cylinderFrame he) i p *
          frameDeriv (cylinderFrame e) i θ p) + m p * θ p = g p := by
  have hce := isLocalFrameOn_cylinderFrame he
  obtain ⟨L, hL⟩ := exists_solution_of_gap hce hm hm0 hC
    fun φ hφ hφc => integral_sq_le_of_forall_slice he hm hm0 hgap hφ hφc
  obtain ⟨θ, hθ, h1, h2, h3⟩ := hL g (fun _ _ => 0) hg (fun _ => contMDiff_const) hg2
    fun _ => MemLp.zero
  have hd (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (frameDeriv (cylinderFrame e) i θ) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hce i) hθ
  have hfin : (L : ℝ≥0∞) * (eLpNorm g 2 (frameVolume (cylinderFrame e)) + ∑ _i : Fin 4,
      eLpNorm (fun _ : ℝ × Y => (0 : ℝ)) 2 (frameVolume (cylinderFrame e))) < ⊤ := by
    simpa using ENNReal.mul_lt_top ENNReal.coe_lt_top hg2.2
  refine ⟨θ, hθ, ⟨hθ.continuous.aestronglyMeasurable, h1.trans_lt hfin⟩,
    fun i => ⟨(hd i).continuous.aestronglyMeasurable, (h2 i).trans_lt hfin⟩, fun p => ?_⟩
  rw [← h3 p, ← Finset.sum_neg_distrib]
  refine congrArg (· + m p * θ p) (Finset.sum_congr rfl fun i _ => ?_)
  have h4 : frameDeriv (cylinderFrame e) i (fun y => 0 - frameDeriv (cylinderFrame e) i θ y) p =
      -frameDeriv (cylinderFrame e) i (frameDeriv (cylinderFrame e) i θ) p := by
    simp only [zero_sub]
    exact frameDeriv_clm_apply (cylinderFrame e) i (-ContinuousLinearMap.id ℝ ℝ)
      ((hd i).mdifferentiableAt (by simp))
  rw [h4]
  ring

end FurtherProofs.MonopoleKnot
