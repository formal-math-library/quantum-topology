/-
The forward estimate of the linearisation from estimates near the points of a cover.
-/
import Canon.Lemmas.Gauge.NahmPole.Forward.Reading
import Canon.Lemmas.Gauge.NahmPole.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The forward estimate from local estimates

If sets of coordinates in the charts of an atlas cover the manifold above the boundary and on
each of them the linearisation and `y u` bound an element, then the linearisation and a compact
operator bound the norm of `y^λ H¹₀`: the jets on overlaps are moved boundedly, and `θ y u` with
`θ` of compact support depends compactly on the element.

## Main definitions

* `KapustinWitten.EdgeSobolev.HasLocalEstimate T c A`: the estimate on the set `A` of a chart.

## Main results

* `KapustinWitten.EdgeSobolev.exists_norm_le_of_hasLocalEstimate`: the forward estimate.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}

namespace EdgeSobolev

/-- On the set `A` of coordinates of the chart `c` the image under `T` and the values `θ y u` of
some cut-off `θ` bound an element in square mean. -/
def HasLocalEstimate (T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)) (c : Fin 𝒰.size)
    (A : Set Coord) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ θ : Coord → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
    tsupport θ ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
    ∀ f : EdgeSobolev 𝒰 lam, ∫ z in A ∩ 𝒰.region c, ‖f.rep c z‖ ^ 2 ≤
      C * ((∫ z in 𝒰.region c, ‖(T f).rep c z‖ ^ 2) +
        ∫ z in 𝒰.region c, (θ z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2)

omit [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [CompleteSpace 𝔸] in
/-- The square of the norm of a square integrable class is the integral of the squares. -/
theorem _root_.KapustinWitten.norm_sq_eq_integral {V : Type*} [NormedAddCommGroup V]
    {ν : Measure Coord} (u : Lp V 2 ν) : ‖u‖ ^ 2 = ∫ z, ‖u z‖ ^ 2 ∂ν := by
  have h0 : 0 ≤ ∫ z, ‖u z‖ ^ 2 ∂ν := integral_nonneg fun z => sq_nonneg _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

variable {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}

/-- An element is bounded in every chart by its readings on the sets of a cover. -/
theorem exists_norm_sq_le {A : Fin 𝒰.size → Set Coord} (hA : ∀ c, MeasurableSet (A c))
    (hcov : ∀ d, ∀ z ∈ 𝒰.region d, ∃ c,
      param (𝒰.chart d) z ∈ 𝒰.core c ∧ 𝒰.change d c z ∈ A c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EdgeSobolev 𝒰 lam,
      ‖f‖ ^ 2 ≤ C * ∑ c, ∫ z in A c ∩ 𝒰.region c, ‖f.rep c z‖ ^ 2 := by
  choose M hM hMb using fun d c => 𝒰.exists_norm_transportJet_le lam d c
  choose N hN hNb using fun d c =>
    𝒰.exists_setIntegral_comp_change_le (V := OneJet 𝔸 × OneJet 𝔸) d c
  refine ⟨∑ d, ∑ c, M d c ^ 2 * N d c, Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (sq_nonneg _) (hN d c), fun f => ?_⟩
  set u : Fin 𝒰.size → Coord → OneJet 𝔸 × OneJet 𝔸 := fun c => (A c).indicator (f.rep c)
  have hu : ∀ c, MemLp (u c) 2 (volume.restrict (𝒰.region c)) := fun c =>
    (f.memLp_rep c).indicator (hA c)
  set S := fun c => ∫ z in A c ∩ 𝒰.region c, ‖f.rep c z‖ ^ 2
  have hS : ∀ c, 0 ≤ S c := fun c => integral_nonneg fun z => sq_nonneg _
  have huS : ∀ c, ∫ z in 𝒰.region c, ‖u c z‖ ^ 2 = S c := fun c => by
    simp only [S, inter_comm (A c), u]
    rw [← setIntegral_indicator (hA c)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ A c <;> simp [hz]
  have hd : ∀ d, ‖f.1 d‖ ^ 2 ≤ ∑ c, M d c ^ 2 * N d c * S c := fun d => by
    rw [norm_sq_eq_integral]
    show ∫ z in 𝒰.region d, ‖f.rep d z‖ ^ 2 ≤ _
    have hO : ∀ c, MeasurableSet (𝒰.overlap d c) := fun c => (𝒰.isOpen_overlap d c).measurableSet
    have hi : ∀ c, Integrable ((𝒰.overlap d c).indicator
        fun z => M d c ^ 2 * ‖u c (𝒰.change d c z)‖ ^ 2) (volume.restrict (𝒰.region d)) :=
      fun c => (IntegrableOn.integrable_indicator
        ((hNb d c (u c) (hu c)).1.norm.integrable_sq.const_mul _) (hO c)).mono_measure
          Measure.restrict_le_self
    have hle : ∀ᵐ z ∂volume.restrict (𝒰.region d), ‖f.rep d z‖ ^ 2 ≤
        ∑ c, (𝒰.overlap d c).indicator (fun z => M d c ^ 2 * ‖u c (𝒰.change d c z)‖ ^ 2) z := by
      filter_upwards [eventually_all.2 fun c =>
          f.isWeightedForm_rep.1.transportJet_ae_eq
            (fun c => (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c)) d c,
        eventually_all.2 fun c =>
          f.isWeightedForm_rep.2.transportJet_ae_eq
            (fun c => (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).comp_memLp' (f.memLp_rep c)) d c,
        ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z h1 h2 hz
      obtain ⟨c, hc, hcA⟩ := hcov d z hz
      have hzO : z ∈ 𝒰.overlap d c := ⟨hz, hc⟩
      refine le_trans ?_ (Finset.single_le_sum
        (fun c _ => indicator_nonneg (fun z _ => by positivity) z) (Finset.mem_univ c))
      rw [indicator_of_mem hzO, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [show u c (𝒰.change d c z) = f.rep c (𝒰.change d c z) from indicator_of_mem hcA _]
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      · rw [show (f.rep d z).1 = _ from h1 c hc]
        exact (hMb d c z hzO _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (hM d c))
      · rw [show (f.rep d z).2 = _ from h2 c hc]
        exact (hMb d c z hzO _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (hM d c))
    refine (integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
      (integrable_finsetSum _ fun c _ => hi c) hle).trans ?_
    rw [integral_finsetSum _ fun c _ => hi c]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [setIntegral_indicator (hO c), inter_eq_right.2 (show 𝒰.overlap d c ⊆ 𝒰.region d from
      inter_subset_left), integral_const_mul, mul_assoc, ← huS c]
    exact mul_le_mul_of_nonneg_left (hNb d c (u c) (hu c)).2 (sq_nonneg _)
  have hnn : ∀ d, 0 ≤ ∑ c, M d c ^ 2 * N d c := fun d =>
    Finset.sum_nonneg fun c _ => mul_nonneg (sq_nonneg _) (hN d c)
  have hP : 0 ≤ (∑ d, ∑ c, M d c ^ 2 * N d c) * ∑ c, S c :=
    mul_nonneg (Finset.sum_nonneg fun d _ => hnn d) (Finset.sum_nonneg fun c _ => hS c)
  have hf : ‖f‖ ≤ Real.sqrt ((∑ d, ∑ c, M d c ^ 2 * N d c) * ∑ c, S c) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun d => Real.le_sqrt_of_sq_le ?_
    refine (hd d).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun d _ => hnn d) (Finset.mem_univ d))
      (Finset.sum_nonneg fun c _ => hS c))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun c _ => hS c) (Finset.mem_univ c))
      (mul_nonneg (sq_nonneg _) (hN d c))
  calc ‖f‖ ^ 2 ≤ Real.sqrt ((∑ d, ∑ c, M d c ^ 2 * N d c) * ∑ c, S c) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hf 2
    _ = _ := Real.sq_sqrt hP

/-- **The forward estimate from local estimates.**  Read by a linear equivalence `L` of the pairs
of one-forms with an inner product space, the cut-off values `θ y u` form a compact operator
which, with `T`, bounds the norm. -/
theorem exists_norm_le_of_hasLocalEstimate {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) ≃L[ℝ] F)
    {A : Fin 𝒰.size → Set Coord} (hA : ∀ c, MeasurableSet (A c))
    (hcov : ∀ d, ∀ z ∈ 𝒰.region d, ∃ c,
      param (𝒰.chart d) z ∈ 𝒰.core c ∧ 𝒰.change d c z ∈ A c)
    (hest : ∀ c, HasLocalEstimate T c (A c)) :
    ∃ K : EdgeSobolev 𝒰 lam →L[ℝ] (Fin 𝒰.size → Lp F 2 (volume : Measure Coord)),
      IsCompactOperator K ∧ ∃ C : ℝ, ∀ f, ‖f‖ ≤ C * (‖T f‖ + ‖K f‖) := by
  classical
  choose C hC θ hθ hθc hθU hle using hest
  choose R hR hRe using fun c => EdgeSobolev.exists_isCompactOperator_reading (lam := lam) c
    (L : ((Fin 4 → 𝔸) × (Fin 4 → 𝔸)) →L[ℝ] F) (hθ c) (hθc c) (hθU c)
  obtain ⟨C₀, hC₀, hnorm⟩ := exists_norm_sq_le (lam := lam) hA hcov
  set K := ∑ c, (ContinuousLinearMap.single ℝ
    (fun _ : Fin 𝒰.size => Lp F 2 (volume : Measure Coord)) c).comp (R c)
  have hK : ∀ c f, K f c = R c f := fun c f => by simp [K, Finset.sum_pi_single]
  set κ := ‖(L.symm : F →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸))‖
  refine ⟨K, Finset.sum_induction _
    (fun S : EdgeSobolev 𝒰 lam →L[ℝ] (Fin 𝒰.size → Lp F 2 (volume : Measure Coord)) =>
      IsCompactOperator S) (fun S S' hS hS' => hS.add hS') isCompactOperator_zero fun c _ =>
        (hR c).clm_comp (ContinuousLinearMap.single ℝ
          (fun _ : Fin 𝒰.size => Lp F 2 (volume : Measure Coord)) c),
    Real.sqrt (C₀ * (1 + κ ^ 2) * ∑ c, C c), fun f => ?_⟩
  have hT : ∀ c, ∫ z in 𝒰.region c, ‖(T f).rep c z‖ ^ 2 ≤ ‖T f‖ ^ 2 := fun c => by
    refine le_of_eq_of_le (norm_sq_eq_integral ((T f).1 c)).symm ?_
    have h : ‖(T f).1 c‖ ≤ ‖(T f).1‖ := norm_le_pi_norm _ c
    exact pow_le_pow_left₀ (norm_nonneg ((T f).1 c)) h 2
  have hop : ∀ p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸), ‖p‖ ≤ κ * ‖L p‖ := fun p => by
    simpa using (L.symm : F →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).le_opNorm (L p)
  have hk : ∀ c, ∫ z in 𝒰.region c, (θ c z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2 ≤
      κ ^ 2 * ‖K f‖ ^ 2 := fun c => by
    have hRK : ‖R c f‖ ≤ ‖K f‖ := by rw [← hK c f]; exact norm_le_pi_norm (K f) c
    let G : Coord → ℝ := fun z => κ ^ 2 * ‖(R c f : Coord → F) z‖ ^ 2
    have hGi : Integrable G volume := (Lp.memLp (R c f)).norm.integrable_sq.const_mul (κ ^ 2)
    have hG0 : ∀ z, 0 ≤ G z := fun z => mul_nonneg (sq_nonneg κ) (sq_nonneg _)
    have hGint : ∫ z, G z = κ ^ 2 * ‖R c f‖ ^ 2 := by
      rw [norm_sq_eq_integral (R c f)]
      exact integral_const_mul _ _
    have h1 : ∫ z in 𝒰.region c, (θ c z * z 3 * ‖((f.rep c z).1.1, (f.rep c z).2.1)‖) ^ 2 ≤
        ∫ z in 𝒰.region c, G z := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
        hGi.integrableOn ?_
      filter_upwards [ae_restrict_of_ae (hRe c f),
        ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzc
      simp only [G]
      rw [hz, indicator_of_mem hzc, norm_smul, ← mul_pow]
      refine sq_le_sq' ?_ ?_
      · refine neg_le.1 ((neg_le_abs _).trans ?_)
        rw [abs_mul, abs_norm, ← Real.norm_eq_abs, mul_left_comm κ]
        exact mul_le_mul_of_nonneg_left (hop _) (norm_nonneg _)
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_norm, ← Real.norm_eq_abs, mul_left_comm κ]
        exact mul_le_mul_of_nonneg_left (hop _) (norm_nonneg _)
    calc _ ≤ ∫ z in 𝒰.region c, G z := h1
      _ ≤ ∫ z, G z := setIntegral_le_integral hGi (Eventually.of_forall hG0)
      _ ≤ κ ^ 2 * ‖K f‖ ^ 2 := hGint ▸ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg (R c f)) hRK 2) (sq_nonneg κ)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have hCs : 0 ≤ C₀ * (1 + κ ^ 2) * ∑ c, C c :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => hC c)
  rw [mul_pow, Real.sq_sqrt hCs]
  refine (hnorm f).trans ?_
  rw [mul_assoc C₀, mul_assoc C₀]
  refine mul_le_mul_of_nonneg_left ?_ hC₀
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => (hle c f).trans ?_
  rw [mul_assoc (1 + κ ^ 2), mul_left_comm (1 + κ ^ 2)]
  refine mul_le_mul_of_nonneg_left ((add_le_add (hT c) (hk c)).trans ?_) (hC c)
  nlinarith [mul_nonneg (norm_nonneg (T f)) (norm_nonneg (K f)), sq_nonneg κ,
    mul_nonneg (mul_nonneg (sq_nonneg κ) (norm_nonneg (T f))) (norm_nonneg (K f)),
    mul_nonneg (sq_nonneg κ) (sq_nonneg ‖T f‖), sq_nonneg ‖K f‖]

end EdgeSobolev

end KapustinWitten

end
