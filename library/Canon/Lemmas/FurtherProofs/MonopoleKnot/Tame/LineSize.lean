/-
The Sobolev norms of paths on the whole line by derivatives on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderShift
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineNorm

/-!
# The norms on the line and the derivatives on the cylinder

The `L²_k` norm on `ℝ × Y` of a smooth path of pairs with compact support in the time, and the norm
in square mean of its derivatives along the frame of the cylinder, bound each other.

## Main result

* `FurtherProofs.MonopoleKnot.exists_lineNorm_le_eLpNorm`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory MonopoleFloer Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Point

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The size of the derivatives at a point is a measurable function of the point. -/
theorem measurable_supSize (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) : Measurable fun x => supSize e {x} k f := by
  induction k generalizing f with
  | zero => simpa [supSize] using hf.continuous.enorm.measurable
  | succ k ih =>
    exact (ih hf).add (Finset.measurable_fun_sum _ fun i _ =>
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf))

/-- The Sobolev norm is the norm in square mean of the size of the derivatives at the points. -/
theorem eLpNorm_supSize_le (he : IsLocalFrameOn I E ∞ e univ) (K : Set M) (k : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    eLpNorm (fun x => supSize e {x} k f) 2 ((frameVolume e).restrict K) ≤ sobolevSize e K k f := by
  induction k generalizing f with
  | zero => simp [supSize, sobolevSize_zero]
  | succ k ih =>
    have hd (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have hm (i : ι) := (measurable_supSize he k (hd i)).aestronglyMeasurable
      (μ := (frameVolume e).restrict K)
    have h : (fun x => supSize e {x} (k + 1) f) = (fun x => supSize e {x} k f) +
        ∑ i, fun x => supSize e {x} k (frameDeriv e i f) := funext fun x => by
      simp [supSize_succ]
    rw [h]
    exact (eLpNorm_add_le (measurable_supSize he k hf).aestronglyMeasurable
      (Finset.aestronglyMeasurable_sum _ fun i _ => hm i) one_le_two).trans (add_le_add (ih hf)
        ((eLpNorm_sum_le (fun i _ => hm i) one_le_two).trans
          (Finset.sum_le_sum fun i _ => ih (hd i))))

/-- The Sobolev norm is bounded by the norm in square mean of the size of the derivatives at the
points. -/
theorem sobolevSize_le_eLpNorm (K : Set M) (k : ℕ) (f : M → V) :
    sobolevSize e K k f ≤ (Fintype.card ι + 1 : ℕ) ^ k *
      eLpNorm (fun x => supSize e {x} k f) 2 ((frameVolume e).restrict K) := by
  induction k generalizing f with
  | zero => simp [supSize, sobolevSize_zero]
  | succ k ih =>
    set N := eLpNorm (fun x => supSize e {x} (k + 1) f) 2 ((frameVolume e).restrict K)
    have h {g : M → V} (hg : ∀ x, supSize e {x} k g ≤ supSize e {x} (k + 1) f) :
        sobolevSize e K k g ≤ (Fintype.card ι + 1 : ℕ) ^ k * N :=
      (ih g).trans (mul_le_mul' le_rfl (eLpNorm_mono_enorm fun x => hg x))
    refine (add_le_add (h fun x => supSize_le_succ) (Finset.sum_le_sum fun i _ =>
      h fun x => supSize_frameDeriv_le i)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring

end Point

section Line

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] [T2Space Y]
include he

/-- **The norms on intervals of length one** and the derivatives at the points bound each other. -/
theorem exists_pathNormNat_le_eLpNorm (k : ℕ) : ∃ C : ℝ≥0, ∀ z : ℝ → MonopoleFloer.Field Y,
    IsSmoothFamily z → ∀ s : ℝ, ENNReal.ofReal (pathNormNat e k fun t => z (t + s)) ≤
        C * eLpNorm (fun p => supSize (cylinderFrame e) {p} k (cylinderField z)) 2
          ((frameVolume (cylinderFrame e)).restrict (Icc s (s + 1) ×ˢ univ)) ∧
      eLpNorm (fun p => supSize (cylinderFrame e) {p} k (cylinderField z)) 2
          ((frameVolume (cylinderFrame e)).restrict (Icc s (s + 1) ×ˢ univ)) ≤
        C * ENNReal.ofReal (pathNormNat e k fun t => z (t + s)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, hC⟩ := exists_pathNormNat_le he k
  refine ⟨C * 5 ^ k, fun z hz s => ?_⟩
  have hf := contMDiff_cylinderField hz
  have h1 := hC (fun t => z (t + s)) (isSmoothFamily_comp hz (contDiff_id.add contDiff_const))
  have h2 : sobolevSize (cylinderFrame e) (Icc 0 1 ×ˢ univ) k (cylinderField fun t => z (t + s)) =
      sobolevSize (cylinderFrame e) (Icc s (s + 1) ×ˢ univ) k (cylinderField z) := by
    rw [← sobolevSize_comp_add he s (measurableSet_Icc.prod MeasurableSet.univ) k hf]
    congr 1
    ext p
    simp [add_comm]
  rw [h2] at h1
  have h3 := sobolevSize_le_eLpNorm (e := cylinderFrame e) (Icc s (s + 1) ×ˢ univ) k
    (cylinderField z)
  have h4 := eLpNorm_supSize_le (isLocalFrameOn_cylinderFrame he) (Icc s (s + 1) ×ˢ univ) k hf
  rw [ENNReal.coe_mul, ENNReal.coe_pow]
  constructor
  · rw [mul_assoc]
    exact h1.1.trans (mul_le_mul' le_rfl (by simpa using h3))
  · refine h4.trans (h1.2.trans (mul_le_mul' (le_mul_of_one_le_right zero_le ?_) le_rfl))
    exact one_le_pow₀ (by norm_num)

omit [CompactSpace Y] [T2Space Y] in
/-- The squares of the norms on the intervals of length one add up. -/
theorem eLpNorm_sq_eq_tsum [SecondCountableTopology Y] (f : ℝ × Y → ℝ≥0∞) :
    eLpNorm f 2 (frameVolume (cylinderFrame e)) ^ 2 = ∑' n : ℤ,
      eLpNorm f 2 ((frameVolume (cylinderFrame e)).restrict (Icc (n : ℝ) (n + 1) ×ˢ univ)) ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have h (μ : Measure (ℝ × Y)) : eLpNorm f 2 μ ^ 2 = ∫⁻ p, f p ^ 2 ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  have h1 (n : ℤ) : (frameVolume (cylinderFrame e)).restrict (Icc (n : ℝ) (n + 1) ×ˢ univ) =
      (frameVolume (cylinderFrame e)).restrict (Ioc (n : ℝ) (n + 1) ×ˢ univ) := by
    rw [frameVolume_cylinderFrame he, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp only [h, h1]
  rw [← lintegral_iUnion (fun n => measurableSet_Ioc.prod MeasurableSet.univ)
    fun m n hmn => (pairwise_disjoint_Ioc_intCast ℝ hmn).set_prod_left univ univ]
  rw [← iUnion_prod_const, iUnion_Ioc_intCast, univ_prod_univ, Measure.restrict_univ]

/-- **The norm on the line** and the derivatives at the points bound each other. -/
theorem exists_lineNorm_le_eLpNorm (k : ℕ) : ∃ C : ℝ≥0, ∀ z : linePaths Y,
    ENNReal.ofReal (lineNorm e k z.1) ≤
        C * eLpNorm (fun p => supSize (cylinderFrame e) {p} k (cylinderField z.1)) 2
          (frameVolume (cylinderFrame e)) ∧
      eLpNorm (fun p => supSize (cylinderFrame e) {p} k (cylinderField z.1)) 2
          (frameVolume (cylinderFrame e)) ≤ C * ENNReal.ofReal (lineNorm e k z.1) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, hC⟩ := exists_pathNormNat_le_eLpNorm he k
  refine ⟨C, fun z => ?_⟩
  have h0 (w : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e k w := Real.sqrt_nonneg _
  have h1 : ENNReal.ofReal (lineNorm e k z.1) ^ 2 =
      ∑' n : ℤ, ENNReal.ofReal (pathNormNat e k fun t => z.1 (t + n)) ^ 2 := by
    have h := hasSum_lineNorm he k z
    have h3 : 0 ≤ lineNorm e k z.1 := Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_pow h3, ← h.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h.summable]
    exact tsum_congr fun n => ENNReal.ofReal_pow (h0 _) 2
  have h2 := eLpNorm_sq_eq_tsum he
    fun p => supSize (cylinderFrame e) {p} k (cylinderField z.1)
  constructor
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, h1, h2, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← mul_pow]
    exact pow_le_pow_left' (hC z.1 z.2.1 n).1 2
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, h1, h2, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← mul_pow]
    exact pow_le_pow_left' (hC z.1 z.2.1 n).2 2

end Line

end FurtherProofs.MonopoleKnot
