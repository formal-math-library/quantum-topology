/-
Forms in the slice through a connection, and cut-offs with small derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Mean
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox

/-!
# Coclosed forms

A form `k` is in the slice through the connection `A` if `d_A^* k = 0`, in the weak sense: it is
orthogonal to the covariant derivatives of the test sections.  On a manifold with cut-offs of small
derivatives in `L²`, for example one with cylindrical ends, it is orthogonal to the derivatives of
all bounded sections whose derivative is square integrable, and estimates for test sections hold for
these sections.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCoclosed F A k`: the equation `d_A^* k = 0`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBoundedSection F A f`: bounded imaginary
  sections with square integrable derivative.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSlowCutoff T χ`: cut-offs with small derivatives.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSlowCutoff.integral_inner_eq_zero`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsSlowCutoff.eLpNorm_le`: bounded sections.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The products of an integrable function with bounded functions which tend to one. -/
private theorem convergesInMean_fun_smul {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {χ : ℕ → X → ℝ}
    (hm : ∀ m, AEStronglyMeasurable (χ m) ν) (hχ : ∀ m x, |χ m x| ≤ 1)
    (hlim : ∀ x, Tendsto (fun m => χ m x) atTop (𝓝 1)) {g : X → V} (hg : MemLp g 2 ν) :
    ConvergesInMean 2 ν (fun m x => χ m x • g x) g :=
  PropertyP.convergesInMean_clm_apply (L := fun m x => χ m x • ContinuousLinearMap.id ℝ V)
    ENNReal.ofNat_ne_top (C := 1) (fun m => (hm m).smul_const _) (fun m => ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_one₀ (hχ m x) (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    (.const hg) (ae_of_all _ fun x => by simpa using (hlim x).smul_const (g x))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A k : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : M → ℍ[ℝ]}

/-- The covariant derivative of the product with a real function. -/
theorem QuaternionBundle.covForm_fun_smul {w : M → ℝ} {x : M} (hw : MDifferentiableAt I 𝓘(ℝ) w x)
    (hf : F.IsDiffAt f x) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.covForm A (fun y => w y • f y) x = w x • F.covForm A f x + T.tensorDeriv ℍ[ℝ] w x (f x) := by
  ext i : 1
  rw [PiLp.add_apply, PiLp.smul_apply, T.tensorDeriv_apply, F.covForm_apply, F.covForm_apply,
    MetricBundle.deriv_smul hw hf, Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc]
  module

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

variable (F) in
/-- The form `k` is in the slice through `A`: it solves the equation `d_A^* k = 0` weakly. -/
def QuaternionBundle.IsCoclosed (A k : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ φ : M → ℍ[ℝ], F.IsTest φ → ∫ x, ⟪k x, F.covForm A φ x⟫ ∂T.volume = 0

/-- The smooth imaginary sections, bounded by one, whose covariant derivative is square
integrable. -/
structure QuaternionBundle.IsBoundedSection (F : QuaternionBundle T)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (f : M → ℍ[ℝ]) : Prop where
  isSmooth : F.IsSmooth f
  norm_le_one (x : M) : ‖f x‖ ≤ 1
  re_eq_zero (x : M) : (f x).re = 0
  memLp : MemLp (F.covForm A f) 2 T.volume

/-- Cut-offs with compact support which tend to one, and whose derivatives tend to zero in `L²`. -/
structure MetricFrame.IsSlowCutoff (T : MetricFrame I M n) (χ : ℕ → M → ℝ) : Prop where
  contMDiff (m : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (χ m)
  hasCompactSupport (m : ℕ) : HasCompactSupport (χ m)
  abs_le_one (m : ℕ) (x : M) : |χ m x| ≤ 1
  tendsto (x : M) : Tendsto (fun m => χ m x) atTop (𝓝 1)
  tendsto_deriv (i : Fin n) :
    Tendsto (fun m => eLpNorm (frameDeriv T.frame i (χ m)) 2 T.volume) atTop (𝓝 0)

namespace MetricFrame.IsSlowCutoff

variable {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)

include hχ

/-- The products of bounded functions with the derivatives of the cut-offs tend to zero. -/
theorem convergesInMean_tensorDeriv [BoundarylessManifold I M] [T2Space M] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : M → V}
    (hf : AEStronglyMeasurable f T.volume) (hf1 : ∀ x, ‖f x‖ ≤ 1) :
    ConvergesInMean 2 T.volume (fun m x => T.tensorDeriv V (χ m) x (f x)) 0 :=
  convergesInMean_piLp fun i => by
    have h3 : ∀ m, MemLp (frameDeriv T.frame i (χ m)) 2 T.volume := fun m =>
      (MetricBundle.isSmooth_trivial.2 (hχ.contMDiff m)).memLp_deriv 2 (hχ.hasCompactSupport m) i
        |>.ae_eq (ae_of_all _ fun x => MetricBundle.deriv_trivial i (χ m) x)
    have h4 : ∀ m x, ‖T.tensorDeriv V (χ m) x (f x) i‖ ≤ ‖frameDeriv T.frame i (χ m) x‖ :=
      fun m x => by
        rw [T.tensorDeriv_apply, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hf1 x)
    refine ⟨fun m => (h3 m).of_le (((h3 m).1.smul hf).congr (ae_of_all _ fun x =>
      (T.tensorDeriv_apply (χ m) x (f x) i).symm)) (ae_of_all _ (h4 m)), MemLp.zero, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hχ.tendsto_deriv i)
      (fun _ => zero_le) fun m => eLpNorm_mono fun x => ?_
    exact (congrArg norm (sub_zero _)).trans_le (h4 m x)

variable (hf : F.IsBoundedSection A f)
include hf

/-- The cut-offs of a bounded section are test sections. -/
theorem isTest (m : ℕ) : F.IsTest fun x => χ m x • f x where
  isSmooth := MetricBundle.IsSmooth.smul (hχ.contMDiff m) hf.isSmooth
  hasCompactSupport := (hχ.hasCompactSupport m).smul_right
  re_eq_zero x := by simp [hf.re_eq_zero x]

variable [BoundarylessManifold I M] [T2Space M]

/-- **The derivatives of the cut-offs converge.** -/
theorem convergesInMean : ConvergesInMean 2 T.volume
    (fun m => F.covForm A fun x => χ m x • f x) (F.covForm A f) := by
  have h1 := convergesInMean_fun_smul (fun m => (hχ.contMDiff m).continuous.aestronglyMeasurable)
    hχ.abs_le_one hχ.tendsto hf.memLp
  have h2 := hχ.convergesInMean_tensorDeriv hf.isSmooth.stronglyMeasurable.aestronglyMeasurable
    hf.norm_le_one
  refine (h1.add h2).congr (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact (QuaternionBundle.covForm_fun_smul ((hχ.contMDiff m).mdifferentiableAt (by simp))
      (hf.isSmooth.isDiffAt x) A).symm
  · exact add_zero _

/-- **Coclosed forms are orthogonal to the derivatives of bounded sections.** -/
theorem integral_inner_eq_zero (hk : F.IsCoclosed A k) (hk2 : MemLp k 2 T.volume) :
    ∫ x, ⟪k x, F.covForm A f x⟫ ∂T.volume = 0 :=
  tendsto_nhds_unique
    ((ConvergesInMean.const hk2).tendsto_integral_inner (hχ.convergesInMean hf)).2.2
    (tendsto_const_nhds.congr fun m => (hk _ (hχ.isTest hf m)).symm)

/-- **Estimates for test sections hold for bounded sections.** -/
theorem eLpNorm_le {p : ℝ≥0∞} {C : ℝ≥0} (hC : ∀ φ : M → ℍ[ℝ], F.IsTest φ →
      eLpNorm φ p T.volume ≤ C * eLpNorm (F.covForm A φ) 2 T.volume) :
    eLpNorm f p T.volume ≤ C * eLpNorm (F.covForm A f) 2 T.volume := by
  obtain ⟨h1, -, h2⟩ := hχ.convergesInMean hf
  have hlim := ENNReal.Tendsto.const_mul (h2.const_add (eLpNorm (F.covForm A f) 2 T.volume))
    (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [add_zero] at hlim
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun m =>
    (hχ.isTest hf m).isSmooth.stronglyMeasurable.aestronglyMeasurable) f
      (ae_of_all _ fun x => ?_)).trans ((liminf_le_liminf (Eventually.of_forall fun m =>
        (hC _ (hχ.isTest hf m)).trans ?_)).trans hlim.liminf_eq.le)
  · simpa using (hχ.tendsto x).smul_const (f x)
  · have h3 := eLpNorm_add_le hf.memLp.1 ((h1 m).sub hf.memLp).1 one_le_two
    rw [add_sub_cancel] at h3
    exact mul_le_mul' le_rfl h3

end MetricFrame.IsSlowCutoff

end FurtherProofs.InstantonKnot
