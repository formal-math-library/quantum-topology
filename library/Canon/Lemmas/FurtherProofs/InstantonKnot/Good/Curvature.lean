/-
The energy of connections is lower semicontinuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# The energy of connections

If connections converge in `L²`, their curvature converges weakly: integration by parts moves the
derivative to the test form.  So the integral of the square of a parallel part of the curvature does
not jump up in the limit.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.tendsto_integral_inner_curvatureForm`: the
  curvature converges weakly.
* `FurtherProofs.InstantonKnot.QuaternionBundle.lintegral_curvatureForm_le_liminf`: parallel parts
  of the curvature are lower semicontinuous.
* `FurtherProofs.InstantonKnot.SliceTerm.lintegral_curvature_le_liminf`: the energy of connections
  over a cylinder is lower semicontinuous.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Integrals of functions that are small with a function which tends to zero in `L²`. -/
theorem tendsto_integral_of_norm_le {X V κ : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {l : Filter κ} {a : κ → X → V} {e : κ → X → ℝ} {g : X → ℝ} {C : ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => eLpNorm (a n) 2 μ) l (𝓝 0))
    (he : ∀ n x, ‖e n x‖ ≤ ‖a n x‖ * (g x + C * ‖a n x‖)) :
    Tendsto (fun n => ∫ x, e n x ∂μ) l (𝓝 0) := by
  have h1 (n : κ) : ‖∫ x, e n x ∂μ‖ₑ ≤
      eLpNorm (a n) 2 μ * (eLpNorm g 2 μ + ‖C‖ₑ * eLpNorm (a n) 2 μ) := by
    have hm : AEStronglyMeasurable (fun x => C * ‖a n x‖) μ := (ha n).norm.const_mul C
    have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (hg.1.add hm) (ha n).norm
    have h3 := eLpNorm_add_le hg.1 hm one_le_two
    have h4 := eLpNorm_const_smul C (fun x => ‖a n x‖) 2 μ
    rw [eLpNorm_norm] at h2 h4
    exact ((enorm_integral_le_lintegral_enorm _).trans_eq
      eLpNorm_one_eq_lintegral_enorm.symm).trans ((eLpNorm_mono_real (he n)).trans
        (h2.trans (mul_le_mul_right (h3.trans_eq (congrArg _ h4)) _)))
  refine tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ (fun _ => zero_le) h1)
  have h2 := ENNReal.Tendsto.mul h
    (.inr (show eLpNorm g 2 μ + ‖C‖ₑ * 0 ≠ ⊤ by simp [hg.2.ne]))
    (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul h (.inr enorm_ne_top)))
    (.inr ENNReal.zero_ne_top)
  rwa [zero_mul] at h2

/-- The integral of a function is at most that of its positive part. -/
theorem ofReal_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans
    ENNReal.ofReal_toReal_le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {F : QuaternionBundle T} {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The products of the components of two forms. -/
def dyadForm : (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ]
    PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  (mapForm n ∘ₗ (mapForm n ∘ₗ LinearMap.mul ℝ ℍ[ℝ]).flip).flip

theorem norm_dyadForm (a b : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖dyadForm a b‖ = ‖a‖ * ‖b‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h (i j : Fin n) : dyadForm a b i j = a i * b j := rfl
  simp only [mul_pow, PiLp.norm_sq_eq_of_L2, h, norm_mul, Finset.sum_mul_sum]

private theorem isSmooth_dyadForm {a b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.forms.IsSmooth a)
    (hb : F.forms.IsSmooth b) : F.forms.forms.IsSmooth fun x => dyadForm (a x) (b x) :=
  F.isParallelPairing_mul.forms.flip.forms.flip.isSmooth ha hb

/-- The difference of the products of two forms with themselves. -/
theorem norm_dyadForm_sub_le (a b : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖dyadForm a a - dyadForm b b‖ ≤ ‖a - b‖ * (2 * ‖b‖ + ‖a - b‖) := by
  have h : dyadForm a a - dyadForm b b =
      dyadForm (a - b) (a - b) + dyadForm (a - b) b + dyadForm b (a - b) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [h]
  refine norm_add₃_le.trans_eq ?_
  simp only [norm_dyadForm]
  ring

/-- The divergence of a smooth form of compact support. -/
private theorem isSmooth_divergence {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {φ : M → PiLp 2 fun _ : Fin n => V}
    (hφ : G.forms.IsSmooth φ) (hc : HasCompactSupport φ) :
    G.IsSmooth (G.divergence φ) ∧ HasCompactSupport (G.divergence φ) := by
  have h : HasCompactSupport fun x => traceForm (G.forms.gradient φ x) :=
    (MetricBundle.hasCompactSupport_gradient (F := G.forms) hc).comp_left (map_zero traceForm)
  exact ⟨G.isParallel_traceForm.isSmooth (MetricBundle.isSmooth_gradient hφ), h⟩

variable [BoundarylessManifold I M]

/-- The inner product of the curvature with a form. -/
private theorem inner_curvatureForm (ψ : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (hB : F.forms.IsSmooth B) (x : M) : ⟪ψ, F.curvatureForm B x⟫ = ⟪ψ, F.curvatureForm 0 x⟫ +
      ⟪ψ - swapForm ψ, F.forms.gradient B x + dyadForm (B x) (B x)⟫ := by
  have h1 : F.curvatureForm B x = F.curvatureForm 0 x + (F.forms.gradient B x +
      dyadForm (B x) (B x) - swapForm (F.forms.gradient B x + dyadForm (B x) (B x))) := by
    ext i : 1
    ext j : 1
    refine (QuaternionBundle.curvature_eq (hB.isDiffAt x) i j).trans ?_
    rw [MetricBundle.extDeriv, Ring.lie_def, add_assoc, sub_add_sub_comm]
    rfl
  have h2 (u v : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      ⟪u, swapForm v⟫ = ⟪swapForm u, v⟫ := by
    simp only [PiLp.inner_apply, swapForm_apply]
    exact Finset.sum_comm
  rw [h1, inner_add_right, inner_sub_right, inner_sub_left, h2]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M]

/-- Integration by parts moves the derivative of the connection. -/
private theorem integral_inner_gradient_add
    {φ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hφ : F.forms.forms.IsSmooth φ) (hc : HasCompactSupport φ) (hB : F.forms.IsSmooth B) :
    Integrable (fun x => ⟪φ x, dyadForm (B x) (B x)⟫ - ⟪F.forms.divergence φ x, B x⟫) T.volume ∧
      ∫ x, ⟪φ x, F.forms.gradient B x + dyadForm (B x) (B x)⟫ ∂T.volume =
        ∫ x, (⟪φ x, dyadForm (B x) (B x)⟫ - ⟪F.forms.divergence φ x, B x⟫) ∂T.volume := by
  obtain ⟨hD, hDc⟩ := isSmooth_divergence hφ hc
  have h1 := hφ.integrable_inner hc (isSmooth_dyadForm hB hB)
  have h2 := hD.integrable_inner hDc hB
  have h3 := F.forms.integral_inner_divergence hB hφ (.inr hc)
  have h4 := hφ.integrable_inner hc (MetricBundle.isSmooth_gradient hB)
  refine ⟨h1.sub h2, ?_⟩
  rw [integral_sub h1 h2]
  simp only [inner_add_right]
  rw [integral_add h4 h1, add_comm, sub_eq_add_neg]
  simp only [real_inner_comm] at h3 ⊢
  rw [h3, neg_neg]

variable {κ : Type*} {l : Filter κ} {A : κ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The curvature converges weakly** if the connections converge in `L²`. -/
theorem QuaternionBundle.tendsto_integral_inner_curvatureForm (hA : ∀ n, F.forms.IsSmooth (A n))
    (hB : F.forms.IsSmooth B)
    (h : Tendsto (fun n => eLpNorm (fun x => A n x - B x) 2 T.volume) l (𝓝 0))
    {ψ : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hψ : F.forms.forms.IsSmooth ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, ⟪ψ x, F.curvatureForm (A n) x⟫ ∂T.volume) l
      (𝓝 (∫ x, ⟪ψ x, F.curvatureForm B x⟫ ∂T.volume)) := by
  have hφ : F.forms.forms.IsSmooth fun x => ψ x - swapForm (ψ x) :=
    hψ.sub (F.isParallel_swapForm.isSmooth hψ)
  have hφc : HasCompactSupport fun x => ψ x - swapForm (ψ x) :=
    hc.sub (hc.comp_left (map_zero swapForm))
  generalize hφ' : (fun x => ψ x - swapForm (ψ x)) = φ at hφ hφc
  obtain ⟨hD, hDc⟩ := isSmooth_divergence hφ hφc
  obtain ⟨C, hC⟩ := hφc.norm.exists_bound_of_continuous hφ.continuous_norm
  have h1 {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) :
      ∫ x, ⟪ψ x, F.curvatureForm A x⟫ ∂T.volume = ∫ x, ⟪ψ x, F.curvatureForm 0 x⟫ ∂T.volume +
        ∫ x, (⟪φ x, dyadForm (A x) (A x)⟫ - ⟪F.forms.divergence φ x, A x⟫) ∂T.volume := by
    rw [← (integral_inner_gradient_add hφ hφc hA).2, ← integral_add
      (hψ.integrable_inner hc (isSmooth_curvatureForm MetricBundle.isSmooth_zero))
      (hφ.integrable_inner hφc ((MetricBundle.isSmooth_gradient hA).add (isSmooth_dyadForm hA hA)))]
    simp only [inner_curvatureForm _ hA, ← hφ']
  refine tendsto_sub_nhds_zero_iff.1 ?_
  simp only [h1 (hA _), h1 hB, add_sub_add_left_eq_sub, ← integral_sub
    (integral_inner_gradient_add hφ hφc (hA _)).1 (integral_inner_gradient_add hφ hφc hB).1]
  refine tendsto_integral_of_norm_le (g := fun x => ‖F.forms.divergence φ x‖ + 2 * ‖φ x‖ * ‖B x‖)
    (C := C) (fun n => ((hA n).sub hB).stronglyMeasurable.aestronglyMeasurable) ?_ h fun n x => ?_
  · exact (hD.continuous_norm.add ((continuous_const.mul hφ.continuous_norm).mul
      hB.continuous_norm)).memLp_of_hasCompactSupport (hDc.norm.add hφc.norm.mul_left.mul_right)
  · rw [sub_sub_sub_comm, ← inner_sub_right, ← inner_sub_right]
    have h2 := (norm_inner_le_norm (𝕜 := ℝ) (φ x) _).trans
      (mul_le_mul_of_nonneg_left (norm_dyadForm_sub_le (A n x) (B x)) (norm_nonneg (φ x)))
    have h3 := norm_inner_le_norm (𝕜 := ℝ) (F.forms.divergence φ x) (A n x - B x)
    have h4 := mul_le_mul_of_nonneg_right (hC x) (sq_nonneg ‖A n x - B x‖)
    rw [norm_norm] at h4
    refine (norm_sub_le _ _).trans ?_
    nlinarith

/-- **Parallel parts of the curvature are lower semicontinuous** in the mean. -/
theorem QuaternionBundle.lintegral_curvatureForm_le_liminf [l.NeBot] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {G : MetricBundle T W}
    {L : (PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] W}
    (hL : IsParallel F.forms.forms G L) (hA : ∀ n, F.forms.IsSmooth (A n))
    (hB : F.forms.IsSmooth B)
    (h : Tendsto (fun n => eLpNorm (fun x => A n x - B x) 2 T.volume) l (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (‖L (F.curvatureForm B x)‖ ^ 2) ∂T.volume ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (‖L (F.curvatureForm (A n) x)‖ ^ 2) ∂T.volume) l := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hG : G.IsSmooth fun x => L (F.curvatureForm B x) := hL.isSmooth (isSmooth_curvatureForm hB)
  let K : CompactExhaustion M := default
  rw [← setLIntegral_univ, ← K.iUnion_eq, setLIntegral_iUnion_of_directed _
    (monotone_nat_of_le_succ K.subset_succ).directed_le]
  refine iSup_le fun m => ?_
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (K.isCompact m).isClosed (K.subset_interior_succ m)
  have hφ : G.IsSmooth fun x => f x • L (F.curvatureForm B x) := hG.smul f.contMDiff
  have hφc : HasCompactSupport fun x => f x • L (F.curvatureForm B x) :=
    HasCompactSupport.intro (K.isCompact (m + 1)) fun x hx => by rw [hf0 x hx, zero_smul]
  generalize hφ' : (fun x => f x • L (F.curvatureForm B x)) = φ at hφ hφc
  have hψ : F.forms.forms.IsSmooth fun x => ContinuousLinearMap.adjoint L (φ x) :=
    hL.adjoint.isSmooth hφ
  have hψc : HasCompactSupport fun x => ContinuousLinearMap.adjoint L (φ x) :=
    hφc.comp_left (map_zero _)
  have hi {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) : Integrable (fun x =>
      2 * ⟪ContinuousLinearMap.adjoint L (φ x), F.curvatureForm A x⟫ - ⟪φ x, φ x⟫) T.volume :=
    ((hψ.integrable_inner hψc (isSmooth_curvatureForm hA)).const_mul 2).sub
      (hφ.integrable_inner hφc hφ)
  have h1 {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) :
      2 * ∫ x, ⟪ContinuousLinearMap.adjoint L (φ x), F.curvatureForm A x⟫ ∂T.volume -
        ∫ x, ⟪φ x, φ x⟫ ∂T.volume = ∫ x, (2 * ⟪ContinuousLinearMap.adjoint L (φ x),
          F.curvatureForm A x⟫ - ⟪φ x, φ x⟫) ∂T.volume := by
    rw [integral_sub ((hψ.integrable_inner hψc (isSmooth_curvatureForm hA)).const_mul 2)
      (hφ.integrable_inner hφc hφ), integral_const_mul]
  have h2 := ENNReal.tendsto_ofReal (((tendsto_integral_inner_curvatureForm hA hB h hψ
    hψc).const_mul 2).sub_const (∫ x, ⟪φ x, φ x⟫ ∂T.volume))
  simp only [h1 (hA _), h1 hB] at h2
  simp only [ContinuousLinearMap.adjoint_inner_left] at h2 hi
  have h3 (x : M) : 2 * ⟪φ x, L (F.curvatureForm B x)⟫ - ⟪φ x, φ x⟫ =
      (2 * f x - f x ^ 2) * ‖L (F.curvatureForm B x)‖ ^ 2 := by
    rw [← hφ', ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right]
    ring
  have h4 (x : M) : 0 ≤ 2 * ⟪φ x, L (F.curvatureForm B x)⟫ - ⟪φ x, φ x⟫ := by
    rw [h3]
    have := hf x
    exact mul_nonneg (by nlinarith [this.1, this.2]) (sq_nonneg _)
  refine le_trans ?_ (h2.liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun n => ?_)))
  · rw [ofReal_integral_eq_lintegral_ofReal (hi hB) (.of_forall h4)]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral (K m) _)
    refine setLIntegral_congr_fun (K.isCompact m).measurableSet fun x hx => ?_
    rw [h3, hf1.self_of_nhdsSet x hx]
    norm_num
  · refine (ofReal_integral_le (hi (hA n))).trans (lintegral_mono fun x => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have := real_inner_self_nonneg (x := φ x - L (F.curvatureForm (A n) x))
    rw [real_inner_sub_sub_self, real_inner_self_eq_norm_sq (L _)] at this
    linarith

end

section Cylinder

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The part of a form along the time. -/
private theorem isParallel_timePart [BoundarylessManifold I N] {n : ℕ} {T : MetricFrame I N n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : MetricBundle T V) : IsParallel G.cylinder.forms G.cylinder
      (PiLp.proj 2 (fun _ : Fin (n + 1) => V) 0 : (PiLp 2 fun _ : Fin (n + 1) => V) →L[ℝ] V) :=
  isParallel_fstL.comp ((G.isParallel_cylinder_prod G.forms).comp G.isParallel_consForm.symm)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [I.Boundaryless]
  [T2Space N] [SigmaCompactSpace N] [SecondCountableTopology N]

/-- **The energy is lower semicontinuous.** -/
theorem SliceTerm.lintegral_curvature_le_liminf {T : MetricFrame I N 3} (F : QuaternionBundle T)
    {κ : Type*} {l : Filter κ} [l.NeBot] {A : κ → ℝ × N → FormSpace} {B : ℝ × N → FormSpace}
    (hA : ∀ n, F.cylinder.IsConnection (A n)) (hB : F.cylinder.IsConnection B)
    (h : ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
      Tendsto (fun n => eLpNorm (fun x => A n x - B x) p T.cylinder.volume) l (𝓝 0)) :
    ∫⁻ p, ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature B 0 i.succ p‖ ^ 2) ∂T.cylinder.volume ≤
      liminf (fun n => ∫⁻ p, ENNReal.ofReal (∑ i : Fin 3,
        ‖F.cylinder.curvature (A n) 0 i.succ p‖ ^ 2) ∂T.cylinder.volume) l := by
  have hL := (isParallel_timePart F.forms).comp F.isParallel_tailForm.forms
  have h1 := QuaternionBundle.lintegral_curvatureForm_le_liminf (F := F.cylinder)
    (L := LinearMap.toContinuousLinearMap (_ ∘ₗ mapForm 4 (tailForm 3 ℍ[ℝ]))) hL
    (fun n => (hA n).1) hB.1 (h 2 (by simp))
  simp only [PiLp.norm_sq_eq_of_L2] at h1
  exact h1

end Cylinder

end FurtherProofs.InstantonKnot
