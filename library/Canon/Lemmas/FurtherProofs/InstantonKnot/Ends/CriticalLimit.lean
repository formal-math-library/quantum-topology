/-
Limits of connections in harmonic gauge with small gradient.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FlowLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.FormMul
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Bianchi
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.BoundedApprox

/-!
# Limits of connections in harmonic gauge

Let connections `A n = C + im (a n)` on a closed three-manifold be in harmonic gauge with respect to
`C`, with bounded curvature, and let their gradients for a perturbed Chern-Simons function tend to
zero.  Then the forms `a n` solve an elliptic equation `D (a n) + (a n)² = κ n` with bounded right
side.  So a subsequence converges in `L²`, the limit is smooth and gives a critical point, and the
convergence is uniform.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_subseq_isCritical`: the subsequence.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.InstantonKnot

section Mean

variable {X V W : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V]
  [NormedAddCommGroup W] {a : ℕ → X → V} {f : X → V}

/-- The values of a quadratic map at a bounded sequence which converges almost everywhere. -/
private theorem convergesInMean_quadratic [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedSpace ℝ W] (β : V →ₗ[ℝ] V →ₗ[ℝ] W) (hf : ConvergesInMean 2 ν a f)
    (h1 : ∀ n x, ‖a n x‖ ≤ 1) (hae : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    ConvergesInMean 2 ν (fun n x => β (a n x) (a n x)) fun x => β (f x) (f x) := by
  set B := β.toContinuousBilinearMap
  have h2 : ConvergesInMean 2 ν (fun n x => B (a n x) (a n x)) fun x => B (f x) (f x) := by
    refine PropertyP.convergesInMean_clm_apply (by simp)
      (fun n => B.continuous.comp_aestronglyMeasurable (hf.1 n).1) (C := ‖B‖) (fun n => ?_) hf ?_
    · exact ae_of_all _ fun x => (B.le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (h1 n x))
    · filter_upwards [hae] with x hx
      exact ((B.flip (f x)).continuous.tendsto _).comp hx
  exact h2

/-- Uniform convergence on a space of finite measure. -/
private theorem convergesInMean_of_forall_norm_le [IsFiniteMeasure ν] {p : ℝ≥0∞}
    (ha : ∀ n, MemLp (a n) p ν) (hf : MemLp f p ν)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖a n x - f x‖ ≤ ε) : ConvergesInMean p ν a f := by
  refine ⟨ha, hf, ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_⟩
  have h1 : Tendsto (fun ε : ℝ => ν univ ^ p.toReal⁻¹ * ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ν univ ^ p.toReal⁻¹)
      (ENNReal.continuous_ofReal.tendsto 0) (Or.inr (by finiteness))
    rw [ENNReal.ofReal_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := ((h1.eventually (ge_mem_nhds hδ)).and self_mem_nhdsWithin).exists
  exact (h ε hε0).mono fun n hn => (eLpNorm_le_of_ae_bound (ae_of_all _ hn)).trans hε

end Mean

section Algebra

/-- The values of the imaginary part of a one-form. -/
theorem toForm_imaginaryPart_apply {n : ℕ} (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) :
    toForm (imaginaryPart a) i = (a i).im := by
  have h1 : (valuesIn n imaginary).starProjection a = WithLp.toLp 2 fun i => (a i).im := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (fun i => Quaternion.re_im (a i)) fun w hw => ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 : (w i).re = 0 := hw i
    simp [Quaternion.inner_def, h2]
  exact congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v i) h1

/-- The quadratic part on the slices. -/
private theorem formMul_headForm (a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    formMul (headForm 3 ℍ[ℝ] a) (headForm 3 ℍ[ℝ] b) = consForm 3 ℍ[ℝ] (WithLp.toLp 2
      (∑ i, a i * b i, WithLp.toLp 2 fun i => a (i + 1) * b (i + 2) - a (i + 2) * b (i + 1))) := by
  have h0 : headForm 3 ℍ[ℝ] a 0 = 0 := rfl
  have h1 (i : Fin 3) : headForm 3 ℍ[ℝ] a i.succ = a i := rfl
  have h0' : headForm 3 ℍ[ℝ] b 0 = 0 := rfl
  have h1' (i : Fin 3) : headForm 3 ℍ[ℝ] b i.succ = b i := rfl
  refine PiLp.ext fun j => ?_
  rw [formMul_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [valueSymbol_apply, Fin.sum_univ_succ, h0, h1, h0', h1']
  refine Fin.cases ?_ (fun j => ?_) j
  · show _ = ∑ i, a i * b i
    simp [symbolMatrix, Fin.sum_univ_succ]
  · show _ = a (j + 1) * b (j + 2) - a (j + 2) * b (j + 1)
    fin_cases j <;> simp [symbolMatrix] <;> abel

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

section Turn

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I N] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n m : ℕ}

/-- The Sobolev classes of sections do not depend on the connection of the bundle. -/
theorem MetricBundle.MemLoc.of_turn_eq {T : MetricFrame I N n} {F F' : MetricBundle T V}
    {f : N → V} (hf : F.MemLoc m f) (h : F.turn = F'.turn) : F'.MemLoc m f := fun k => by
  have h1 := hf k
  simp only [MetricBundle.read, h] at h1 ⊢
  exact h1

/-- The Sobolev classes of forms do not depend on the connection of the bundle. -/
theorem MetricBundle.MemLoc.forms_of_turn_eq {T : MetricFrame I N n} {F F' : MetricBundle T V}
    {f : N → PiLp 2 fun _ : Fin n => V} (hf : F.forms.MemLoc m f) (h : F.turn = F'.turn) :
    F'.forms.MemLoc m f :=
  hf.of_turn_eq <| funext fun k => funext fun x => LinearIsometryEquiv.ext fun a =>
    PiLp.ext fun i => by rw [MetricBundle.forms_turn_apply, MetricBundle.forms_turn_apply, h]

/-- The Sobolev classes of values do not depend on the connection of the bundle. -/
theorem MetricBundle.MemLoc.values_of_turn_eq {T : MetricFrame I N 4} {F F' : MetricBundle T V}
    {f : N → PiLp 2 fun _ : Fin 4 => V} (hf : F.values.MemLoc m f) (h : F.turn = F'.turn) :
    F'.values.MemLoc m f :=
  hf.of_turn_eq <| funext fun k => funext fun x => LinearIsometryEquiv.ext fun a =>
    PiLp.ext fun i => by rw [MetricBundle.values_turn_apply, MetricBundle.values_turn_apply, h]

end Turn

variable {T : MetricFrame I N 3} {F : QuaternionBundle T} {b f : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Pairs with a constant real section are smooth. -/
private theorem isSmooth_constPair [BoundarylessManifold I N] (hb : F.forms.IsSmooth b) (r : ℝ) :
    F.cylinder.values.IsSmooth fun p => consForm 3 ℍ[ℝ] (WithLp.toLp 2 ((r : ℍ[ℝ]), b p.2)) := by
  have h1 : F.IsSmooth fun _ => (r : ℍ[ℝ]) := by
    convert (QuaternionBundle.isSmooth_one (Q := F)).const_smul r using 2 with x
    exact (congrFun Quaternion.algebraMap_def r).symm.trans (Algebra.algebraMap_eq_smul_one r)
  have h2 : (F.prod F.forms).IsSmooth fun x => WithLp.toLp 2 ((r : ℍ[ℝ]), b x) :=
    MetricBundle.isSmooth_prod.2 ⟨h1, hb⟩
  have h3 : IsParallel F.cylinder.forms F.cylinder.values .id :=
    F.toMetricBundle.cylinder_values ▸ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h4 := MetricBundle.isSmooth_consForm h2
  exact h3.isSmooth h4

/-- The imaginary part has as many derivatives as the form. -/
private theorem memLoc_imaginaryPart [I.Boundaryless] [SigmaCompactSpace N] [T2Space N]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] {m : ℕ}
    (hb : F.IsConnection b)
    (hf : F.cylinder.forms.MemLoc m fun p => headForm 3 ℍ[ℝ] (f p.2)) :
    F.cylinder.forms.MemLoc m fun p =>
      headForm 3 ℍ[ℝ] (b p.2 + toForm (imaginaryPart (f p.2))) := by
  have h1 : IsParallel F.cylinder.forms F.cylinder.forms
      ((toForm (n := 4)).toLinearMap ∘ₗ imaginaryPart.toLinearMap) :=
    QuaternionBundle.isParallel_toForm.comp QuaternionBundle.isParallel_imaginaryPart
  convert (hb.path.isConnection_pathForm.1.memLoc m).add (h1.memLoc hf) using 2 with p
  rw [map_add]
  refine congrArg (headForm 3 ℍ[ℝ] (b p.2) + ·) (PiLp.ext fun i => ?_)
  refine Eq.trans ?_ (toForm_imaginaryPart_apply (headForm 3 ℍ[ℝ] (f p.2)) i).symm
  exact Fin.cases Quaternion.im_zero.symm (fun i => toForm_imaginaryPart_apply (f p.2) i) i

/-- The exterior derivative of the imaginary part. -/
private theorem extDeriv_imaginaryPart {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
    {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.forms.IsSmooth b) (i j : Fin n) (x : N) :
    F.extDeriv (fun x => toForm (imaginaryPart (b x))) i j x = (F.extDeriv b i j x).im := by
  have h1 : IsParallel F.forms F.forms
      ((toForm (n := n)).toLinearMap ∘ₗ imaginaryPart.toLinearMap) :=
    QuaternionBundle.isParallel_toForm.comp QuaternionBundle.isParallel_imaginaryPart
  have h2 (i j : Fin n) : F.forms.deriv i (fun x => toForm (imaginaryPart (b x))) x j =
      (F.forms.deriv i b x j).im :=
    (congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v j) (h1.deriv (hb.isDiffAt x) i)).trans
      (toForm_imaginaryPart_apply _ j)
  rw [MetricBundle.extDeriv, MetricBundle.extDeriv, h2, h2]
  exact (Quaternion.im_sub _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- Connections `A n` in harmonic gauge with respect to `C` whose gradients tend to zero. -/
private structure IsHarmonicSequence (S : SliceTerm F) {C : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hC : F.IsConnection C) (A a : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (μ : ℕ → ℝ) : Prop where
  isConnection (n : ℕ) : F.IsConnection (A n)
  isSmooth (n : ℕ) : F.forms.IsSmooth (a n)
  norm_le (n : ℕ) (x : N) : ‖a n x‖ ≤ 1
  apply_eq (n : ℕ) (x : N) (i : Fin 3) : A n x i = C x i + (a n x i).im
  divergence_eq (n : ℕ) (x : N) :
    (F.recentre hC.1).divergence (a n) x = -(μ n : ℍ[ℝ]) - ∑ i, a n x i * a n x i
  extDeriv_eq (n : ℕ) (i j : Fin 3) (x : N) : (F.recentre hC.1).extDeriv (a n) i j x =
    F.curvature (A n) i j x - F.curvature C i j x - ⁅a n x i, a n x j⁆
  gradient_le : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖S.gradient (A n) x‖ ≤ ε

namespace IsHarmonicSequence

variable {S : SliceTerm F} {C : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hC : F.IsConnection C}
  {A a : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {μ : ℕ → ℝ} (h : IsHarmonicSequence S hC A a μ)
include h

/-- The equation of the sequence. -/
private theorem sum_hessianSymbol_eq (n : ℕ) (x : N) :
    ∑ i, hessianSymbol ℍ[ℝ] i (((F.recentre hC.1).prod (F.recentre hC.1).forms).deriv i
      (fun x => WithLp.toLp 2 (0, a n x)) x) =
        -(consForm 3 ℍ[ℝ]).symm (formMul (headForm 3 ℍ[ℝ] (a n x)) (headForm 3 ℍ[ℝ] (a n x))) -
          WithLp.toLp 2 ((μ n : ℍ[ℝ]), F.starCurvature C x) -
            WithLp.toLp 2 (0, S.toFun (A n) x) + WithLp.toLp 2 (0, S.gradient (A n) x) := by
  set Q := F.recentre hC.1
  have h1 : Q.forms.IsSmooth (a n) := h.isSmooth n
  rw [formMul_headForm, LinearIsometryEquiv.symm_apply_apply]
  refine (MetricBundle.sum_hessianSymbol_deriv (MetricBundle.isSmooth_zero.isDiffAt x)
    (h1.isDiffAt x)).trans ?_
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · show Q.divergence (a n) x = -(∑ i, a n x i * a n x i) - (μ n : ℍ[ℝ]) - 0 + 0
    rw [h.divergence_eq]
    abel
  · have h4 : Q.gradient (0 : N → ℍ[ℝ]) x = 0 :=
      MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp)
    show Q.curl (a n) x i - Q.gradient (0 : N → ℍ[ℝ]) x i =
      -(a n x (i + 1) * a n x (i + 2) - a n x (i + 2) * a n x (i + 1)) -
        F.curvature C (i + 1) (i + 2) x - S.toFun (A n) x i + S.gradient (A n) x i
    rw [h4, MetricBundle.curl_apply, h.extDeriv_eq, S.gradient_apply, Ring.lie_def,
      PiLp.zero_apply]
    abel

variable [I.Boundaryless] [T2Space N] [CompactSpace N]

/-- Convergence of the images of the sequence. -/
private theorem convergesInMean {μ₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀))
    {f k : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : ConvergesInMean 2 T.volume a f)
    (hae : ∀ᵐ x ∂T.volume, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hk : ConvergesInMean 2 T.volume (fun n => S.toFun (A n)) k) :
    ConvergesInMean 2 T.volume (fun n x => ∑ i, hessianSymbol ℍ[ℝ] i
      (((F.recentre hC.1).prod (F.recentre hC.1).forms).deriv i
        (fun x => WithLp.toLp 2 (0, a n x)) x)) fun x =>
          -(consForm 3 ℍ[ℝ]).symm (formMul (headForm 3 ℍ[ℝ] (f x)) (headForm 3 ℍ[ℝ] (f x))) -
            WithLp.toLp 2 ((μ₀ : ℍ[ℝ]), F.starCurvature C x) - WithLp.toLp 2 (0, k x) := by
  have hmem {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) :
      MemLp b 2 T.volume := by
    have h3 := hb.1.memLp_restrict 2 (isCompact_univ (X := N))
    rwa [Measure.restrict_univ] at h3
  set ι : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
    (consForm 3 ℍ[ℝ]).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (headForm 3 ℍ[ℝ]).toContinuousLinearMap with hι
  have hι' (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ι b = WithLp.toLp 2 (0, b) :=
    (consForm 3 ℍ[ℝ]).symm_apply_apply _
  have e1 : ConvergesInMean 2 T.volume (fun n x => (consForm 3 ℍ[ℝ]).symm
      (formMul (headForm 3 ℍ[ℝ] (a n x)) (headForm 3 ℍ[ℝ] (a n x)))) fun x =>
        (consForm 3 ℍ[ℝ]).symm (formMul (headForm 3 ℍ[ℝ] (f x)) (headForm 3 ℍ[ℝ] (f x))) :=
    (convergesInMean_quadratic (formMul.compl₁₂ (headForm 3 ℍ[ℝ]) (headForm 3 ℍ[ℝ])) hf h.norm_le
      hae).clm (consForm 3 ℍ[ℝ]).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have e2 : ConvergesInMean 2 T.volume
      (fun n x => WithLp.toLp 2 ((μ n : ℍ[ℝ]), F.starCurvature C x))
        fun x => WithLp.toLp 2 ((μ₀ : ℍ[ℝ]), F.starCurvature C x) := by
    have h3 (r : ℝ) :
        MemLp (fun x => WithLp.toLp 2 ((r : ℍ[ℝ]), F.starCurvature C x)) 2 T.volume := by
      refine ((ι.comp_memLp' (hmem (QuaternionBundle.isConnection_starCurvature hC))).add
        (memLp_const (WithLp.toLp 2 ((r : ℍ[ℝ]), 0)))).ae_eq (ae_of_all _ fun x => ?_)
      show ι (F.starCurvature C x) + _ = _
      rw [hι', ← WithLp.toLp_add]
      simp
    refine convergesInMean_of_forall_norm_le (fun n => h3 _) (h3 _) fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 hμ ε hε] with n hn x
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_fst, ← Quaternion.coe_sub,
      Quaternion.norm_coe]
    exact hn.le
  have e4 : ConvergesInMean 2 T.volume (fun n x => ι (S.gradient (A n) x)) fun _ => 0 := by
    refine convergesInMean_of_forall_norm_le (fun n => ι.comp_memLp'
      (hmem (S.isConnection_gradient (h.isConnection n)))) MemLp.zero' fun ε hε => ?_
    filter_upwards [h.gradient_le ε hε] with n hn x
    rw [sub_zero, hι', WithLp.norm_toLp_snd]
    exact hn x
  set ν := -ContinuousLinearMap.id ℝ (WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]))
  refine ((((e1.clm ν).add (e2.clm ν)).add ((hk.clm ι).clm ν)).add e4).congr
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · refine Eq.trans ?_ (h.sum_hessianSymbol_eq n x).symm
    rw [← hι' (S.toFun (A n) x), ← hι' (S.gradient (A n) x), sub_eq_add_neg, sub_eq_add_neg]
    rfl
  · refine (add_zero _).trans ?_
    beta_reduce
    rw [← hι' (k x), sub_eq_add_neg, sub_eq_add_neg]
    rfl

/-- **The limit is smooth** and solves the equation of critical points. -/
private theorem exists_isSmooth [Nonempty N] {μ₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀))
    {f k : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : ConvergesInMean 2 T.volume a f)
    (hae : ∀ᵐ x ∂T.volume, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    (hk : ConvergesInMean 2 T.volume (fun n => S.toFun (A n)) k)
    (hk' : ∀ m, (F.cylinder.forms.MemLoc m fun p =>
      headForm 3 ℍ[ℝ] (C p.2 + toForm (imaginaryPart (f p.2)))) →
        F.cylinder.values.MemLoc m fun p : ℝ × N => headForm 3 ℍ[ℝ] (k p.2)) :
    ∃ v, F.forms.IsSmooth v ∧ f =ᵐ[T.volume] v ∧ ∀ᵐ x ∂T.volume, ∀ i,
      (F.recentre hC.1).extDeriv v (i + 1) (i + 2) x =
        -⁅v x (i + 1), v x (i + 2)⁆ - F.curvature C (i + 1) (i + 2) x - k x i := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  set Q := F.recentre hC.1
  have hws (n : ℕ) : (Q.prod Q.forms).IsSmooth fun x => WithLp.toLp 2 (0, a n x) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, h.isSmooth n⟩
  have hwf : ConvergesInMean 2 T.volume (fun n x => WithLp.toLp 2 ((0 : ℍ[ℝ]), a n x))
      fun x => WithLp.toLp 2 (0, f x) :=
    (hf.clm ((consForm 3 ℍ[ℝ]).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (headForm 3 ℍ[ℝ]).toContinuousLinearMap)).congr
        (fun n => ae_of_all _ fun x => (consForm 3 ℍ[ℝ]).symm_apply_apply _)
        (ae_of_all _ fun x => (consForm 3 ℍ[ℝ]).symm_apply_apply _)
  have hwg := h.convergesInMean hμ hf hae hk
  set κ : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun p =>
    -consForm 3 ℍ[ℝ] (WithLp.toLp 2 ((μ₀ : ℍ[ℝ]), F.starCurvature C p.2)) -
      headForm 3 ℍ[ℝ] (k p.2) with hκ
  have heq (p : ℝ × N) : consForm 3 ℍ[ℝ] (-(consForm 3 ℍ[ℝ]).symm (formMul
      (headForm 3 ℍ[ℝ] (f p.2)) (headForm 3 ℍ[ℝ] (f p.2))) -
        WithLp.toLp 2 ((μ₀ : ℍ[ℝ]), F.starCurvature C p.2) - WithLp.toLp 2 (0, k p.2)) +
          formMul (consForm 3 ℍ[ℝ] (WithLp.toLp 2 (0, f p.2)))
            (consForm 3 ℍ[ℝ] (WithLp.toLp 2 (0, f p.2))) = κ p := by
    have h1 (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      consForm 3 ℍ[ℝ] (WithLp.toLp 2 (0, b)) = headForm 3 ℍ[ℝ] b := rfl
    rw [map_sub, map_sub, map_neg, LinearIsometryEquiv.apply_symm_apply, h1, h1, hκ]
    beta_reduce
    abel
  have hκ' (m : ℕ)
      (hm : F.cylinder.forms.MemLoc (m + 1) fun p => headForm 3 ℍ[ℝ] (f p.2)) :
      F.cylinder.values.MemLoc (m + 1) κ := by
    have h7 := isSmooth_constPair (QuaternionBundle.isConnection_starCurvature hC).1 μ₀
    exact ((MetricBundle.IsSmooth.neg h7).memLoc (m + 1)).sub
      (hk' (m + 1) (memLoc_imaginaryPart hC hm))
  obtain ⟨v, hv, hfv, hgv⟩ := MetricBundle.exists_isSmooth_of_hessianSymbol hws hwf hwg
    Q.cylinder.isParallelPairing_formMul (ae_of_all _ heq) fun m hm =>
      (hκ' m (hm.forms_of_turn_eq (F' := F.cylinder.toMetricBundle) rfl)).values_of_turn_eq rfl
  have hv12 : Q.IsSmooth (fun x => (v x).fst) ∧ Q.forms.IsSmooth fun x => (v x).snd :=
    MetricBundle.isSmooth_prod.1 hv
  have hv0 (x : N) : (v x).fst = 0 :=
    MetricBundle.eqOn_of_ae_eq (F := Q.toMetricBundle) isOpen_univ
      (fun x _ => hv12.1.isSmoothAt x) (g := fun _ => 0)
      (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x)
      (hfv.mono fun x hx _ => (congrArg (fun p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) =>
        p.fst) hx).symm) (mem_univ x)
  have hfv' : f =ᵐ[T.volume] fun x => (v x).snd := hfv.mono fun x hx =>
    congrArg (fun p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) => p.snd) hx
  refine ⟨fun x => (v x).snd, hv12.2, hfv', ?_⟩
  filter_upwards [hfv', hgv] with x hx hx' i
  have hv' : v = fun x => WithLp.toLp 2 ((0 : N → ℍ[ℝ]) x, (v x).snd) :=
    funext fun x => WithLp.ofLp_injective 2 (Prod.ext (hv0 x) rfl)
  have h1 : ∑ i, hessianSymbol ℍ[ℝ] i ((Q.prod Q.forms).deriv i v x) = _ :=
    (congrArg (fun u => ∑ i, hessianSymbol ℍ[ℝ] i ((Q.prod Q.forms).deriv i u x)) hv').trans
      (MetricBundle.sum_hessianSymbol_deriv (MetricBundle.isSmooth_zero.isDiffAt x)
        (hv12.2.isDiffAt x))
  have h2 := congrArg (fun p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) => p.snd i)
    (hx'.trans h1)
  rw [formMul_headForm, LinearIsometryEquiv.symm_apply_apply] at h2
  have h4 : Q.gradient (0 : N → ℍ[ℝ]) x = 0 :=
    MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp)
  have h3 : -(f x (i + 1) * f x (i + 2) - f x (i + 2) * f x (i + 1)) -
      F.curvature C (i + 1) (i + 2) x - k x i =
        Q.curl (fun x => (v x).snd) x i - Q.gradient (0 : N → ℍ[ℝ]) x i := h2
  rw [h4, PiLp.zero_apply, sub_zero, MetricBundle.curl_apply, hx, ← Ring.lie_def] at h3
  exact h3.symm

/-- **The limit is a critical point.** -/
private theorem exists_isCritical [Nonempty N] {μ₀ : ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀))
    {f : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : ConvergesInMean 2 T.volume a f)
    (hae : ∀ᵐ x ∂T.volume, Tendsto (fun n => a n x) atTop (𝓝 (f x))) :
    ∃ v, F.forms.IsSmooth v ∧ f =ᵐ[T.volume] v ∧
      S.IsCritical fun x => C x + toForm (imaginaryPart (v x)) := by
  have hmem {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b) :
      MemLp b 2 T.volume := by
    have h3 := hb.1.memLp_restrict 2 (isCompact_univ (X := N))
    rwa [Measure.restrict_univ] at h3
  have hA : ConvergesInMean 2 T.volume A fun x => C x + toForm (imaginaryPart (f x)) := by
    have h3 : ConvergesInMean 2 T.volume (fun _ => C) C := .const (hmem hC)
    refine (h3.add (hf.clm (toForm.toContinuousLinearMap ∘L imaginaryPart))).congr
      (fun n => ae_of_all _ fun x => PiLp.ext fun i => ?_) (ae_eq_refl _)
    exact (congrArg (C x i + ·) (toForm_imaginaryPart_apply (a n x) i)).trans
      (h.apply_eq n x i).symm
  obtain ⟨k, hk, hk'⟩ := S.exists_convergesInMean h.isConnection hA
  obtain ⟨v, hv, hfv, hvk⟩ := h.exists_isSmooth hμ hf hae hk hk'
  refine ⟨v, hv, hfv, S.isCritical_iff.2 ?_⟩
  set X := fun x => C x + toForm (imaginaryPart (v x)) with hXdef
  have hv' : F.IsConnection fun x => toForm (imaginaryPart (v x)) :=
    QuaternionBundle.isConnection_toForm (QuaternionBundle.isParallel_imaginaryPart.isSmooth hv)
  have hX : F.IsConnection X := hC.add hv'
  have hkX : k =ᵐ[T.volume] S.toFun X := by
    refine ae_eq_of_convergesInMean two_ne_zero two_ne_zero hk
      ⟨fun n => hmem (S.isConnection (h.isConnection n)), hmem (S.isConnection hX), ?_⟩
    have h1 := (hA.congr (fun n => ae_eq_refl _) (g := X) (hfv.mono fun x hx =>
      congrArg (fun b => C x + toForm (imaginaryPart b)) hx)).2.2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)) (fun _ => zero_le)
        fun n => S.eLpNorm_toFun_sub_le (h.isConnection n) hX
  refine ⟨hX, fun x => MetricBundle.eqOn_of_ae_eq (F := F.forms) (g := fun _ => 0) isOpen_univ
    (fun x _ => (S.isConnection_gradient hX).1.isSmoothAt x)
    (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) ?_ (mem_univ x)⟩
  filter_upwards [hkX, hvk] with x hx hx' _
  refine PiLp.ext fun i => ?_
  have hk0 : (k x i).re = 0 := by
    rw [hx]
    exact (S.isConnection hX).2 x i
  have hC0 : (F.curvature C (i + 1) (i + 2) x).re = 0 :=
    QuaternionBundle.re_curvature hC.2 (hC.1.isDiffAt x) _ _
  have hvQ : (F.recentre hC.1).forms.IsSmooth v := hv
  have h1 := QuaternionBundle.curvature_add (hC.1.isDiffAt x) (hv'.1.isDiffAt x) (i + 1) (i + 2)
  rw [← QuaternionBundle.extDeriv_recentre hC.1, extDeriv_imaginaryPart hvQ, hx'] at h1
  rw [S.gradient_apply, ← hx]
  refine (congrArg (· + k x i) h1).trans ?_
  simp only [toForm_imaginaryPart_apply, Ring.lie_def]
  generalize v x (i + 1) = p
  generalize v x (i + 2) = q
  generalize F.curvature C (i + 1) (i + 2) x = c at hC0
  generalize k x i = d at hk0
  ext <;> simp [hC0, hk0] <;> ring

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- The images of the sequence are bounded. -/
private theorem norm_sum_hessianSymbol_le {K : ℝ} (hCK : ∀ i j x, ‖F.curvature C i j x‖ ≤ K)
    (hAK : ∀ n i j x, ‖F.curvature (A n) i j x‖ ≤ K) (hμ : ∀ n, μ n ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (x : N) : ‖∑ i, hessianSymbol ℍ[ℝ] i (((F.recentre hC.1).prod (F.recentre hC.1).forms).deriv i
      (fun x => WithLp.toLp 2 (0, a n x)) x)‖ ≤ 2 + 3 * (2 * K + 2) := by
  set Q := F.recentre hC.1
  have h1 : Q.forms.IsSmooth (a n) := h.isSmooth n
  have h2 := MetricBundle.sum_hessianSymbol_deriv (F := Q.toMetricBundle) (f := 0)
    (MetricBundle.isSmooth_zero.isDiffAt x) (h1.isDiffAt x)
  have h4 : Q.gradient (0 : N → ℍ[ℝ]) x = 0 :=
    MetricBundle.gradient_eq_zero_of_notMem_tsupport (by simp)
  have ha (i : Fin 3) : ‖a n x i‖ ≤ 1 := (PiLp.norm_apply_le (a n x) i).trans (h.norm_le n x)
  have h5 : ‖Q.divergence (a n) x‖ ≤ 2 := by
    have h7 : ‖∑ i, a n x i * a n x i‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ((le_of_eq ?_).trans
        (pow_le_one₀ (norm_nonneg _) (h.norm_le n x) (n := 2)))
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [norm_mul, sq]
    rw [h.divergence_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, Quaternion.norm_coe, Real.norm_of_nonneg (hμ n).1]
    linarith [(hμ n).2]
  have h6 : ‖Q.curl (a n) x‖ ≤ 3 * (2 * K + 2) := by
    have h7 (i : Fin 3) : ‖Q.curl (a n) x i‖ ≤ 2 * K + 2 := by
      rw [MetricBundle.curl_apply, h.extDeriv_eq, Ring.lie_def]
      refine (norm_sub_le _ _).trans ?_
      have h8 := norm_sub_le (a n x (i + 1) * a n x (i + 2)) (a n x (i + 2) * a n x (i + 1))
      rw [norm_mul, norm_mul] at h8
      have h9 := mul_le_one₀ (ha (i + 1)) (norm_nonneg _) (ha (i + 2))
      linarith [norm_sub_le (F.curvature (A n) (i + 1) (i + 2) x) (F.curvature C (i + 1) (i + 2) x),
        hCK (i + 1) (i + 2) x, hAK n (i + 1) (i + 2) x,
        mul_comm ‖a n x (i + 1)‖ ‖a n x (i + 2)‖]
    rw [PiLp.norm_eq_of_L2]
    refine ((Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ =>
      norm_nonneg _)).trans_eq (Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _))).trans ?_
    rw [Fin.sum_univ_three]
    linarith [h7 0, h7 1, h7 2]
  rw [h4, sub_zero] at h2
  refine (congrArg norm h2).trans_le ?_
  have h7 : WithLp.toLp 2 (Q.divergence (a n) x, Q.curl (a n) x) =
      WithLp.toLp 2 (Q.divergence (a n) x, (0 : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) +
        WithLp.toLp 2 ((0 : ℍ[ℝ]), Q.curl (a n) x) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h7]
  refine (norm_add_le _ _).trans ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  exact add_le_add h5 h6

end IsHarmonicSequence

/-- **Compactness**: connections in harmonic gauge whose gradients tend to zero have a subsequence
which converges uniformly to a critical point. -/
theorem SliceTerm.exists_subseq_isCritical [I.Boundaryless] [T2Space N] [CompactSpace N]
    [Nonempty N]
    (S : SliceTerm F) {C : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hC : F.IsConnection C) {K : ℝ}
    (hCK : ∀ i j x, ‖F.curvature C i j x‖ ≤ K) {A a : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {μ : ℕ → ℝ} (hμ : ∀ n, μ n ∈ Icc (0 : ℝ) 1) (hA : ∀ n, F.IsConnection (A n))
    (hAK : ∀ n i j x, ‖F.curvature (A n) i j x‖ ≤ K) (ha : ∀ n, F.forms.IsSmooth (a n))
    (ha1 : ∀ n x, ‖a n x‖ ≤ 1) (hAa : ∀ n x i, A n x i = C x i + (a n x i).im)
    (hdiv : ∀ n x, (F.recentre hC.1).divergence (a n) x = -(μ n : ℍ[ℝ]) - ∑ i, a n x i * a n x i)
    (hcurl : ∀ n i j x, (F.recentre hC.1).extDeriv (a n) i j x =
      F.curvature (A n) i j x - F.curvature C i j x - ⁅a n x i, a n x j⁆)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖S.gradient (A n) x‖ ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X, S.IsCritical X ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖A (φ n) x - X x‖ ≤ ε := by
  set Q := F.recentre hC.1
  have h0 : IsHarmonicSequence S hC A a μ := ⟨hA, ha, ha1, hAa, hdiv, hcurl, h⟩
  have hws (n : ℕ) : (Q.prod Q.forms).IsSmooth fun x => WithLp.toLp 2 (0, a n x) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, ha n⟩
  obtain ⟨μ₀, -, φ, hφ, hμ₀⟩ := isCompact_Icc.tendsto_subseq hμ
  have hγ : PropertyP.IsDiracSymbol (hessianSymbol ℍ[ℝ]) :=
    isDiracSymbol_of_skew inner_hessianMap hessianMap_hessianMap
  set M := 2 + 3 * (2 * K + 2)
  have hM : 1 ≤ M := by
    have h1 := (norm_nonneg _).trans (hCK 0 0 (Classical.arbitrary N))
    linarith
  have hwM (n : ℕ) (x : N) : ‖WithLp.toLp 2 ((0 : ℍ[ℝ]), a n x)‖ ≤ M ∧ ‖∑ i, hessianSymbol ℍ[ℝ] i
      ((Q.prod Q.forms).deriv i (fun x => WithLp.toLp 2 (0, a n x)) x)‖ ≤ M :=
    ⟨(WithLp.norm_toLp_snd _ _ _ _).trans_le ((ha1 n x).trans hM),
      h0.norm_sum_hessianSymbol_le hCK hAK hμ n x⟩
  obtain ⟨ψ, f, hψ, hf, hae⟩ := (isParallelSymbol_hessianSymbol
    Q.toMetricBundle).exists_subseq_convergesInMean hγ (fun n => hws (φ n)) fun n => hwM (φ n)
  have hχ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have h1 : IsHarmonicSequence S hC (fun n => A (φ (ψ n))) (fun n => a (φ (ψ n)))
      fun n => μ (φ (ψ n)) :=
    ⟨fun n => hA _, fun n => ha _, fun n => ha1 _, fun n => hAa _, fun n => hdiv _,
      fun n => hcurl _, fun ε hε => hχ.tendsto_atTop.eventually (h ε hε)⟩
  set π := WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
  have hae' : ∀ᵐ x ∂T.volume, Tendsto (fun n => a (φ (ψ n)) x) atTop (𝓝 (π (f x))) :=
    hae.mono fun x hx => (π.continuous.tendsto _).comp hx
  obtain ⟨v, hv, hfv, hX⟩ := h1.exists_isCritical (hμ₀.comp hψ.tendsto_atTop) (hf.clm π) hae'
  refine ⟨φ ∘ ψ, hχ, _, hX, fun ε hε => ?_⟩
  have h2 := MetricBundle.eventually_norm_sub_le (fun n => hws (φ (ψ n)))
    (v := fun x => WithLp.toLp 2 (0, v x)) (MetricBundle.isSmooth_prod.2
      ⟨MetricBundle.isSmooth_zero, hv⟩) (fun n => hwM (φ (ψ n))) (by
        filter_upwards [hae', hfv] with x hx hx'
        rw [hx'] at hx
        exact (((WithLp.prod_continuous_toLp 2 ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).comp
          (Continuous.prodMk_right 0)).tendsto (v x)).comp hx) hε
  filter_upwards [h2] with n hn x
  refine le_trans ?_ (hn x)
  have h3 : A (φ (ψ n)) x - (C x + toForm (imaginaryPart (v x))) =
      toForm (imaginaryPart (a (φ (ψ n)) x - v x)) := PiLp.ext fun i => by
    rw [PiLp.sub_apply, PiLp.add_apply, hAa, toForm_imaginaryPart_apply,
      toForm_imaginaryPart_apply, add_sub_add_left_eq_sub]
    exact (Quaternion.im_sub _ _).symm
  refine (congrArg norm h3).trans_le ((toForm.norm_map _).trans_le
    ((norm_imaginaryPart_le _).trans_eq ?_))
  have h4 : WithLp.toLp 2 ((0 : ℍ[ℝ]), a (φ (ψ n)) x) - WithLp.toLp 2 (0, v x) =
      WithLp.toLp 2 (0, a (φ (ψ n)) x - v x) := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
  exact (WithLp.norm_toLp_snd _ _ _ _).symm.trans (congrArg norm h4.symm)

end FurtherProofs.InstantonKnot
