/-
Covariant derivatives of sections which are smooth at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature

/-!
# Covariant derivatives at a point

The covariant derivative of a section at a point depends on the section near the point only, and it
is smooth where the section is smooth.

## Main results

* `FurtherProofs.InstantonKnot.contMDiffAt_frameDeriv`: derivatives along smooth fields.
* `FurtherProofs.InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothAt.gradient`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] {x : M}

/-- **Derivatives along smooth fields are smooth**, at a point. -/
theorem contMDiffAt_frameDeriv [NormedSpace ℝ V] {ι : Type*} {X : ι → (x : M) → TangentSpace I x}
    {i : ι} {f : M → V}
    (hX : ContMDiffAt I I.tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle I M)) x)
    (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f x) : ContMDiffAt I 𝓘(ℝ, V) ∞ (frameDeriv X i f) x := by
  refine contMDiffAt_infty.2 fun m => ?_
  have hm : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have : IsManifold I (m + 1 : ℕ) M := IsManifold.of_le hm
  obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (n := (m + 1 : ℕ))
    fun h => ENat.natCast_ne_top _ (WithTop.coe_injective h)).1 (hf.of_le hm)
  obtain ⟨W, hWu, hW, hxW⟩ := mem_nhds_iff.1 hu
  have h1 := ((hfu.mono hWu).contMDiffOn_tangentMapWithin (m := m) (by simp)
    hW.uniqueMDiffOn).contMDiffAt (x := ⟨x, X i x⟩)
      ((hW.preimage (FiberBundle.continuous_proj E (TangentSpace I))).mem_nhds hxW)
  have h2 := h1.comp x (hX.of_le (WithTop.coe_le_coe.2 le_top : (m : WithTop ℕ∞) ≤ ∞))
  have h3 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, V)) (n := m)).contMDiffAt.comp
    x h2
  rw [← modelWithCornersSelf_prod] at h3
  refine ((ContinuousLinearMap.snd ℝ V V).contMDiff.contMDiffAt.comp x h3).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hxW] with y hy
  exact congrArg (fun L : TangentSpace I y →L[ℝ] V => L (X i y))
    (mfderivWithin_of_isOpen hW hy).symm

variable [InnerProductSpace ℝ V] {n : ℕ} {T : MetricFrame I M n} {F : MetricBundle T V}
  {f g : M → V}

namespace MetricBundle

/-- The covariant derivative at a point depends on the section near the point. -/
theorem deriv_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    F.deriv i f x = F.deriv i g x := by
  have h1 : F.read (T.index x) f =ᶠ[𝓝 x] F.read (T.index x) g := h.mono fun _ hy => congrArg _ hy
  rw [deriv, deriv, h1.eq_of_nhds]
  exact congrArg (fun L : TangentSpace I x →L[ℝ] V => (F.turn (T.index x) x).symm
    (L (T.frame i x) + F.form (T.index x) i x (F.read (T.index x) g x))) h1.mfderiv_eq

variable [FiniteDimensional ℝ V]

/-- A section which is smooth at a point is differentiable near it. -/
theorem IsSmoothAt.eventually_isDiffAt (hf : F.IsSmoothAt f x) : ∀ᶠ y in 𝓝 x, F.IsDiffAt f y := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h1 : ContMDiffAt I 𝓘(ℝ, V) 1 (F.read (T.index x) f) x := hf.of_le (by simp)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h1,
    (T.isOpen_source (T.index x)).mem_nhds (T.mem_source_index x)] with y hy hk
  exact (isDiffAt_iff hk).2 (hy.mdifferentiableAt one_ne_zero)

/-- **The covariant derivative is smooth where the section is smooth.** -/
theorem IsSmoothAt.gradient [CompleteSpace E] (hf : F.IsSmoothAt f x) :
    F.forms.IsSmoothAt (F.gradient f) x := by
  have hk := T.mem_source_index x
  have h1 (i : Fin n) : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => frameDeriv (T.gauge (T.index x)) i
      (F.read (T.index x) f) y + F.gaugeForm (T.index x) i y (F.read (T.index x) f y)) x :=
    (contMDiffAt_frameDeriv ((T.isLocalFrameOn_gauge _).contMDiffAt (T.isOpen_source _) hk i)
      hf).add ((F.contMDiffAt_gaugeForm hk i).clm_apply hf)
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.2 h1)).congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually_isDiffAt, (T.isOpen_source _).mem_nhds hk] with y hy hy'
  exact PiLp.ext fun i => forms_read_gradient hy' hy i

end MetricBundle

end FurtherProofs.InstantonKnot
