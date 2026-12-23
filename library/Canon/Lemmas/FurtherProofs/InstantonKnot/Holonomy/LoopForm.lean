/-
One-forms along the loops of a system as smooth families of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothPaths

/-!
# Forms along loops

The values of a one-form along the loops of a system, from the time zero to the time `t`, are a
path.  It is linear in the form, bounded by the average of the form over the loop, and smooth in
the time, the parameter of the loop and further parameters of the form.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.path`: the path of a form along a loop.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.contDiff_path`: smoothness.
* `FurtherProofs.InstantonKnot.LoopSystem.enorm_path_le`: the bound.
* `FurtherProofs.InstantonKnot.LoopSystem.transport_path`: the transport.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) (j : ι) {a b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

theorem form_add (p : ℝ × Plane) : S.form j (a + b) p = S.form j a p + S.form j b p := by
  simp only [form, LoopGauge.along_apply, Pi.add_apply, PiLp.add_apply, map_add, smul_add,
    Finset.sum_add_distrib]

theorem form_smul (c : ℝ) (p : ℝ × Plane) : S.form j (c • a) p = c • S.form j a p := by
  simp only [form, LoopGauge.along_apply, Pi.smul_apply, PiLp.smul_apply, map_smul,
    Finset.smul_sum, smul_comm c]

theorem re_form (ha : ∀ x i, (a x i).re = 0) (p : ℝ × Plane) : (S.form j a p).re = 0 := by
  rw [form, Quaternion.re_smul, (S.gauge j).re_along (ha _), smul_zero]

variable [FiniteDimensional ℝ E] [CompleteSpace E] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- Smooth families of forms along the loops. -/
theorem contDiff_form {a : Z → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily univ a) :
    ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => S.form j (a z.1) z.2 := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z.2 ∈ S.domain
  · exact (S.contDiff_bump.comp contDiff_snd).contDiffAt.smul
      (((S.gauge j).contDiffOn_along (S.contMDiff_loop j) ha).contDiffAt
        ((isOpen_univ.prod S.isOpen_domain).mem_nhds ⟨mem_univ _, hz⟩))
  · have h1 : ∀ᶠ w in 𝓝 z, w.2 ∉ tsupport S.bump :=
      ((isClosed_tsupport S.bump).preimage continuous_snd).isOpen_compl.mem_nhds
        fun h => hz (S.tsupport_bump h)
    refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [h1] with w hw
    rw [form, image_eq_zero_of_notMem_tsupport hw, zero_smul]

theorem contDiff_form_const (ha : F.forms.IsSmooth a) : ContDiff ℝ ∞ (S.form j a) :=
  (S.contDiff_form j (ha.isSmoothFamily (P := ℝ) (U := univ))).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- The path of a form along a loop up to a time. -/
def path (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : PathSpace :=
  PathSpace.ofFun fun s => p.1 • S.form j a (p.1 * s, p.2)

theorem continuous_path (ha : F.forms.IsSmooth a) (p : ℝ × Plane) :
    Continuous fun s => p.1 • S.form j a (p.1 * s, p.2) := by
  have h := (S.contDiff_form_const j ha).continuous
  fun_prop

theorem path_add (ha : F.forms.IsSmooth a) (hb : F.forms.IsSmooth b) (p : ℝ × Plane) :
    S.path j (a + b) p = S.path j a p + S.path j b p := by
  refine Eq.trans ?_ (PathSpace.ofFun_add (S.continuous_path j ha p) (S.continuous_path j hb p))
  simp only [path, form_add, smul_add]

theorem path_smul (c : ℝ) (ha : F.forms.IsSmooth a) (p : ℝ × Plane) :
    S.path j (c • a) p = c • S.path j a p := by
  refine Eq.trans ?_ (PathSpace.ofFun_smul c (S.continuous_path j ha p))
  simp only [path, form_smul, smul_comm c]

/-- **The path is smooth** in the time, the loop and the parameters of the form. -/
theorem contDiff_path {a : Z → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily univ a) :
    ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => S.path j (a z.1) z.2 := by
  refine PathSpace.contDiff_ofFun (b := fun z : (Z × (ℝ × Plane)) × ℝ =>
    z.1.2.1 • S.form j (a z.1.1) (z.1.2.1 * z.2, z.1.2.2)) ?_
  exact (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).smul ((S.contDiff_form j ha).comp
    (f := fun z : (Z × (ℝ × Plane)) × ℝ => (z.1.1, (z.1.2.1 * z.2, z.1.2.2))) (by fun_prop))

omit [FiniteDimensional ℝ E] in
/-- The derivative of a family of forms along the loops. -/
theorem hasDerivAt_form {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily univ a) (p : ℝ × Plane) (r : ℝ) :
    HasDerivAt (fun r => S.form j (a r) p) (S.form j (fun x => deriv (fun r => a r x) r) p) r := by
  have h1 : HasDerivAt (fun r => a r (S.loop j p)) (deriv (fun r => a r (S.loop j p)) r) r :=
    (((ha.contDiffOn _).contDiffAt Filter.univ_mem).differentiableAt (by simp)).hasDerivAt
  have h2 (i : Fin n) : HasDerivAt (fun r => (S.gauge j).turn p (a r (S.loop j p) i))
      ((S.gauge j).turn p (deriv (fun r => a r (S.loop j p)) r i)) r :=
    (((S.gauge j).turn p).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt r h1
  simp only [form, LoopGauge.along_apply]
  exact (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (h2 i).const_smul
    (T.coeff i (S.loop j p) (velocity I (S.loop j) p))).const_smul (S.bump p)

/-- **The derivative of a family of paths.** -/
theorem hasDerivAt_path {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily univ a) (p : ℝ × Plane) (r : ℝ) :
    HasDerivAt (fun r => S.path j (a r) p) (S.path j (fun x => deriv (fun r => a r x) r) p) r := by
  have h0 : ContDiff ℝ ∞ fun z : ℝ × ℝ => S.form j (a z.1) (p.1 * z.2, p.2) :=
    (S.contDiff_form j ha).comp (f := fun z : ℝ × ℝ => (z.1, (p.1 * z.2, p.2))) (by fun_prop)
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => p.1 • S.form j (a z.1) (p.1 * z.2, p.2) := by fun_prop
  refine (PathSpace.hasDerivAt_ofFun h1 r).congr_deriv
    (congrArg PathSpace.ofFun (funext fun s => ?_))
  exact ((S.hasDerivAt_form j ha (p.1 * s, p.2) r).const_smul p.1).deriv

/-- The path is bounded by the integral of the form over the loop. -/
theorem enorm_path_le (ha : F.forms.IsSmooth a) {C : ℝ≥0}
    (hC : ∀ p, ‖S.form j a p‖ₑ ≤ C * ‖a (S.loop j p)‖ₑ) {p : ℝ × Plane} (hp : 0 ≤ p.1) :
    ‖S.path j a p‖ₑ ≤ C * ∫⁻ s in Icc 0 p.1, ‖a (S.loop j (s, p.2))‖ₑ := by
  have hc : Continuous fun s => S.form j a (s, p.2) :=
    (S.contDiff_form_const j ha).continuous.comp (Continuous.prodMk_left p.2)
  have h1 : ‖S.path j a p‖ = ∫ s in Ioc 0 p.1, ‖S.form j a (s, p.2)‖ := by
    rw [path, PathSpace.norm_ofFun (S.continuous_path j ha p)]
    have h2 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun s => ‖S.form j a (s, p.2)‖) p.1
    rw [mul_zero, mul_one, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hp] at h2
    rw [← h2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [norm_smul, Real.norm_of_nonneg hp]
  rw [← ofReal_norm, h1, ofReal_integral_norm_eq_lintegral_enorm
    ((hc.integrableOn_Icc (a := 0) (b := p.1)).mono_set Ioc_subset_Icc_self),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (lintegral_mono_set Ioc_subset_Icc_self).trans (lintegral_mono fun s => hC _)

theorem isImaginaryPath_form (ha : F.IsConnection a) (y : Plane) :
    PropertyP.IsImaginaryPath fun s => S.form j a (s, y) :=
  ⟨(S.contDiff_form_const j ha.1).continuous.comp (Continuous.prodMk_left y),
    fun s => S.re_form j ha.2 (s, y)⟩

/-- **The transport along the path** of a connection is that along the loop. -/
theorem transport_path (ha : F.IsConnection a) (p : ℝ × Plane) :
    PathSpace.transport (S.path j a p) 1 =
      PropertyP.transport (fun s => S.form j a (s, p.2)) p.1 := by
  have h1 := S.isImaginaryPath_form j ha p.2
  have h2 : PropertyP.IsImaginaryPath fun s => p.1 • S.form j a (p.1 * s, p.2) :=
    ⟨S.continuous_path j ha.1 p, fun s => by
      rw [Quaternion.re_smul, S.re_form j ha.2, smul_zero]⟩
  have h3 := h2.transportMap_apply (β := (S.path j a p).toMap) (fun s => by
    rw [path, PathSpace.ofFun_eq (S.continuous_path j ha.1 p)]
    rfl) 1
  exact h3.trans ((PathSpace.transport_comp_mul h1 p.1 1).trans (by rw [mul_one]))

end FurtherProofs.InstantonKnot.LoopSystem
