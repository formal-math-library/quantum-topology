/-
Primitives of sections of a cylinder over an orbifold in the direction of the line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderPrimitive
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.SectionLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.CurvatureFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Growth

/-!
# Primitives on a cylinder over an orbifold

A smooth section of a cylinder over an orbifold is the derivative of a smooth section in the
direction of the line.  If it decays exponentially with all its derivatives, then so does one of its
primitives.  So decaying one-forms with values in a bundle of quaternion algebras are exact if they
are closed in the direction of the line.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_hasDerivAt_line_of_expDecays`: decaying sections.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_covForm_eq_of_expDecays`: decaying one-forms.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (ExpDecays consForm)
open InstantonKnot.QuaternionBundle (conjForm)
open PropertyP (FormSpace)

variable {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X] {n : ℕ}

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [OrbifoldSpace I X] {T : MetricFrame I X n}
  {F : MetricBundle T ℍ[ℝ]} {g : ℝ × X → ℍ[ℝ]}

/-- A smooth section over a cylinder is a derivative in the direction of the line. -/
theorem exists_hasDerivAt_line (hg : F.cylinder.IsSmooth g) :
    ∃ G : ℝ × X → ℍ[ℝ], F.cylinder.IsSmooth G ∧
      ∀ p, HasDerivAt (fun t => G (t, p.2)) (g p) p.1 := by
  have hc (x : X) : Continuous fun t => g (t, x) := continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_cylinder (hg.isDiffAt (t, x))).continuousAt
  obtain ⟨G, hG, hGg⟩ := InstantonKnot.MetricBundle.exists_hasDerivAt_line (F := F.cover) hg
  refine ⟨fun p => ∫ s in (0 : ℝ)..p.1, g (s, p.2), ?_,
    fun p => ((hc p.2).integral_hasStrictDerivAt 0 p.1).hasDerivAt⟩
  refine (congrArg F.cover.cylinder.IsSmooth (funext fun p => ?_)).mp (hG.sub (hG.slice 0).comp_snd)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G (t, p.2))
    (f' := fun t => g (t, proj p.2)) (fun t _ => hGg (t, p.2))
      ((hc _).intervalIntegrable _ _)).symm

/-- **Primitives of decaying sections.**  A section which decays exponentially with all its
derivatives is the derivative of such a section in the direction of the line. -/
theorem exists_hasDerivAt_line_of_expDecays {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [OrbifoldSpace I X]
    {T : MetricFrame I X n} {F : MetricBundle T ℍ[ℝ]} (hg : F.cylinder.IsSmooth g) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ m, ExpDecays δ fun s => ⨆ x, F.cylinder.orderSize m g (s, x)) :
    ∃ f : ℝ × X → ℍ[ℝ], F.cylinder.IsSmooth f ∧
      (∀ p, HasDerivAt (fun t => f (t, p.2)) (g p) p.1) ∧
        ∀ m, ExpDecays δ fun s => ⨆ x, F.cylinder.orderSize m f (s, x) := by
  obtain ⟨G, hG, hGg⟩ := exists_hasDerivAt_line hg
  obtain ⟨Y, hY, hY'⟩ := exists_expDecays_sub (ε := 1) hδ abs_one hG fun m => by
    simpa only [one_mul, (hGg _).deriv] using h m
  exact ⟨fun p => G p - Y p.2, hG.sub hY.comp_snd,
    fun p => (hGg p).sub_const (Y p.2), fun m => by simpa only [one_mul] using hY' m⟩

end MetricBundle

namespace QuaternionBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {B b : ℝ × X → FormSpace}

/-- The derivatives along the line of a one-form which is closed in this direction. -/
private theorem hasDerivAt_of_covExtDeriv_eq_zero (hb : F.cylinder.forms.IsSmooth b) {p : ℝ × X}
    (hB : B p 0 = 0) {k : Fin 3} (hd : F.cylinder.covExtDeriv B b 0 k.succ p = 0) :
    HasDerivAt (fun t => b (t, p.2) k.succ)
      (F.deriv k (fun x => b (p.1, x) 0) p.2 + ⁅B p k.succ, b p 0⁆) p.1 := by
  have h1 := hb.isDiffAt p
  refine ((PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) k : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt p.1
    (MetricBundle.hasDerivAt_cylinder (MetricBundle.isDiffAt_forms_cylinder h1).2)).congr_deriv ?_
  have h2 : F.cylinder.forms.deriv 0 b p k.succ - F.cylinder.forms.deriv k.succ b p 0 +
    ⁅B p 0, b p k.succ⁆ - ⁅B p k.succ, b p 0⁆ = 0 := hd
  have h3 : F.cylinder.forms.deriv k.succ b p 0 = F.deriv k (fun x => b (p.1, x) 0) p.2 :=
    (MetricBundle.deriv_forms_cylinder_left h1 k.succ).trans
      (MetricBundle.cylinder_deriv_succ (MetricBundle.isDiffAt_forms_cylinder h1).1 k)
  refine (MetricBundle.deriv_forms_cylinder_right h1 0 k).symm.trans ?_
  rw [hB, Ring.lie_def 0, zero_mul, mul_zero, sub_zero, add_zero, h3, sub_sub, sub_eq_zero] at h2
  exact h2

variable (hB : F.cylinder.IsConnection B) (hb : F.cylinder.IsConnection b) {δ : ℝ} (hδ : 0 < δ)
  (hs : ∀ m, ExpDecays δ fun s => ⨆ x, F.cylinder.forms.orderSize m b (s, x)) {U : Set X}
  {C R : ℝ} (hC : ∀ p : ℝ × X, R < p.1 → ‖B p‖ ≤ C)
  (hF : ∀ t, ∀ y ∈ U, ∀ k : Fin 3, F.cylinder.curvature B 0 k.succ (t, y) = 0)
  (hd : ∀ t, ∀ y ∈ U, ∀ k : Fin 3, F.cylinder.covExtDeriv B b 0 k.succ (t, y) = 0)
include hB hb hδ hs hC hF hd

/-- Primitives for connections without component in the direction of the line. -/
private theorem exists_covForm_eq_of_apply_zero (h0 : ∀ p, B p 0 = 0) :
    ∃ f : ℝ × X → ℍ[ℝ], F.cylinder.IsSmooth f ∧ (∀ p, (f p).re = 0) ∧
      (∀ y, Tendsto (fun t => f (t, y)) atTop (𝓝 0)) ∧
        ∀ t, ∀ y ∈ U, F.cylinder.covForm B f (t, y) = b (t, y) := by
  have hb0 := (MetricBundle.isSmooth_forms_cylinder_iff.1 hb.1).1
  obtain ⟨f, hf, hfb, hfs⟩ := MetricBundle.exists_hasDerivAt_line_of_expDecays hb0 hδ fun m =>
    (hs m).mono (.of_forall fun s => iSup_mono fun x =>
      (isParallel_fstL.comp ((F.isParallel_cylinder_prod F.forms).comp
        F.isParallel_consForm.symm)).orderSize_le (fun v => (WithLp.norm_fst_le _ _).trans_eq
          ((consForm 3 ℍ[ℝ]).symm.norm_map v)) m hb.1 (s, x))
  have hlim {V : Type} [NormedAddCommGroup V] {z : ℝ × X → V} {g : ℝ → ℝ≥0∞} (hg : ExpDecays δ g)
      (hz : ∀ s x, ‖z (s, x)‖ₑ ≤ g s) (y : X) : Tendsto (fun t => z (t, y)) atTop (𝓝 0) := by
    obtain ⟨C, -, hC⟩ := hg.exists_norm_le (z := fun s x => z (s, x)) (.of_forall hz)
    exact squeeze_zero_norm' (hC.mono fun s hs => hs y) (InstantonKnot.tendsto_mul_exp hδ C)
  have hf0 (y : X) : Tendsto (fun t => f (t, y)) atTop (𝓝 0) :=
    hlim (hfs 0) (fun s x => le_iSup (fun x => F.cylinder.orderSize 0 f (s, x)) x) y
  have hre (p : ℝ × X) : (f p).re = 0 := by
    let r : ℍ[ℝ] →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ (-1) 0 (-1)
    have h1 (t : ℝ) : HasDerivAt (fun t => (f (t, p.2)).re) 0 t :=
      (r.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hfb (t, p.2))).congr_deriv (hb.2 _ 0)
    exact tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr fun s =>
      is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) p.1 s)
        ((Quaternion.continuous_re.tendsto 0).comp (hf0 p.2))
  refine ⟨f, hf, hre, hf0, fun t y hy => PiLp.ext fun k => ?_⟩
  have h1 (p : ℝ × X) : F.cylinder.covForm B f p 0 = b p 0 := by
    show F.cylinder.deriv 0 f p + ⁅B p 0, f p⁆ = b p 0
    rw [h0, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero]
    exact (MetricBundle.cylinder_deriv_zero (hf.isDiffAt p)).trans (hfb p).deriv
  refine Fin.cases (h1 _) (fun k => ?_) k
  have h2 (s : ℝ) : HasDerivAt (fun s => F.cylinder.covForm B f (s, y) k.succ - b (s, y) k.succ)
      0 s := by
    refine ((hasDerivAt_of_covExtDeriv_eq_zero (isSmooth_covForm hB.1 hf) (p := (s, y)) (h0 _)
      ?_).sub (hasDerivAt_of_covExtDeriv_eq_zero hb.1 (p := (s, y)) (h0 _)
        (hd s y hy k))).congr_deriv ?_
    · rw [covExtDeriv_covForm (hB.1.isDiffAt _) (hf.isSmoothAt _), hF s y hy, Ring.lie_def,
        zero_mul, mul_zero, sub_zero]
    · simp only [h1, sub_self]
  have h3 (s : ℝ) := is_const_of_deriv_eq_zero (fun s => (h2 s).differentiableAt)
    (fun s => (h2 s).deriv) t s
  refine sub_eq_zero.1 (tendsto_nhds_unique (l := atTop) (tendsto_const_nhds.congr h3) ?_)
  have he {m : ℕ} (v : PiLp 2 fun _ : Fin m => ℍ[ℝ]) (k : Fin m) : ‖v k‖ₑ ≤ ‖v‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v k)
  have h4 := hlim (z := fun p => F.cylinder.gradient f p k.succ) (hfs 1) (fun s x =>
    ((he _ _).trans le_add_self).trans (le_iSup (fun x => F.cylinder.orderSize 1 f (s, x)) x)) y
  have h5 := hlim (z := fun p => b p k.succ) (hs 0) (fun s x =>
    (he _ _).trans (le_iSup (fun x => F.cylinder.forms.orderSize 0 b (s, x)) x)) y
  have h6 : Tendsto (fun s => ⁅B (s, y) k.succ, f (s, y)⁆) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_gt_atTop R).mono fun s hs =>
      (PropertyP.Local.norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        ((PiLp.norm_apply_le _ _).trans (hC _ hs)) (norm_nonneg _)) zero_le_two)) ?_
    simpa using ((hf0 y).norm.const_mul C).const_mul 2
  have h7 := (h4.add h6).sub h5
  rw [add_zero, sub_zero] at h7
  exact h7

/-- **Primitives of decaying one-forms on a cylinder.**  From the time `R` on let the connection `B`
have no component in the direction of the line, and over the set `U` no curvature in this direction.
A decaying one-form which is closed in this direction over `U` is the covariant derivative of a
section there, which tends to zero. -/
theorem exists_covForm_eq_of_expDecays [T2Space X] (h0 : ∀ p : ℝ × X, R < p.1 → B p 0 = 0) :
    ∃ f : ℝ × X → ℍ[ℝ], F.cylinder.IsSmooth f ∧ (∀ p, (f p).re = 0) ∧
      (∀ y, Tendsto (fun t => f (t, y)) atTop (𝓝 0)) ∧
        ∀ t, ∀ y ∈ U, F.cylinder.covForm B f (t, y) = b (t, y) := by
  -- the temporal gauge which is one from the time `R` on
  obtain ⟨u, hu, hu1, hu0⟩ : ∃ u ∈ F.cylinder.gaugeGroup, (∀ p : ℝ × X, R < p.1 → u p = 1) ∧
      ∀ p, F.cylinder.gaugeTransform u B p 0 = 0 := by
    obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge hB
    have hne := ne_zero_of_mem_gaugeGroup hu
    have hv := inv_mem_gaugeGroup (slice_mem_gaugeGroup hu (R + 1))
    refine ⟨_, mul_mem hu (static_mem_gaugeGroup hv), fun p hp => ?_, fun p => ?_⟩
    · have h1 (t : ℝ) (ht : t ∈ Ioi R) : HasDerivAt (fun s => u (s, p.2)) 0 t := by
        have h2 := hu0 (t, p.2)
        rw [gaugeTransform_apply, h0 (t, p.2) ht, mul_zero, zero_mul, zero_add, mul_eq_zero,
          inv_eq_zero, or_iff_right (hne _)] at h2
        exact (MetricBundle.hasDerivAt_cylinder (hu.1.isDiffAt _)).congr_deriv h2
      have h3 : u (p.1, p.2) = u (R + 1, p.2) := isOpen_Ioi.is_const_of_deriv_eq_zero
        isPreconnected_Ioi (fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => (h1 t ht).deriv) hp (lt_add_one R)
      exact (congrArg (· * (u (R + 1, p.2))⁻¹) h3).trans (mul_inv_cancel₀ (hne _))
    · rw [gaugeTransform_mul hu (static_mem_gaugeGroup hv), gaugeTransform_static hv hu0 p.1 p.2]
      rfl
  have hne := ne_zero_of_mem_gaugeGroup hu
  have h1 {p : ℝ × X} (hp : R < p.1) : u =ᶠ[𝓝 p] 1 :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds hp)).mono hu1
  have hre (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
    simp only [Quaternion.re_mul]
    ring
  obtain ⟨f, hf, hf', hf0, hfb⟩ := exists_covForm_eq_of_apply_zero (U := U) (C := C) (R := R)
    (hB.gaugeTransform hu) (hb.conjForm hu) hδ
    (fun m => (hs m).mono ((eventually_gt_atTop R).mono fun s hs => iSup_mono fun x =>
      (MetricBundle.orderSize_congr_of_eventuallyEq m ((h1 (p := (s, x)) hs).mono fun q hq =>
        PiLp.ext fun i => by simp [conjForm, hq])).le))
    (fun p hp => by
      rw [gaugeTransform_congr (h1 hp), gaugeTransform_one]
      exact hC p hp)
    (fun t y hy k => by
      rw [curvature_gaugeTransform (hB.1.isDiffAt _) (hu.1.isSmoothAt _) (hne _), hF t y hy,
        mul_zero, zero_mul])
    (fun t y hy k => by
      rw [covExtDeriv_gaugeTransform (hb.1.isDiffAt _) (hu.1.isSmoothAt _) (hne _), hd t y hy,
        mul_zero, zero_mul]) hu0
  have h2 := isSmooth_mul (isSmooth_mul hu.1 hf) (inv_mem_gaugeGroup hu).1
  refine ⟨_, h2, fun p => ?_, fun y => ?_, fun t y hy => PiLp.ext fun k => ?_⟩
  · exact (hre _ _).trans ((congrArg (fun q : ℍ[ℝ] => q.re)
      (inv_mul_cancel_left₀ (hne p) (f p))).trans (hf' p))
  · exact squeeze_zero_norm (fun t => by simp [hu.2])
      (tendsto_zero_iff_norm_tendsto_zero.1 (hf0 y))
  · have h3 := covForm_gaugeTransform (A := B) (hu.1.isSmoothAt (t, y)) (hne _) (h2.isDiffAt _) k
    have h4 : (fun q => (u q)⁻¹ * (u q * f q * (u q)⁻¹) * u q) = f := funext fun q => by
      simp [mul_assoc, hne q]
    rw [h4, hfb t y hy] at h3
    exact (mul_left_cancel₀ (inv_ne_zero (hne _)) (mul_right_cancel₀ (hne _) h3)).symm

end QuaternionBundle

end FurtherProofs.Orbifold
