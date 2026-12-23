/-
The energy of solutions near a limit on one half of a cylinder.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial

/-!
# Solutions near a limit have finite energy

On one half of the cylinder over a closed three-manifold let `A` be a solution of the equation of
anti-self-duality with a slice term, and `B` a connection which does not depend on the time.  If
`A - B` is bounded and square-integrable, then the energy of `A` is finite, without any assumption
on the energy in advance.

For the energy up to the time `s` is bounded by the flux of the transgression form through the slice
at the time `s`, and this by a constant and the geometric mean of the energy in this slice and the
square of the norm of `A - B` there.  If the energy were infinite, its growth would contradict the
integrability of the latter.

## Main definition

* `FurtherProofs.InstantonKnot.SliceTerm.HasLimit S ε r A B`: the solution `A` is near `B`.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_integral_slice`: the derivative of the flux of a form
  through the slices.
* `FurtherProofs.InstantonKnot.SliceTerm.IsSolutionOn.integral_sliceEnergy_le`: the fluxes bound
  the energy.
* `FurtherProofs.InstantonKnot.SliceTerm.HasLimit.integrableOn_sliceEnergy`: the energy is finite.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open intervalIntegral in
/-- If the integral of `f` is bounded by a constant and the geometric mean of `f` and a function
whose integrals over intervals of length one are bounded, then it is bounded. -/
private theorem integral_le_of_forall_le {f β : ℝ → ℝ} (hf : Continuous f) (hβ : Continuous β)
    (hf0 : ∀ t, 0 ≤ f t) (hβ0 : ∀ t, 0 ≤ β t) {r c D K : ℝ} (hD : 0 ≤ D)
    (hK : ∀ s, r ≤ s → ∫ t in s..s + 1, β t ≤ K)
    (h : ∀ s, r ≤ s → ∀ l > 0, ∫ t in r..s, f t ≤ c + D * (l * β s + f s / l)) {s : ℝ}
    (hs : r ≤ s) : ∫ t in r..s, f t ≤ max (2 * c) (4 * D * (4 * D * K + 1)) := by
  by_contra! hG
  obtain ⟨hGc, hGm⟩ := max_lt_iff.1 hG
  set g : ℝ → ℝ := fun s => ∫ t in r..s, f t with hg
  set m := 4 * D * K + 1 with hm
  have hg' (t : ℝ) : HasDerivAt g (f t) t :=
    integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hmono : Monotone g := monotone_of_hasDerivAt_nonneg hg' hf0
  have hK0 : 0 ≤ K := (integral_nonneg (by linarith) fun t _ => hβ0 t).trans (hK s hs)
  have hm0 : 0 < m := by positivity
  have hg0 (t : ℝ) (ht : s ≤ t) : 0 < g t :=
    (by positivity : 0 ≤ 4 * D * m).trans_lt (hGm.trans_le (hmono ht))
  have hle (t : ℝ) (ht : t ∈ Icc s (s + 1)) :
      1 / 2 ≤ D / m * β t + D * m * (f t / g t ^ 2) := by
    have h2 := hg0 t ht.1
    have h1 : g t ≤ _ := h t (hs.trans ht.1) (g t / m) (by positivity)
    have h3 : 2 * c < g t := hGc.trans_le (hmono ht.1)
    have h4 : D / m * β t + D * m * (f t / g t ^ 2) =
        D * (g t / m * β t + f t / (g t / m)) / g t := by
      field_simp
    rw [h4, div_le_div_iff₀ two_pos h2]
    linarith
  have hcont : ContinuousOn (fun t => f t / g t ^ 2) (uIcc s (s + 1)) := by
    rw [uIcc_of_le (by linarith)]
    exact hf.continuousOn.div ((continuous_iff_continuousAt.2 fun t =>
      (hg' t).continuousAt).continuousOn.pow 2) fun t ht => (pow_pos (hg0 t ht.1) 2).ne'
  have h1 : ∫ t in s..s + 1, f t / g t ^ 2 = (g s)⁻¹ - (g (s + 1))⁻¹ := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun t => -(g t)⁻¹) (fun t ht => ?_)
      hcont.intervalIntegrable]
    · ring
    · rw [uIcc_of_le (by linarith)] at ht
      exact ((hg' t).inv (hg0 t ht.1).ne').neg.congr_deriv (by ring)
  have h2 := integral_mono_on (μ := volume) (by linarith : s ≤ s + 1) intervalIntegrable_const
    (((hβ.intervalIntegrable s (s + 1)).const_mul (D / m)).add
      (hcont.intervalIntegrable.const_mul (D * m))) hle
  rw [integral_add ((hβ.intervalIntegrable s (s + 1)).const_mul _)
    (hcont.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul, one_mul] at h2
  have h3 : D / m * ∫ t in s..s + 1, β t ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (hK s hs) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h4 : 0 < (g (s + 1))⁻¹ := inv_pos.2 (hg0 _ (by linarith))
  have h5 : D * m * (g s)⁻¹ < 1 / 4 := by
    rw [← div_eq_mul_inv, div_lt_div_iff₀ (hg0 s le_rfl) (by norm_num)]
    change 4 * D * m < g s at hGm
    linarith
  nlinarith [mul_nonneg (mul_nonneg hD hm0.le) h4.le]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [I.Boundaryless]

section Density

variable {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The curvature of a path of connections in the direction of the time. -/
theorem QuaternionBundle.IsConnectionPath.curvature_pathForm_zero
    {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a) (p : ℝ × N) (i : Fin 3) :
    F.cylinder.curvature (pathForm a) 0 i.succ p = pathVelocity a p.1 p.2 i := by
  have h1 := ha.isConnection_pathForm.curvature_cylinder_zero_eq p i
  have h2 : F.covForm (timeSlice (pathForm a) p.1) (fun y => pathForm a (p.1, y) 0) p.2 = 0 :=
    QuaternionBundle.covForm_eq_zero_of_notMem_tsupport _ (by
      have h : (fun y => pathForm a (p.1, y) 0) = 0 := rfl
      simp [h])
  rw [h1, h2, sub_zero]
  rfl

/-- The density of the energy of a connection which does not depend on the time is bounded, and that
of its charge vanishes. -/
theorem QuaternionBundle.IsConnection.exists_energyDensity_pathForm_le [CompactSpace N]
    (hB : F.IsConnection B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℝ × N, F.cylinder.chargeDensity (pathForm fun _ => B) p = 0 ∧
      √(F.cylinder.energyDensity (pathForm fun _ => B) p) ≤ K := by
  have h0 (p : ℝ × N) (i : Fin 3) : F.cylinder.curvature (pathForm fun _ => B) 0 i.succ p = 0 := by
    rw [hB.path.curvature_pathForm_zero]
    simp [pathVelocity]
  have h1 := (QuaternionBundle.continuous_energyDensity hB.path.isConnection_pathForm).comp
    (Continuous.prodMk_right (0 : ℝ))
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨√K, Real.sqrt_nonneg _, fun p => ⟨?_, Real.sqrt_le_sqrt ?_⟩⟩
  · simp [QuaternionBundle.chargeDensity, h0]
  · refine Eq.trans_le ?_ ((le_abs_self _).trans (hK p.2 (mem_univ _)))
    have h2 (p : ℝ × N) (i j : Fin 3) :
        F.cylinder.curvature (pathForm fun _ => B) i.succ j.succ p = F.curvature B i j p.2 :=
      F.curvature_cylinder_succ (hB.path.isConnection_pathForm.1.isDiffAt p) i j
    simp only [Function.comp_apply, QuaternionBundle.energyDensity, h0, h2]

end Density

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

section Flux

variable {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The density of the energy of a solution on a slice. -/
theorem SliceTerm.sqrt_energyDensity_le (hA : F.cylinder.IsConnection A) {p : ℝ × N}
    (h : ∀ i, F.cylinder.selfDualCurvature A i p + S.toFun (timeSlice A p.1) p.2 i = 0) :
    √(F.cylinder.energyDensity A p) ≤
      2 * √(∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2) + 2 * S.bound := by
  have h1 (i : Fin 3) : ‖F.cylinder.curvature A (i + 1).succ (i + 2).succ p‖ ^ 2 ≤
      2 * ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2 + 2 * ‖S.toFun (timeSlice A p.1) p.2 i‖ ^ 2 := by
    have h2 : F.cylinder.curvature A (i + 1).succ (i + 2).succ p =
        -S.toFun (timeSlice A p.1) p.2 i - F.cylinder.curvature A 0 i.succ p := by
      rw [← eq_neg_of_add_eq_zero_left (h i), QuaternionBundle.selfDualCurvature,
        PropertyP.selfDual, add_sub_cancel_left]
    have h3 := norm_sub_le (-S.toFun (timeSlice A p.1) p.2 i) (F.cylinder.curvature A 0 i.succ p)
    rw [← h2, norm_neg] at h3
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h3 2,
      sq_nonneg (‖S.toFun (timeSlice A p.1) p.2 i‖ - ‖F.cylinder.curvature A 0 i.succ p‖)]
  have h2 : ∑ i, ‖S.toFun (timeSlice A p.1) p.2 i‖ ^ 2 ≤ S.bound ^ 2 := by
    rw [← PiLp.norm_sq_eq_of_L2]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (enorm_le_coe.1 (S.enorm_le p.2 (hA.isConnectionPath_timeSlice.isConnection p.1))) 2
  have h3 : 0 ≤ ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2 := by positivity
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [QuaternionBundle.energyDensity, Finset.sum_add_distrib]
  nlinarith [Real.sq_sqrt h3, mul_nonneg (Real.sqrt_nonneg (∑ i : Fin 3,
    ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2)) S.bound.coe_nonneg, sq_nonneg (S.bound : ℝ)]

/-- **The flux of the transgression** between a solution and a connection which does not depend on
the time. -/
theorem SliceTerm.abs_integral_transgression_le [CompactSpace N] (hA : F.cylinder.IsConnection A)
    (hB : F.IsConnection B) {K C l t : ℝ} (hl : 0 < l)
    (hK : ∀ y, √(F.cylinder.energyDensity (pathForm fun _ => B) (t, y)) ≤ K)
    (hC : ∀ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ≤ C)
    (h : ∀ y i, F.cylinder.selfDualCurvature A i (t, y) + S.toFun (timeSlice A t) y i = 0) :
    |∫ y, F.cylinder.transgression (pathForm fun _ => B) A (t, y) 0 ∂T.volume| ≤
      T.volume.real univ * (3 * (C * (K + 2 * S.bound) + C ^ 3)) +
        3 * (l * ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume +
          (∫ y, ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 ∂T.volume) / l) := by
  have hB' := hB.path.isConnection_pathForm
  have hi {f : ℝ × N → ℝ} (hf : Continuous f) : Integrable (fun y => f (t, y)) T.volume :=
    (hf.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 : Integrable (fun y => l * ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2) T.volume :=
    (hi ((hA.1.sub hB'.1).continuous_norm.pow 2)).const_mul l
  have h2 : Integrable (fun y =>
      (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2) / l) T.volume :=
    (hi hA.continuous_sum_sq_curvature_zero).div_const l
  have key (y : N) : ‖F.cylinder.transgression (pathForm fun _ => B) A (t, y) 0‖ ≤
      3 * (C * (K + 2 * S.bound) + C ^ 3) +
        3 * (l * ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 +
          (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2) / l) := by
    refine (F.cylinder.abs_transgression_le _ A (t, y) 0).trans ?_
    have h3 := S.sqrt_energyDensity_le hA (h y)
    have h4 := hK y
    have h5 := hC y
    have h6 := norm_nonneg (A (t, y) - pathForm (fun _ => B) (t, y))
    set a := ‖A (t, y) - pathForm (fun _ => B) (t, y)‖
    have h7 : 0 ≤ ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2 := by positivity
    set φ := ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2
    have h8 : 2 * (a * √φ) ≤ l * a ^ 2 + φ / l := by
      rw [← sub_nonneg]
      have h9 : l * a ^ 2 + φ / l - 2 * (a * √φ) = (l * a - √φ) ^ 2 / l := by
        rw [sub_sq, Real.sq_sqrt h7]
        field_simp
        ring
      rw [h9]
      positivity
    have h9 : a * √(F.cylinder.energyDensity (pathForm fun _ => B) (t, y)) +
        a * √(F.cylinder.energyDensity A (t, y)) ≤ a * (K + 2 * S.bound) + 2 * (a * √φ) := by
      rw [← mul_add]
      refine (mul_le_mul_of_nonneg_left (add_le_add h4 h3) h6).trans_eq ?_
      ring
    have h10 : 0 ≤ K + 2 * S.bound := add_nonneg ((Real.sqrt_nonneg _).trans h4) (by positivity)
    linarith [mul_le_mul_of_nonneg_right h5 h10, pow_le_pow_left₀ h6 h5 3]
  have h3 : Integrable (fun y => 3 * (l * ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 +
      (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2) / l)) T.volume :=
    (h1.add h2).const_mul 3
  refine (norm_integral_le_of_norm_le (g := fun y => _ + _) ((integrable_const _).add h3)
    (.of_forall key)).trans_eq ?_
  rw [integral_add (integrable_const _) h3, integral_const, smul_eq_mul, integral_const_mul,
    integral_add h1 h2, integral_const_mul, integral_div]

end Flux

variable [T2Space N] [CompactSpace N]

open MetricBundle in
/-- **The derivative of the flux of a form through the slices of a cylinder.** -/
theorem hasDerivAt_integral_slice {n : ℕ} {T : MetricFrame I N n}
    {w : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => ℝ} (hw : (trivial T.cylinder ℝ).forms.IsSmooth w)
    (t : ℝ) : HasDerivAt (fun s => ∫ y, w (s, y) 0 ∂T.volume)
      (∫ y, (trivial T.cylinder ℝ).divergence w (t, y) ∂T.volume) t := by
  rw [← cylinder_trivial] at hw ⊢
  obtain ⟨h0, h1⟩ := isSmooth_forms_cylinder_iff.1 hw
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × N => w p 0) (univ ×ˢ univ) := by
    rw [cylinder_trivial] at h0
    exact (isSmooth_trivial.1 h0).contMDiffOn
  have h2 := ParametricManifoldIntegral.hasFDerivAt_integral (μ := T.volume) (w := fun _ => 1)
    isOpen_univ continuous_const hf (mem_univ t)
  have h3 := ParametricManifoldIntegral.fderiv_integral_apply (μ := T.volume) (w := fun _ => 1)
    isOpen_univ continuous_const hf (mem_univ t) 1
  simp only [one_smul, fderiv_apply_one_eq_deriv] at h2 h3
  refine h2.differentiableAt.hasDerivAt.congr_deriv (h3.trans ?_)
  obtain ⟨h4, h5⟩ := integral_divergence_trivial (h1.slice t) (.of_compactSpace _)
  have h6 : Integrable (fun y => deriv (fun s => w (s, y) 0) t) T.volume := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (.of_compactSpace _)
    have h := (ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ hf).continuousOn
    rw [univ_prod_univ, continuousOn_univ] at h
    exact (h.comp (Continuous.prodMk_right t)).clm_apply continuous_const
  simp only [divergence_cylinder (hw.isDiffAt _)]
  exact (add_zero _).symm.trans ((congrArg (_ + ·) h5.symm).trans (integral_add h6 h4).symm)

variable {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The energy of a solution** on a piece of the cylinder is bounded by the fluxes through the
slices at both ends. -/
theorem SliceTerm.IsSolutionOn.integral_sliceEnergy_le {a b : ℝ} (hA : S.IsSolutionOn (Icc a b) A)
    (hB : F.IsConnection B) (hab : a ≤ b) : ∫ t in a..b, F.sliceEnergy A t ≤
      |∫ y, F.cylinder.transgression (pathForm fun _ => B) A (a, y) 0 ∂T.volume| +
        |∫ y, F.cylinder.transgression (pathForm fun _ => B) A (b, y) 0 ∂T.volume| +
          2 * S.bound := by
  have hB' := hB.path.isConnection_pathForm
  obtain ⟨K, -, hK⟩ := hB.exists_energyDensity_pathForm_le
  have h1 (t : ℝ) := hasDerivAt_integral_slice
    (QuaternionBundle.isSmooth_transgression hB' hA.isConnection) t
  simp only [QuaternionBundle.divergence_transgression hB' hA.isConnection, (hK _).1, sub_zero]
    at h1
  have h2 : Continuous fun t => ∫ y, F.cylinder.chargeDensity A (t, y) ∂T.volume := by
    simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
      (f := fun t y => F.cylinder.chargeDensity A (t, y))
      (QuaternionBundle.continuous_chargeDensity hA.isConnection) isCompact_univ
  have h3 := S.integral_sum_sq_le hA.isConnection hab hA.selfDualCurvature_add
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (h2.intervalIntegrable a b)] at h3
  refine h3.trans (add_le_add_left ?_ _)
  exact (le_abs_self _).trans ((abs_sub _ _).trans_eq (add_comm _ _))

/-- On the half of the cylinder where `r ≤ ε * t` the solution `A` is within a bounded and
square-integrable form of the connection `B`, which does not depend on the time. -/
structure SliceTerm.HasLimit (S : SliceTerm F) (ε r : ℝ) (A : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop extends S.IsSolutionOn {t | r ≤ ε * t} A where
  mul_self : ε * ε = 1
  isConnection_limit : F.IsConnection B
  exists_norm_le : ∃ C, ∀ t y, r ≤ ε * t → ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ≤ C
  integrableOn : IntegrableOn
    (fun t => ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume) {t | r ≤ ε * t}

variable {ε r : ℝ}

omit [T2Space N] in
/-- The square of the distance of the slices from the limit is continuous. -/
theorem SliceTerm.HasLimit.continuous_integral (h : S.HasLimit ε r A B) :
    Continuous fun t => ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume := by
  have h1 : Continuous fun p => ‖A p - pathForm (fun _ => B) p‖ ^ 2 :=
    (h.isConnection.1.sub h.isConnection_limit.path.isConnection_pathForm.1).continuous_norm.pow 2
  simpa using continuous_parametric_integral_of_continuous (μ := T.volume)
    (f := fun t y => ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2) h1 isCompact_univ

/-- **Solutions near a limit have finite energy.** -/
theorem SliceTerm.HasLimit.integrableOn_sliceEnergy (h : S.HasLimit ε r A B) :
    IntegrableOn (F.sliceEnergy A) {t | r ≤ ε * t} := by
  have hA := h.toIsSolutionOn
  have hB := h.isConnection_limit
  have hε := h.mul_self
  obtain ⟨C, hC⟩ := h.exists_norm_le
  obtain ⟨K, -, hK⟩ := hB.exists_energyDensity_pathForm_le
  have hmp : MeasurePreserving fun t : ℝ => ε * t := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · simp only [one_mul]
      exact .id _
    · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
  have hem : MeasurableEmbedding fun t : ℝ => ε * t :=
    (Homeomorph.mulLeft₀ ε (left_ne_zero_of_mul_eq_one hε)).measurableEmbedding
  have hpre : (fun t : ℝ => ε * t) ⁻¹' {t | r ≤ ε * t} = Ici r := by
    ext t
    simp [← mul_assoc, hε]
  set Φ : ℝ → ℝ := fun t => ∫ y, F.cylinder.transgression (pathForm fun _ => B) A (t, y) 0 ∂T.volume
  set β : ℝ → ℝ := fun t => ∫ y, ‖A (t, y) - pathForm (fun _ => B) (t, y)‖ ^ 2 ∂T.volume
  have hβ : Continuous fun t => β (ε * t) :=
    h.continuous_integral.comp (continuous_const.mul continuous_id)
  have hβi := (hmp.integrableOn_comp_preimage (f := β) hem).2 h.integrableOn
  rw [hpre] at hβi
  have hf : Continuous fun t => F.sliceEnergy A (ε * t) :=
    hA.isConnection.continuous_sliceEnergy.comp (continuous_const.mul continuous_id)
  have key (s : ℝ) (hs : r ≤ s) : ∫ t in r..s, F.sliceEnergy A (ε * t) ≤
      |Φ (ε * r)| + |Φ (ε * s)| + 2 * S.bound := by
    rcases mul_self_eq_one_iff.1 hε with rfl | rfl
    · simp only [one_mul]
      exact (hA.mono fun t ht => by simpa using ht.1).integral_sliceEnergy_le hB hs
    · simp only [neg_one_mul, intervalIntegral.integral_comp_neg]
      refine ((hA.mono fun t ht => ?_).integral_sliceEnergy_le hB (neg_le_neg hs)).trans_eq ?_
      · simpa using le_neg.1 ht.2
      · rw [add_comm |_| |_|]
  obtain ⟨G, hG⟩ : ∃ G, ∀ s, r ≤ s → ∫ t in r..s, F.sliceEnergy A (ε * t) ≤ G := by
    refine ⟨_, fun s hs => integral_le_of_forall_le hf hβ (fun t => F.sliceEnergy_nonneg A _)
      (fun t => integral_nonneg fun _ => sq_nonneg _)
      (c := |Φ (ε * r)| + 2 * S.bound + T.volume.real univ * (3 * (C * (K + 2 * S.bound) + C ^ 3)))
      (D := 3) (K := ∫ t in Ici r, β (ε * t)) (by norm_num) (fun s hs => ?_) (fun s hs l hl => ?_)
        hs⟩
    · rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hβi (.of_forall fun t => integral_nonneg fun _ => sq_nonneg _)
        (.of_forall fun t ht => hs.trans ht.1.le)
    · have h3 : r ≤ ε * (ε * s) := by rwa [← mul_assoc, hε, one_mul]
      have h4 := S.abs_integral_transgression_le hA.isConnection hB hl (fun y => (hK (ε * s, y)).2)
        (fun y => hC _ y h3) (hA.selfDualCurvature_add _ h3)
      have h5 := key s hs
      change |Φ (ε * s)| ≤ _ + 3 * (l * β (ε * s) + F.sliceEnergy A (ε * s) / l) at h4
      linarith
  have h3 : IntegrableOn (fun t => F.sliceEnergy A (ε * t)) (Ici r) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded G r (l := atTop) (b := id)
      (fun s => (hf.integrableOn_Icc (a := r) (b := s)).mono_set Ioc_subset_Icc_self) tendsto_id ?_
    filter_upwards [eventually_ge_atTop r] with s hs
    simpa only [Real.norm_of_nonneg (F.sliceEnergy_nonneg A _), id_eq] using hG s hs
  rw [← hpre] at h3
  exact (hmp.integrableOn_comp_preimage (f := F.sliceEnergy A) hem).1 h3

/-- The energy as an integral over one half of the cylinder. -/
theorem QuaternionBundle.IsConnection.lintegral_lt_top (hA : F.cylinder.IsConnection A) {s : Set ℝ}
    (h : IntegrableOn (F.sliceEnergy A) s) : ∫⁻ p in s ×ˢ univ,
      ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2)
        ∂T.cylinder.volume < ⊤ := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  rw [MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
  have h1 := hA.continuous_sum_sq_curvature_zero
  refine ((integrable_prod_iff h1.aestronglyMeasurable).2 ⟨.of_forall fun t =>
    (h1.comp (Continuous.prodMk_right t)).integrable_of_hasCompactSupport (.of_compactSpace _),
    h.congr (.of_forall fun t => ?_)⟩).lintegral_lt_top
  refine integral_congr_ae (.of_forall fun y => (Real.norm_of_nonneg ?_).symm)
  positivity

end FurtherProofs.InstantonKnot
