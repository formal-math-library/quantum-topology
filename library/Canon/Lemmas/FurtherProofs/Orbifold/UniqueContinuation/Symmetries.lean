/-
Parallel sections on the slices of a solution of the equation of anti-self-duality, over an
orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSeries
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Path
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TemporalGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Curl
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GapTransform

/-!
# Symmetries of the slices of a solution over orbifolds

Let `A` be a solution of the perturbed equation of anti-self-duality on a cylinder, and let a
section over one slice be parallel for the restriction of `A`.  In the temporal gauge it stays
parallel on all other slices, by unique continuation for the path of its covariant derivatives.  So
if one slice is irreducible, all are.  Of the perturbation this uses only that the symmetries of a
connection are symmetries of its term.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasSymmetries F A q C`: infinitesimal gauge
  transformations change the form `q` at most by `C` times the change of the connection `A`.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.hasSymmetries_tsum`: the terms of perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.hasDerivAt_timeSlice`: solutions on the
  cylinder as paths of connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.exists_covForm_eq_zero`: parallel
  sections on a slice of a solution on the cylinder.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSolution.exists_covForm_timeSlice`: the same on
  a neck or an end.
-/

open Set Filter Manifold MeasureTheory WithLp
open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (eq_zero_of_norm_add_le hasDerivAt_inner_symmetric timeSlice)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless]

section Symmetries

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A q : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {C : ℝ≥0} {u φ : N → ℍ[ℝ]}

omit [I.Boundaryless] in
/-- The bracket of a form with a section. -/
private theorem isSmooth_lie_form (hq : F.forms.IsSmooth q) (hφ : F.IsSmooth φ) :
    F.forms.IsSmooth fun x => toLp 2 fun i => ⁅q x i, φ x⁆ := by
  convert (F.isParallelPairing_lie.forms.flip.isSmooth hq hφ).neg using 1
  funext x
  ext i : 1
  exact (neg_sub _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

variable (F) in
/-- Infinitesimal gauge transformations change the one-form `q` at most by `C` times the change of
the connection `A`. -/
def HasSymmetries (A q : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (C : ℝ≥0) : Prop :=
  ∀ φ : N → ℍ[ℝ], F.IsTest φ → eLpNorm (fun x => toLp 2 fun i => ⁅q x i, φ x⁆) 2 T.volume ≤
    C * eLpNorm (F.covForm A φ) 2 T.volume

/-- **Symmetries at a gauge transform.** -/
theorem HasSymmetries.gaugeTransform (h : F.HasSymmetries A q C) (hu : u ∈ F.gaugeGroup) :
    F.HasSymmetries (F.gaugeTransform u A)
      (fun x => toLp 2 fun i => (u x)⁻¹ * q x i * u x) C := fun φ hφ => by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hψ := hφ.conj (inv_mem_gaugeGroup hu)
  set ψ : N → ℍ[ℝ] := fun x => ((u x)⁻¹)⁻¹ * φ x * (u x)⁻¹ with hψ'
  have h1 (x : N) : φ x = (u x)⁻¹ * ψ x * u x := by
    simp only [hψ', inv_inv, mul_assoc, inv_mul_cancel₀ (h0 x), mul_one,
      inv_mul_cancel_left₀ (h0 x)]
  have h2 (x : N) : ‖F.covForm (F.gaugeTransform u A) φ x‖ = ‖F.covForm A ψ x‖ := by
    rw [funext h1, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp only [covForm_gaugeTransform (hu.1.isSmoothAt x) (h0 x) (hψ.isSmooth.isDiffAt x), norm_mul,
      norm_inv, hu.2, inv_one, one_mul, mul_one]
  have h3 (x : N) (p : ℍ[ℝ]) : ‖⁅(u x)⁻¹ * p * u x, φ x⁆‖ = ‖⁅p, ψ x⁆‖ := by
    have h4 : ⁅(u x)⁻¹ * p * u x, φ x⁆ = (u x)⁻¹ * ⁅p, ψ x⁆ * u x := by
      rw [h1]
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, mul_inv_cancel_left₀ (h0 x)]
    rw [h4, norm_mul, norm_mul, norm_inv, hu.2, inv_one, one_mul, mul_one]
  rw [eLpNorm_congr_norm_ae (ae_of_all _ h2)]
  refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (h ψ hψ)
  simp only [PiLp.norm_eq_of_L2, h3]

end Symmetries

variable {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The bracket of one-forms with a quaternion. -/
private def lieForm (p : ℍ[ℝ]) :
    (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => toLp 2 fun i => ⁅a i, p⁆
      map_add' := fun a b => PiLp.ext fun i => by simp [Ring.lie_def, add_mul, mul_add]; abel
      map_smul' := fun c a => PiLp.ext fun i => by simp [Ring.lie_def, smul_sub] }

/-- **The terms of perturbations have the symmetries of the connection.** -/
theorem hasSymmetries_tsum [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
    {ι : Type*} [Countable ι] (S : ι → SliceTerm F) {c : ι → ℝ}
    (hc : Summable fun m => ‖c m‖₊ * (S m).majorant.bound)
    {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) :
    F.HasSymmetries A (fun x => ∑' m, c m • (S m).toFun A x)
      (∑' m, ‖c m‖₊ * (S m).majorant.bound) := fun φ hφ => by
  set q : ι → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := fun m x => lieForm (φ x) ((S m).toFun A x)
  have h1 (x : N) : ‖lieForm (φ x) (∑' m, c m • (S m).toFun A x)‖ₑ ≤ ∑' m, ‖(c m • q m) x‖ₑ := by
    by_cases h : Summable fun m => c m • (S m).toFun A x
    · rw [(lieForm (φ x)).map_tsum h]
      simp only [map_smul]
      exact enorm_tsum_le_tsum_enorm
    · rw [tsum_eq_zero_of_not_summable h, map_zero, enorm_zero]
      exact zero_le
  have h2 (m : ι) : Measurable fun x => ‖(c m • q m) x‖ₑ := by
    have h := ((isSmooth_lie_form ((S m).isConnection hA).1
      hφ.isSmooth).const_smul (c m)).continuous_norm.measurable.ennreal_ofReal
    simp only [ofReal_norm] at h
    exact h
  have h3 : Measurable fun y => ‖F.covForm A φ y‖ₑ := by
    simpa only [ofReal_norm] using
      (hA.covForm hφ.isSmooth hφ.re_eq_zero).1.continuous_norm.measurable.ennreal_ofReal
  refine (eLpNorm_mono_enorm h1).trans ((PropertyP.eLpNorm_tsum_le h2 one_le_two).trans ?_)
  rw [ENNReal.coe_tsum hc, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [eLpNorm_enorm, eLpNorm_const_smul, ENNReal.coe_mul, mul_assoc]
  refine mul_le_mul' le_rfl ((eLpNorm_mono_enorm fun x => ?_).trans
    (((S m).majorant.eLpNorm_le h3 one_le_two).trans_eq (by rw [eLpNorm_enorm])))
  have h4 := (S m).enorm_mul_sub_le x hA hA hφ.isSmooth
  simp only [add_sub_assoc] at h4
  rw [← enorm_neg]
  exact le_of_eq_of_le (congrArg _ (PiLp.ext fun i => neg_sub _ _)) h4

/-- The bracket of two one-forms in dimension three, as a one-form. -/
def formBracket (a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  toLp 2 fun i => ⁅a (i + 1), b (i + 2)⁆ - ⁅a (i + 2), b (i + 1)⁆

theorem norm_formBracket_le (a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    ‖formBracket a b‖ ≤ 7 * (‖a‖ * ‖b‖) := by
  have h (i j : Fin 3) : ‖⁅a i, b j⁆‖ ≤ 2 * (‖a‖ * ‖b‖) :=
    (PropertyP.Local.norm_lie_le _ _).trans (by gcongr <;> exact PiLp.norm_apply_le _ _)
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _))) 2).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (‖a‖ * ‖b‖)]

variable {A q : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {φ : N → ℍ[ℝ]} {O : Set ℝ}

omit [I.Boundaryless] in
/-- The derivative of the covariant derivatives of a section for a path of connections. -/
private theorem hasDerivAt_covForm {v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {x : N} {t : ℝ}
    (h : HasDerivAt (fun s => A s x) v t) :
    HasDerivAt (fun s => F.covForm (A s) φ x) (toLp 2 fun i => ⁅v i, φ x⁆) t :=
  ((lieForm (φ x)).hasFDerivAt.comp_hasDerivAt t h).const_add (F.gradient φ x)

/-- The covariant derivatives of a section for a path of connections are a smooth path. -/
private theorem IsConnectionPath.isSmooth_covForm (hA : F.IsConnectionPath A) (hφ : F.IsTest φ) :
    F.forms.cylinder.IsSmooth fun p => F.covForm (A p.1) φ p.2 := by
  have h1 : F.cylinder.IsConnection fun p => toLp 2 (Fin.cons 0 (A p.1 p.2)) :=
    ⟨MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero, hA.isSmooth⟩,
      fun p => Fin.cases rfl (hA.re_eq_zero p.1 p.2)⟩
  have h2 := (MetricBundle.isSmooth_forms_cylinder_iff.1 (h1.covForm hφ.isSmooth.comp_snd
    fun p => hφ.re_eq_zero p.2).1).2
  convert h2 using 2 with p
  ext i : 1
  exact congrArg (· + _)
    (MetricBundle.cylinder_deriv_succ (hφ.isSmooth.comp_snd.isDiffAt p) i).symm

variable [T2Space N] [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N]

omit [I.Boundaryless] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] in
/-- A path of connections is bounded near each time. -/
theorem IsConnectionPath.exists_eventually_norm_le (hA : F.IsConnectionPath A) (t : ℝ) :
    ∃ K : ℝ≥0, ∀ᶠ r in 𝓝 t, ∀ y, ‖A r y‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_range (hA.isConnection t).1.continuous_norm).bddAbove
  refine ⟨(1 + K).toNNReal, (hA.isSmooth.eventually_norm_sub_le t one_pos).mono fun r hr y => ?_⟩
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add (hr y) (hK ⟨y, rfl⟩))).trans
    (Real.le_coe_toNNReal _)

/-- Parallel sections stay parallel along a path of connections which solves the equation. -/
private theorem covForm_eq_zero_of_path (hA : F.IsConnectionPath A) (hO : IsOpen O)
    (hO' : O.OrdConnected) (hd : ∀ t ∈ O, ∀ x, HasDerivAt (fun s => A s x)
      (-toLp 2 fun i => F.curvature (A t) (i + 1) (i + 2) x + q t x i) t)
    (hq : ∀ t ∈ O, ∃ C, ∀ᶠ r in 𝓝 t, F.HasSymmetries (A r) (q r) C) (hφ : F.IsTest φ) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ O) (h0 : F.covForm (A t₀) φ = 0) (ht : t ∈ O) : F.covForm (A t) φ = 0 := by
  have hb := hA.isSmooth_covForm hφ
  have h1 (t : ℝ) := hb.hasDerivAt_path t
  have h2 (t : ℝ) : ContinuousAt (fun s => F.curlOperator (hb.path s)) t := by
    convert ((MetricBundle.isSmooth_curl_slice hb).hasDerivAt_path t).continuousAt using 2 with s
    exact DFunLike.ext _ _ fun x => F.curlOperator_apply _ x
  have h3 := eq_zero_of_norm_add_le hO' (u := hb.path)
    (u' := fun t => hb.cylinder_deriv_zero.path t) (w := fun t => F.curlOperator (hb.path t))
    (fun t _ => (h1 t).norm_sq)
    (fun t _ => hasDerivAt_inner_symmetric F.isSymmetric_curlOperator (h1 t) (h2 t))
    (fun t ht => ?_) ht₀ (DFunLike.ext _ _ fun x => congrFun h0 x) ht
  · exact funext fun x => congrArg (fun v : SmoothSection F.forms => v x) h3
  obtain ⟨C, hC⟩ := hq t ht
  obtain ⟨K, hK⟩ := hA.exists_eventually_norm_le t
  refine ⟨(C + 7 * K : ℝ≥0), ?_⟩
  filter_upwards [hC, hK, hO.mem_nhds ht] with r hC hK hr
  set v : SmoothSection F.forms := hb.cylinder_deriv_zero.path r + F.curlOperator (hb.path r)
  have h4 : (v : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) = -(fun y => toLp 2 fun i => ⁅q r y i, φ y⁆) -
      fun y => formBracket (A r y) (F.covForm (A r) φ y) := by
    funext y
    ext i : 1
    have h5 := (MetricBundle.hasDerivAt_cylinder (hb.isDiffAt (r, y))).unique
      (hasDerivAt_covForm (hd r hr y))
    have h6 := covExtDeriv_covForm ((hA.isConnection r).1.isDiffAt y) (hφ.isSmooth.isSmoothAt y)
      (i + 1) (i + 2)
    have h7 : v y i = F.forms.cylinder.deriv 0 (fun p => F.covForm (A p.1) φ p.2) (r, y) i +
        F.extDeriv (F.covForm (A r) φ) (i + 1) (i + 2) y :=
      congrArg (_ + ·) (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
        (F.curlOperator_apply (hb.path r) y))
    rw [covExtDeriv, add_sub_assoc] at h6
    rw [h7, h5, eq_sub_of_add_eq h6]
    show ⁅-(F.curvature (A r) (i + 1) (i + 2) y + q r y i), φ y⁆ + _ = -⁅q r y i, φ y⁆ -
      (⁅A r y (i + 1), F.covForm (A r) φ y (i + 2)⁆ - ⁅A r y (i + 2), F.covForm (A r) φ y (i + 1)⁆)
    simp only [Ring.lie_def, neg_mul, mul_neg, add_mul, mul_add]
    abel
  have h5 : eLpNorm v 2 T.volume ≤ (C + 7 * K : ℝ≥0) * eLpNorm (hb.path r) 2 T.volume := by
    have h6 : Continuous fun p : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) × PiLp 2 fun _ : Fin 3 => ℍ[ℝ] =>
        formBracket p.1 p.2 := by
      simp only [formBracket, Ring.lie_def]
      fun_prop
    have h7 := h6.comp_stronglyMeasurable
      ((hA.isConnection r).1.stronglyMeasurable.prodMk (hb.slice r).stronglyMeasurable)
    have h8 := v.isSmooth.stronglyMeasurable.add h7
    rw [h4, sub_add_cancel] at h8
    rw [h4, ENNReal.coe_add, add_mul]
    refine (eLpNorm_sub_le h8.aestronglyMeasurable h7.aestronglyMeasurable one_le_two).trans
      (add_le_add ((eLpNorm_neg _ _ _).trans_le (hC φ hφ)) ?_)
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun y => ?_) 2
    refine NNReal.coe_le_coe.1 ((norm_formBracket_le _ _).trans ?_)
    push_cast
    rw [mul_assoc]
    gcongr
    exacts [hK y, le_rfl]
  rw [SmoothSection.eLpNorm_eq, SmoothSection.eLpNorm_eq] at h5
  have h6 := ENNReal.toReal_mono (by finiteness) h5
  rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h6

omit [T2Space N] [CompactSpace N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] in
/-- **Solutions on the cylinder** without component in the direction of the time move by their
curvature and by the term of the equation. -/
theorem IsConnection.hasDerivAt_timeSlice {B : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hB : F.cylinder.IsConnection B) (h0 : ∀ p, B p 0 = 0) {t : ℝ} {y : N}
    {v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ i, F.cylinder.selfDualCurvature B i (t, y) + v i = 0) :
    HasDerivAt (fun s => timeSlice B s y)
      (-toLp 2 fun i => F.curvature (timeSlice B t) (i + 1) (i + 2) y + v i) t := by
  have h1 := MetricBundle.hasDerivAt_cylinder
    (hB.isConnectionPath_timeSlice.isSmooth.isDiffAt (t, y))
  refine h1.congr_deriv (PiLp.ext fun i => ?_)
  have h2 := hB.curvature_cylinder_zero_eq (t, y) i
  have h3 : F.covForm (timeSlice B t) (fun y => B (t, y) 0) y = 0 := by
    rw [show (fun y => B (t, y) 0) = 0 from funext fun y => h0 (t, y)]
    exact covForm_eq_zero_of_notMem_tsupport _ (by simp)
  have h4 := h i
  rw [h1.deriv, h3, sub_zero] at h2
  rw [selfDualCurvature, PropertyP.selfDual, h2, curvature_cylinder_succ (hB.1.isDiffAt _)] at h4
  exact eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans h4)

/-- **Parallel sections on one slice of a solution** are slices of parallel sections. -/
theorem IsConnection.exists_covForm_eq_zero {B : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hB : F.cylinder.IsConnection B) (hO : IsOpen O) (hO' : O.OrdConnected)
    (hq : ∀ t ∈ O, ∃ C, ∀ᶠ r in 𝓝 t, F.HasSymmetries (timeSlice B r) (q r) C)
    (h : ∀ t ∈ O, ∀ x i, F.cylinder.selfDualCurvature B i (t, x) + q t x i = 0) {t₀ : ℝ}
    (ht₀ : t₀ ∈ O) (hφ : F.IsTest φ) (h0 : F.covForm (timeSlice B t₀) φ = 0) :
    ∃ ψ : ℝ × N → ℍ[ℝ], F.cylinder.IsSmooth ψ ∧ (∀ p, (ψ p).re = 0) ∧ (∀ p, ‖ψ p‖ = ‖φ p.2‖) ∧
      ∀ p : ℝ × N, p.1 ∈ O → F.cylinder.covForm B ψ p = 0 := by
  obtain ⟨u, hu, -, hu0⟩ := F.exists_temporalGauge hB
  have hus (t : ℝ) : (fun y => u (t, y)) ∈ F.gaugeGroup := ⟨hu.1.slice t, fun y => hu.2 (t, y)⟩
  have hv := inv_mem_gaugeGroup hu
  have hB0 : F.cylinder.gaugeTransform (fun y => (u y)⁻¹) (F.cylinder.gaugeTransform u B) = B := by
    rw [← gaugeTransform_mul hu hv, show u * (fun y => (u y)⁻¹) = 1 from funext fun y =>
      mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu y), gaugeTransform_one]
  set B' := F.cylinder.gaugeTransform u B
  have hB' : F.cylinder.IsConnection B' := hB.gaugeTransform hu
  have h1 (t : ℝ) : timeSlice B' t = F.gaugeTransform (fun y => u (t, y)) (timeSlice B t) :=
    funext fun y => PiLp.ext fun i =>
      congrArg (fun v => (u (t, y))⁻¹ * B (t, y) i.succ * u (t, y) + (u (t, y))⁻¹ * v)
        (MetricBundle.cylinder_deriv_succ (hu.1.isDiffAt (t, y)) i)
  have hφ' := hφ.conj (hus t₀)
  have h2 {t : ℝ} (ht : t ∈ O) := covForm_eq_zero_of_path
    (q := fun t y => toLp 2 fun i => (u (t, y))⁻¹ * q t y i * u (t, y))
    hB'.isConnectionPath_timeSlice hO hO' (fun t ht y => ?_) (fun t ht => ?_) hφ' ht₀ ?_ ht
  · set φ' : N → ℍ[ℝ] := fun y => (u (t₀, y))⁻¹ * φ y * u (t₀, y)
    have hΦ : F.cylinder.IsSmooth fun p => φ' p.2 := hφ'.isSmooth.comp_snd
    refine ⟨fun p => ((u p)⁻¹)⁻¹ * φ' p.2 * (u p)⁻¹,
      isSmooth_mul (isSmooth_mul (inv_mem_gaugeGroup hv).1 hΦ) hv.1, fun p => ?_, fun p => ?_,
      fun p hp => PiLp.ext fun i => ?_⟩
    · have h3 (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
        simp only [Quaternion.re_mul]
        ring
      rw [h3, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hv p), hφ'.re_eq_zero]
    · simp only [φ', norm_mul, norm_inv, hu.2, inv_one, one_mul, mul_one]
    · have h3 := covForm_gaugeTransform (A := B') (hv.1.isSmoothAt p)
        (ne_zero_of_mem_gaugeGroup hv p) (hΦ.isDiffAt p) i
      have h4 : F.cylinder.covForm B' (fun p => φ' p.2) p i = 0 := by
        rw [covForm_apply]
        refine Fin.cases ?_ (fun i => ?_) i
        · rw [hu0 p, Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero]
          exact (MetricBundle.cylinder_deriv_zero (hΦ.isDiffAt p)).trans (deriv_const p.1 (φ' p.2))
        · exact (congrArg (· + _) (MetricBundle.cylinder_deriv_succ (hΦ.isDiffAt p) i)).trans
            (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (congrFun (h2 hp) p.2))
      rw [hB0, h4] at h3
      simpa using h3
  · refine hB'.hasDerivAt_timeSlice hu0 fun i => ?_
    have h3 := selfDualCurvature_gaugeTransform (hB.1.isDiffAt (t, y)) (hu.1.isSmoothAt (t, y))
      (ne_zero_of_mem_gaugeGroup hu (t, y)) i
    rw [h3, eq_neg_of_add_eq_zero_left (h t ht y i), mul_neg, neg_mul]
    exact neg_add_cancel _
  · obtain ⟨C, hC⟩ := hq t ht
    exact ⟨C, hC.mono fun r hr => h1 r ▸ hr.gaugeTransform (hus r)⟩
  · refine funext fun y => PiLp.ext fun i => ?_
    rw [h1, covForm_gaugeTransform ((hus t₀).1.isSmoothAt y)
      (ne_zero_of_mem_gaugeGroup (hus t₀) y) (hφ.isSmooth.isDiffAt y), h0]
    simp

/-- **Parallel sections on one slice of a solution** come with parallel sections on all slices. -/
theorem IsConnection.exists_covForm_timeSlice {B : ℝ × N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hB : F.cylinder.IsConnection B) (hO : IsOpen O) (hO' : O.OrdConnected)
    (hq : ∀ t ∈ O, ∃ C, ∀ᶠ r in 𝓝 t, F.HasSymmetries (timeSlice B r) (q r) C)
    (h : ∀ t ∈ O, ∀ x i, F.cylinder.selfDualCurvature B i (t, x) + q t x i = 0) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ O) (ht : t ∈ O) (hφ : F.IsTest φ) (h0 : F.covForm (timeSlice B t₀) φ = 0) :
    ∃ ψ, F.IsTest ψ ∧ (∀ y, ‖ψ y‖ = ‖φ y‖) ∧ F.covForm (timeSlice B t) ψ = 0 := by
  obtain ⟨ψ, hψ, hψ', hψφ, hψ0⟩ := hB.exists_covForm_eq_zero hO hO' hq h ht₀ hφ h0
  refine ⟨fun y => ψ (t, y), ⟨hψ.slice t, .of_compactSpace _, fun y => hψ' (t, y)⟩,
    fun y => hψφ (t, y), funext fun y => PiLp.ext fun i => ?_⟩
  rw [covForm_apply, ← MetricBundle.cylinder_deriv_succ (hψ.isDiffAt (t, y))]
  exact congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a i.succ) (hψ0 (t, y) ht)

/-- Two points of an open interval lie in a smaller compact one. -/
private theorem exists_Icc_subset (hO : IsOpen O) (hO' : O.OrdConnected) {s t : ℝ} (hs : s ∈ O)
    (ht : t ∈ O) : ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Icc a b ⊆ O := by
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hO _ (min_rec' (· ∈ O) hs ht)
  obtain ⟨δ, hδ, hδt⟩ := Metric.isOpen_iff.1 hO _ (max_rec' (· ∈ O) hs ht)
  refine ⟨min s t - ε / 2, max s t + δ / 2, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hO'.out (hεs ?_) (hδt ?_)⟩
  · linarith [min_le_left s t]
  · linarith [le_max_left s t]
  · linarith [min_le_right s t]
  · linarith [le_max_right s t]
  · simp [abs_of_pos hε, hε]
  · simp [abs_of_pos hδ, hδ]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I' M] [I'.Boundaryless]
  {T' : MetricFrame I' M 4} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : (M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) → M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
  {B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {O' : Set ℝ}

/-- **Parallel sections on one slice of a solution on a neck or an end** come with parallel sections
on all slices. -/
theorem IsSolution.exists_covForm_timeSlice (hB : F'.IsSolution P B)
    (hj : F.toMetricBundle.cylinder.IsIdentification F'.toMetricBundle j)
    (hj' : j.source = O' ×ˢ univ) (hO : IsOpen O) (hO' : O.OrdConnected) (hOO' : O ⊆ O')
    (hq : ∀ t ∈ O, ∃ C, ∀ᶠ r in 𝓝 t, F.HasSymmetries (timeSlice (B ∘ j) r) (q r) C)
    (hP : ∀ t ∈ O, ∀ y, ∀ i : Fin 3, P B (j (t, y)) i.succ = q t y i) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ O) (ht : t ∈ O) (hφ : F.IsTest φ) (h0 : F.covForm (timeSlice (B ∘ j) t₀) φ = 0) :
    ∃ ψ, F.IsTest ψ ∧ (∀ y, ‖ψ y‖ = ‖φ y‖) ∧ F.covForm (timeSlice (B ∘ j) t) ψ = 0 := by
  obtain ⟨a, b, ht₀', ht', hab⟩ := exists_Icc_subset hO hO' ht₀ ht
  obtain ⟨D, hD, hDB⟩ := exists_isConnection_cylinder hj hj' hB.isConnection isClosed_Icc
    (hab.trans hOO')
  have h1 (r : ℝ) (hr : r ∈ Ioo a b) : timeSlice D r = timeSlice (B ∘ j) r := funext fun y => by
    rw [timeSlice, (hDB (r, y) (Ioo_subset_Icc_self hr)).eq_of_nhds, timeSlice]
  rw [← h1 t ht']
  refine hD.exists_covForm_timeSlice (q := q) isOpen_Ioo ordConnected_Ioo (fun s hs => ?_)
    (fun s hs y i => ?_) ht₀' ht' hφ (h1 t₀ ht₀' ▸ h0)
  · refine (hq s (hab (Ioo_subset_Icc_self hs))).imp fun C hC => ?_
    filter_upwards [hC, isOpen_Ioo.mem_nhds hs] with r hr hr'
    rwa [h1 r hr']
  · have hs' := hab (Ioo_subset_Icc_self hs)
    have h2 : F.cylinder.selfDualCurvature D i (s, y) = F'.selfDualCurvature B i (j (s, y)) := by
      rw [← selfDualCurvature_comp (F' := F.cylinder) hj (hj' ▸ ⟨hOO' hs', mem_univ _⟩)
        (hB.isConnection.1.isDiffAt _)]
      simp only [selfDualCurvature, curvature_congr (hDB (s, y) (Ioo_subset_Icc_self hs))]
    rw [h2, ← hB.selfDualCurvature_add i (j (s, y)), hP s hs' y]

end FurtherProofs.Orbifold.QuaternionBundle
