/-
Anti-self-dual connections near the wall, up to translations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FamilyMinimiser
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorusCloseness
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmoothZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique

/-!
# Anti-self-dual connections near the wall, up to translations

Over the product of a sphere and a torus whose areas are almost equal, each anti-self-dual
connection is close to a reducible one.  Among its translates along the torus there is one nearest
to the reducible connection of the slice; it is orthogonal to the harmonic forms.

## Main results

* `FurtherProofs.InstantonKnot.exists_isWallZero_of_isSolution`: each anti-self-dual connection
  is equivalent to a translate of a small solution in the slice.
* `FurtherProofs.InstantonKnot.isGaugeEquivalent_wallTranslate_add_zsmul`: the periods of the
  translates.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Metric Real Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

variable {r : ℝ} {τ : EuclideanSpace ℝ (Fin 2)}
  {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}

/-- The translates by integral multiples of the periods. -/
theorem isGaugeEquivalent_wallTranslate_add_zsmul (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace} (i : Fin 2) (n : ℤ) :
    (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ A)
      (wallTranslate r (τ + n • EuclideanSpace.single i 2) A) := by
  have h (τ : EuclideanSpace ℝ (Fin 2)) : (wallLine r).toQuaternionBundle.IsGaugeEquivalent
      (wallTranslate r τ A) (wallTranslate r (τ + EuclideanSpace.single i 2) A) := by
    fin_cases i
    · obtain ⟨h1, h2⟩ := wallTranslate_add_single_zero r τ A
      exact ⟨_, h1, h2.symm⟩
    · obtain ⟨h1, h2⟩ := wallTranslate_add_single_one r τ A
      exact ⟨_, h1, h2.symm⟩
  induction n with
  | zero => simpa using .refl _
  | succ n ih =>
    refine ih.trans ?_
    rw [add_smul, one_smul, ← add_assoc]
    exact h _
  | pred n ih =>
    refine ih.trans (.symm ?_)
    have h1 := h (τ + (-(n : ℤ) - 1) • EuclideanSpace.single i 2)
    have h2 : τ + (-(n : ℤ) - 1) • EuclideanSpace.single i (2 : ℝ) + EuclideanSpace.single i 2 =
        τ + -(n : ℤ) • EuclideanSpace.single i 2 := by module
    rwa [h2] at h1

/-- Each translate is equivalent to one by a bounded vector. -/
private theorem exists_norm_le (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace) :
    ∃ σ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3,
      (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r σ A)
        (wallTranslate r τ A) := by
  have h (t : ℝ) : t + -⌊t / 2⌋ * 2 ∈ Ico (0 : ℝ) 2 := by
    have h1 := Int.floor_le (t / 2)
    have h2 := Int.lt_floor_add_one (t / 2)
    constructor <;> linarith
  refine ⟨τ + -⌊τ 0 / 2⌋ • EuclideanSpace.single 0 2 + -⌊τ 1 / 2⌋ • EuclideanSpace.single 1 2,
    mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ (by norm_num)).2,
    ((isGaugeEquivalent_wallTranslate_add_zsmul r τ 0 _).trans
      (isGaugeEquivalent_wallTranslate_add_zsmul r _ 1 _)).symm⟩
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := h (τ 0)
  have h1 := h (τ 1)
  simp
  nlinarith [h0.1, h0.2, h1.1, h1.2]

/-- The norms of bounded forms. -/
private theorem eLpNorm_le_of_norm_le {r : ℝ} (hr : 0 ≤ r)
    {a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace} {ε : ℝ≥0}
    (ha : ∀ x, ‖a x‖ ≤ ε) {p : ℝ≥0∞} (hp : p.toReal⁻¹ ≤ 1) :
    eLpNorm a p (wallMetric r).volume ≤ 10 * ε := by
  have h0 : (wallMetric r).volume univ ≤ 10 := by
    have h1 : π / exp r ≤ π := div_le_self pi_pos.le (one_le_exp hr)
    have h2 : (wallMetric r).volume.real univ ≤ 10 := by
      rw [volume_wallMetric]
      have := pi_lt_d2
      have h3 : 0 ≤ π / exp r := by positivity
      nlinarith
    exact (ENNReal.ofReal_le_ofReal h2).trans' (by rw [ofReal_measureReal]) |>.trans_eq (by simp)
  refine (eLpNorm_le_of_ae_bound (.of_forall ha)).trans ?_
  rw [ENNReal.ofReal_coe_nnreal]
  gcongr
  calc (wallMetric r).volume univ ^ p.toReal⁻¹ ≤ (10 : ℝ≥0∞) ^ p.toReal⁻¹ := by gcongr
    _ ≤ (10 : ℝ≥0∞) ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hp
    _ = 10 := ENNReal.rpow_one _

/-- The translates depend continuously on the vector. -/
private theorem tendstoUniformly_wallTranslate (hA : (wallLine r).toQuaternionBundle.IsConnection A)
    {a : ℕ → EuclideanSpace ℝ (Fin 2)} {a₀ : EuclideanSpace ℝ (Fin 2)}
    (ha : Tendsto a atTop (𝓝 a₀)) :
    TendstoUniformly (fun k => wallTranslate r (a k) A) (wallTranslate r a₀ A) atTop := by
  have h : (wallLine r).toQuaternionBundle.forms.IsSmoothFamily univ fun σ => wallTranslate r σ A :=
    isSmoothFamily_wallTranslate hA.1.isSmoothFamily contDiffOn_id
  refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
  have h1 := ha.eventually (h.isSmoothLimit isOpen_univ (mem_univ a₀) univ isCompact_univ 0
    (ENNReal.ofReal (ε / 2)) (by simpa using hε))
  filter_upwards [h1] with k hk x
  have h2 : ‖wallTranslate r (a k) A x - wallTranslate r a₀ A x‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
    hk x (mem_univ x)
  rw [dist_comm, dist_eq_norm]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-- **The nearest translate** of a small connection, up to gauge transformations. -/
private theorem exists_nearest {ρ δ : ℝ≥0} (hr : 0 ≤ r)
    (hA : (wallLine r).toQuaternionBundle.IsConnection A) (hA' : ∀ x, ‖A x‖ ≤ ρ / 10) (hρ : ρ ≤ δ) :
    ∃ σ b u, (wallLine r).toQuaternionBundle.IsWeakTransform (wallTranslate r σ A) 0 b u ∧
      eLpNorm b 2 (wallMetric r).volume ≤ ρ ∧ eLpNorm b 4 (wallMetric r).volume ≤ δ ∧
      ∀ σ' b' u', (wallLine r).toQuaternionBundle.IsWeakTransform (wallTranslate r σ' A) 0 b' u' →
        eLpNorm b' 4 (wallMetric r).volume ≤ δ →
          eLpNorm b 2 (wallMetric r).volume ≤ eLpNorm b' 2 (wallMetric r).volume := by
  have h1 {p : ℝ≥0∞} (hp : p.toReal⁻¹ ≤ 1) : eLpNorm A p (wallMetric r).volume ≤ ρ := by
    refine (eLpNorm_le_of_norm_le hr (ε := ρ / 10) (by simpa using hA') hp).trans_eq ?_
    rw [ENNReal.coe_div (by norm_num)]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have h2 : (wallLine r).toQuaternionBundle.IsWeakTransform (wallTranslate r 0 A) 0 A 1 := by
    have h3 := QuaternionBundle.isWeakTransform_one (F := (wallLine r).toQuaternionBundle) (A := 0)
      (b₀ := A) ⟨hA.1.stronglyMeasurable.aestronglyMeasurable,
        (h1 (by norm_num)).trans_lt ENNReal.coe_lt_top⟩ hA.2
    simpa [wallTranslate_zero] using h3
  have h4 : eLpNorm A 4 (wallMetric r).volume ≤ δ :=
    (h1 (by norm_num)).trans (ENNReal.coe_le_coe.2 hρ)
  obtain ⟨σ, b, u, hb, hb4, hmin⟩ := QuaternionBundle.exists_isWeakTransform_le_of_family
    (F := (wallLine r).toQuaternionBundle) (A := 0) (B := fun σ => wallTranslate r σ A)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).isSeqCompact
    (fun σ => isConnection_wallTranslate hA) (fun _ _ => tendstoUniformly_wallTranslate hA)
    (fun σ => exists_norm_le r σ A) MemLp.zero h2 h4
  exact ⟨σ, b, u, hb, (hmin 0 A 1 h2 h4).trans (h1 (by norm_num)), hb4, hmin⟩

/-- The norms of harmonic forms. -/
theorem norm_sq_wallForm (θ : ℝ × ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖wallForm θ x‖ ^ 2 = θ.1 ^ 2 + θ.2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp [wallForm_apply, norm_coeComplex]

/-- Translates of smooth forms are smooth. -/
theorem isConnection_shiftForm (hA : (wallLine r).toQuaternionBundle.IsConnection A) :
    (wallLine r).toQuaternionBundle.IsConnection (shiftForm τ A) := by
  have h := (isConnection_wallTranslate (τ := τ) hA).sub (isConnection_wallForm r
    (exp r * √π * τ 1, -(exp r * √π * τ 0)))
  convert h using 1
  exact funext fun x => (add_sub_cancel_right _ _).symm

/-- The norms of translates are continuous. -/
private theorem eventually_eLpNorm_le {δ : ℝ≥0} (hr : 0 ≤ r)
    (hA : (wallLine r).toQuaternionBundle.IsConnection A)
    (hδ : eLpNorm A 4 (wallMetric r).volume < δ) : ∀ᶠ τ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      eLpNorm (wallTranslate r τ A) 4 (wallMetric r).volume ≤ δ := by
  let g (τ : EuclideanSpace ℝ (Fin 2)) : ℝ≥0 := ‖exp r * √π * τ 1‖₊ + ‖-(exp r * √π * τ 0)‖₊
  have hg : Continuous g := by fun_prop
  have h1 : Tendsto (fun τ => eLpNorm A 4 (wallMetric r).volume + 10 * (g τ : ℝ≥0∞)) (𝓝 0)
      (𝓝 (eLpNorm A 4 (wallMetric r).volume + 10 * (g 0 : ℝ≥0∞))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 (hg.tendsto 0))
      (.inr (by norm_num)))
  have h2 : g 0 = 0 := by simp [g]
  rw [h2, ENNReal.coe_zero, mul_zero, add_zero] at h1
  filter_upwards [h1.eventually (Iio_mem_nhds hδ)] with τ hτ
  refine (eLpNorm_add_le ?_ ?_ (by norm_num)).trans ((add_le_add ?_ ?_).trans (le_of_lt hτ))
  · exact (isConnection_shiftForm hA).1.stronglyMeasurable.aestronglyMeasurable
  · exact (isConnection_wallForm r _).1.stronglyMeasurable.aestronglyMeasurable
  · exact (eLpNorm_shiftForm r τ hA.1.stronglyMeasurable.aestronglyMeasurable 4).le
  · refine eLpNorm_le_of_norm_le hr (ε := g τ) (fun x => ?_) (by norm_num)
    refine (abs_le_of_sq_le_sq' ?_ (g τ).coe_nonneg).2
    rw [norm_sq_wallForm]
    have h3 (a b : ℝ) : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
      nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
    exact h3 _ _

/-- The self-dual part of the curvature of the reducible connection is small. -/
private theorem norm_selfDualForm_le (hr : 0 ≤ r)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x‖ ≤ exp r ^ 2 - 1 := by
  have h1 : 0 ≤ exp r ^ 2 - 1 := by nlinarith [one_le_exp hr]
  refine (abs_le_of_sq_le_sq' ?_ h1).2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have h2 (i : Fin 3) :
      selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x i.succ =
        (if i = 0 then 1 - exp r ^ 2 else 0 : ℝ) • ((Complex.I : ℂ) : ℍ[ℝ]) :=
    selfDualCurvature_wallLine r x i
  have h3 : selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x 0 = 0 := rfl
  have h4 : ‖((Complex.I : ℂ) : ℍ[ℝ])‖ = 1 := by rw [norm_coeComplex, Complex.norm_I]
  simp only [h2, h3, Fin.sum_univ_three, norm_smul, h4, mul_one, norm_zero]
  simp
  nlinarith


/-- Solutions with a small weak transform are equivalent to a form in the slice. -/
private theorem exists_isJet_of_isWeakTransform {K : ℝ≥0} (h : IsWallBound r K) (hr : 0 ≤ r)
    {η : ℝ≥0} (hη : 0 < η) (hr' : exp r ^ 2 - 1 ≤ sliceRadius K η / 10)
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A)
    {b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hb : (wallLine r).toQuaternionBundle.IsWeakTransform A 0 b u)
    (hb2 : eLpNorm b 2 (wallMetric r).volume ≤ sliceRadius K η)
    (hb4 : eLpNorm b 4 (wallMetric r).volume ≤ quarticRadius K η) :
    ∃ (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets)
      (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4), ‖J‖ ≤ η ∧
      (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
      (wallLine r).toQuaternionBundle.IsGaugeEquivalent A (fun x => toForm (w x)) ∧
      (wallLine r).toQuaternionBundle.IsCoclosed 0 (fun x => toForm (w x)) ∧
      eLpNorm (fun x => toForm (w x)) 2 (wallMetric r).volume ≤
        eLpNorm b 2 (wallMetric r).volume ∧
      eLpNorm (fun x => toForm (w x)) 4 (wallMetric r).volume < quarticRadius K η := by
  have hτ : PropertyP.IsExhaustion (wallMetric r).frame (fun _ => (0 : ℝ)) :=
    ⟨contMDiff_const, fun R => (isClosed_le continuous_const continuous_const).isCompact,
      0, fun x i => by simp [frameDeriv_fun_const]⟩
  have h1 : eLpNorm (selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) + 0) 2
      (wallMetric r).volume ≤ sliceRadius K η := by
    rw [add_zero]
    refine (eLpNorm_le_of_norm_le hr (ε := sliceRadius K η / 10) (fun x =>
      (norm_selfDualForm_le hr x).trans (by simpa using hr')) (by norm_num)).trans_eq ?_
    rw [ENNReal.coe_div (by norm_num)]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have h2 : selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature A) + 0 = 0 := by
    funext x
    refine PiLp.ext fun i => ?_
    rw [add_zero]
    refine Fin.cases rfl (fun i => (?_ :
      (wallLine r).toQuaternionBundle.selfDualCurvature A i x = 0)) i
    simpa using hA.selfDualCurvature_add i x
  have h3 (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]) :
      (fun x => (WithLp.toLp 2 fun i => star (u x) * (0 : FormSpace) i * u x : FormSpace) - 0) =
        0 :=
    funext fun x => PiLp.ext fun i => by simp
  obtain ⟨J, w, hJ, hw, hAw, hc⟩ := h.isSliceBound.exists_of_isWeakTransform (by simp) hτ
    (wallLine r).toQuaternionBundle.isConnection_zero hA.isConnection (Q := 0) (Q₀ := 0)
    MetricBundle.isSmooth_zero MetricBundle.isSmooth_zero
    (fun b u _ => (congrArg (eLpNorm · 2 _) (h3 u)).trans_le (eLpNorm_zero.trans_le zero_le)) hη h1
    (by rw [h2, eLpNorm_zero]; exact zero_le) hb hb2 hb4
  rw [zero_add] at hAw
  exact ⟨J, w, hJ, hw, hAw, hc⟩

/-- Smooth connections which are equivalent to a translate, as weak transforms. -/
private theorem exists_isWeakTransform {B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 →
      FormSpace} (hB : (wallLine r).toQuaternionBundle.IsConnection B)
    (h : (wallLine r).toQuaternionBundle.IsGaugeEquivalent A B) :
    ∃ u, (wallLine r).toQuaternionBundle.IsWeakTransform A 0 B u := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨u, ?_, hB.2, ?_⟩
  · simpa using hB.1.memLp_restrict 2 isCompact_univ
  · simpa using QuaternionBundle.isWeakGauge_gaugeTransform hu

/-- **The nearest translate of a small connection** is equivalent to a form in the slice, and small
translations do not bring this form nearer to zero. -/
private theorem exists_slice {K : ℝ≥0} (h : IsWallBound r K) (hr : 0 ≤ r) {η : ℝ≥0} (hη : 0 < η)
    (hr' : exp r ^ 2 - 1 ≤ sliceRadius K η / 10)
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A)
    (hA' : ∀ x, ‖A x‖ ≤ sliceRadius K η / 10) :
    ∃ (σ : EuclideanSpace ℝ (Fin 2)) (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets)
      (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4), ‖J‖ ≤ η ∧
      (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
      (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r σ A)
        (fun x => toForm (w x)) ∧
      (wallLine r).toQuaternionBundle.IsCoclosed 0 (fun x => toForm (w x)) ∧
      ∀ᶠ τ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        eLpNorm (fun x => toForm (w x)) 2 (wallMetric r).volume ≤
          eLpNorm (wallTranslate r τ fun x => toForm (w x)) 2 (wallMetric r).volume := by
  obtain ⟨σ, b, u, hb, hb2, hb4, hmin⟩ := exists_nearest hr hA.isConnection hA'
    (sliceRadius_le_quarticRadius K η)
  have hσ : (wallLine r).toQuaternionBundle.IsSolution 0 (wallTranslate r σ A) :=
    isSolution_wallTranslate hA
  have h0 := exists_isJet_of_isWeakTransform h hr hη hr' hσ hb hb2 hb4
  obtain ⟨J, w, hJ, hw, hAw, hc, hw2, hw4⟩ := h0
  refine ⟨σ, J, w, hJ, hw, hAw, hc, ?_⟩
  have h1 := QuaternionBundle.isConnection_toForm (F := (wallLine r).toQuaternionBundle)
    hw.isSmooth
  filter_upwards [eventually_eLpNorm_le hr h1 hw4] with τ hτ
  obtain ⟨v, hv⟩ := exists_isWeakTransform (isConnection_wallTranslate h1)
    ((isGaugeEquivalent_wallTranslate_add r τ σ A).trans (isGaugeEquivalent_wallTranslate hAw))
  exact hw2.trans (hmin _ _ v hv hτ)

/-- Translations fix the harmonic forms. -/
theorem shiftForm_wallForm (τ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ × ℝ) :
    shiftForm τ (wallForm θ) = wallForm θ :=
  funext fun x => PiLp.ext fun i => by
    show lineTurn (shiftPhase τ x.2) (wallForm θ (wallShift τ x) i) = _
    rw [wallForm_apply, wallForm_apply, map_smul, lineTurn_coe]

open scoped InnerProductSpace in
/-- The squares of the distances of translates from zero. -/
private theorem integral_norm_sq_wallTranslate (hA : (wallLine r).toQuaternionBundle.IsConnection A)
    {θ : ℝ × ℝ} (hθ : θ = (exp r * √π * τ 1, -(exp r * √π * τ 0))) :
    ∫ x, ‖wallTranslate r τ A x‖ ^ 2 ∂(wallMetric r).volume =
      ∫ x, ‖A x‖ ^ 2 ∂(wallMetric r).volume +
        2 * ∫ x, ⟪A x, wallForm θ x⟫_ℝ ∂(wallMetric r).volume +
          (θ.1 ^ 2 + θ.2 ^ 2) * (wallMetric r).volume.real univ := by
  have h1 : MemLp A 2 (wallMetric r).volume := by simpa using hA.1.memLp_restrict 2 isCompact_univ
  have h2 := measurePreserving_wallShift r τ
  have h3 (x) : ‖wallTranslate r τ A x‖ ^ 2 = ‖A (wallShift τ x)‖ ^ 2 +
      2 * ⟪A (wallShift τ x), wallForm θ (wallShift τ x)⟫_ℝ + (θ.1 ^ 2 + θ.2 ^ 2) := by
    have h4 : ⟪A (wallShift τ x), wallForm θ (wallShift τ x)⟫_ℝ =
        ⟪shiftForm τ A x, shiftForm τ (wallForm θ) x⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ => ((lineTurn _).inner_map_map _ _).symm
    rw [h4, shiftForm_wallForm, ← norm_shiftForm, ← norm_sq_wallForm θ x, ← norm_add_sq_real, hθ]
    rfl
  have h4 : Integrable (fun x => ‖A x‖ ^ 2) (wallMetric r).volume :=
    h1.integrable_norm_pow two_ne_zero
  have h5 : Integrable (fun x => ⟪A x, wallForm θ x⟫_ℝ) (wallMetric r).volume :=
    (h1.integrable one_le_two).inner_const _
  simp_rw [h3]
  refine (h2.integral_comp (wallShift τ).measurableEmbedding
    fun x => ‖A x‖ ^ 2 + 2 * ⟪A x, wallForm θ x⟫_ℝ + (θ.1 ^ 2 + θ.2 ^ 2)).trans
      ((integral_add (h4.add (h5.const_mul 2)) (integrable_const _)).trans ?_)
  rw [integral_const, smul_eq_mul, mul_comm (Measure.real _ _)]
  exact congrArg (· + _) ((integral_add h4 (h5.const_mul 2)).trans (by rw [integral_const_mul]))

open scoped InnerProductSpace in
/-- Forms whose translates are not nearer to zero are orthogonal to the harmonic forms. -/
private theorem integral_inner_eq_zero (hA : (wallLine r).toQuaternionBundle.IsConnection A)
    (h : ∀ᶠ τ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), eLpNorm A 2 (wallMetric r).volume ≤
      eLpNorm (wallTranslate r τ A) 2 (wallMetric r).volume) (θ : ℝ × ℝ) :
    ∫ x, ⟪A x, wallForm θ x⟫_ℝ ∂(wallMetric r).volume = 0 := by
  obtain ⟨τ, hτ⟩ := exists_wallTranslate_eq r θ
  set m := ∫ x, ⟪A x, wallForm θ x⟫_ℝ ∂(wallMetric r).volume
  set V := (θ.1 ^ 2 + θ.2 ^ 2) * (wallMetric r).volume.real univ
  have h0 {B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
      (hB : (wallLine r).toQuaternionBundle.IsConnection B) : MemLp B 2 (wallMetric r).volume := by
    simpa using hB.1.memLp_restrict 2 isCompact_univ
  have h1 : IsLocalMin (fun s : ℝ => 2 * (s * m) + s ^ 2 * V) 0 := by
    have h2 : Tendsto (fun s : ℝ => s • τ) (𝓝 0) (𝓝 0) := by
      have h3 : Continuous fun s : ℝ => s • τ := continuous_id.smul continuous_const
      exact (zero_smul ℝ τ) ▸ h3.tendsto 0
    filter_upwards [h2.eventually h] with s hs
    have h3 := pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono
      (h0 (isConnection_wallTranslate hA)).2.ne hs) 2
    rw [← PropertyP.integral_sq_norm_eq (h0 hA), ← PropertyP.integral_sq_norm_eq
      (h0 (isConnection_wallTranslate hA)), integral_norm_sq_wallTranslate hA (θ := s • θ) (by
        rw [hτ]; ext <;> simp <;> ring)] at h3
    have h4 (x) : ⟪A x, wallForm (s • θ) x⟫_ℝ = s * ⟪A x, wallForm θ x⟫_ℝ := by
      rw [← real_inner_smul_right]
      refine congrArg _ (PiLp.ext fun i => ?_)
      rw [PiLp.smul_apply, wallForm_apply, wallForm_apply, smul_smul]
      fin_cases i <;> simp
    simp_rw [h4, integral_const_mul] at h3
    have h5 : ((s • θ).1 ^ 2 + (s • θ).2 ^ 2) * (wallMetric r).volume.real univ = s ^ 2 * V := by
      simp only [V, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [h5] at h3
    norm_num
    linarith
  have h6 : HasDerivAt (fun s : ℝ => 2 * (s * m) + s ^ 2 * V) (2 * m) 0 := by
    have h7 := (((hasDerivAt_id (0 : ℝ)).mul_const m).const_mul 2).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const V)
    simpa using h7
  linarith [h1.hasDerivAt_eq_zero h6]

/-- The values of the classes in the slice. -/
private theorem imI_integral_eq_zero (hA : (wallLine r).toQuaternionBundle.IsConnection A)
    (h : ∀ᶠ τ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), eLpNorm A 2 (wallMetric r).volume ≤
      eLpNorm (wallTranslate r τ A) 2 (wallMetric r).volume) {j : Fin 4} (hj : 2 ≤ j) :
    ∫ x, (A x j).imI ∂(wallMetric r).volume = 0 := by
  have h1 (θ : ℝ × ℝ) (x) : inner ℝ (A x) (wallForm θ x) =
      θ.1 * (A x 2).imI + θ.2 * (A x 3).imI := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp only [wallForm_apply, Quaternion.inner_def]
    simp
    ring
  have h2 := integral_inner_eq_zero hA h
  simp_rw [h1] at h2
  obtain rfl | rfl : j = 2 ∨ j = 3 := by fin_cases j <;> simp_all
  · simpa using h2 (1, 0)
  · simpa using h2 (0, 1)

/-- **Connections near a harmonic form** have a translate near zero. -/
private theorem exists_norm_wallTranslate_le {θ : ℝ × ℝ} {ε : ℝ}
    (h : ∀ x, ‖A x - wallForm θ x‖ ≤ ε) : ∃ τ, ∀ x, ‖wallTranslate r τ A x‖ ≤ ε := by
  obtain ⟨τ, hτ⟩ := exists_wallTranslate_eq r (-θ)
  refine ⟨τ, fun x => ?_⟩
  have h1 : wallTranslate r τ A x = shiftForm τ (fun y => A y - wallForm θ y) x := by
    refine PiLp.ext fun i => ?_
    show lineTurn (shiftPhase τ x.2) (A (wallShift τ x) i) + wallForm _ x i =
      lineTurn (shiftPhase τ x.2) (A (wallShift τ x) i - wallForm θ (wallShift τ x) i)
    rw [← hτ, map_sub, sub_eq_add_neg, wallForm_apply, wallForm_apply, map_smul, lineTurn_coe,
      ← neg_smul]
    refine congrArg (fun t : ℝ => _ + t • ((Complex.I : ℂ) : ℍ[ℝ])) ?_
    fin_cases i <;> simp
  rw [h1, norm_shiftForm]
  exact h _

/-- Connections with equivalent translates. -/
private theorem isGaugeEquivalent_wallTranslate_neg
    {B : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (h : (wallLine r).toQuaternionBundle.IsGaugeEquivalent (wallTranslate r τ A) B) :
    (wallLine r).toQuaternionBundle.IsGaugeEquivalent A (wallTranslate r (-τ) B) := by
  have h1 := (isGaugeEquivalent_wallTranslate_add r (-τ) τ A).trans
    (isGaugeEquivalent_wallTranslate (τ := -τ) h)
  rwa [neg_add_cancel, wallTranslate_zero] at h1

/-- Solutions near a harmonic form. -/
private theorem exists_isWallZero_of_norm_le {K : ℝ≥0} (h : IsWallBound r K) (hr : 0 ≤ r) {η : ℝ≥0}
    (hη : 0 < η) (hr' : exp r ^ 2 - 1 ≤ sliceRadius K η / 10)
    (hA : (wallLine r).toQuaternionBundle.IsSolution 0 A) {θ : ℝ × ℝ}
    (hA' : ∀ x, ‖A x - wallForm θ x‖ ≤ sliceRadius K η / 10) :
    ∃ (τ : EuclideanSpace ℝ (Fin 2)) (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets)
      (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4), ‖J‖ ≤ η ∧
      IsWallZero h J ∧ (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
      (wallLine r).toQuaternionBundle.IsGaugeEquivalent A
        (wallTranslate r τ fun x => toForm (w x)) := by
  obtain ⟨τ, h1⟩ := exists_norm_wallTranslate_le (r := r) hA'
  have h2 : (wallLine r).toQuaternionBundle.IsSolution 0 (wallTranslate r τ A) :=
    isSolution_wallTranslate hA
  have h3 := exists_slice h hr hη hr' h2 h1
  obtain ⟨σ, J, w, hJ, hw, h4, hc, h5⟩ := h3
  have h6 := isGaugeEquivalent_wallTranslate_neg (isGaugeEquivalent_wallTranslate_neg h4)
  refine ⟨-τ + -σ, J, w, hJ, ?_, hw, ?_⟩
  · obtain ⟨u, hu, h7⟩ := h4
    have h8 : (wallLine r).toQuaternionBundle.IsSolution 0 fun x => toForm (w x) := by
      rw [← h7]
      exact (isSolution_wallTranslate h2).gaugeTransform hu fun x i => by simp
    exact isWallZero_of_isSolution hw h8 hc fun j hj => imI_integral_eq_zero h8.isConnection h5 hj
  · exact h6.trans (isGaugeEquivalent_wallTranslate_add r (-τ) (-σ) _).symm

/-- Almost equal areas. -/
private theorem exists_exp_sq_sub_one_le {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → exp r ^ 2 - 1 ≤ ε := by
  have h1 : Continuous fun r => exp r ^ 2 - 1 := by fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
    ((h1.tendsto 0).eventually_le_const (u := ε) (by simpa))
  exact ⟨δ, hδ, fun r hr hr' => h (by simpa [abs_of_nonneg hr])⟩

/-- **Anti-self-dual connections over almost equal areas** are equivalent to translates of small
solutions in the slice. -/
theorem exists_isWallZero_of_isSolution (K : ℝ≥0) {η : ℝ≥0} (hη : 0 < η) : ∃ δ > 0, ∀ r, 0 ≤ r →
    r < δ → ∀ (h : IsWallBound r K)
      (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace),
      (wallLine r).toQuaternionBundle.IsSolution 0 A →
      ∃ (τ : EuclideanSpace ℝ (Fin 2)) (J : (wallLine r).toQuaternionBundle.imaginaryForms.jets)
        (w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4), ‖J‖ ≤ η ∧
        IsWallZero h J ∧ (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
        (wallLine r).toQuaternionBundle.IsGaugeEquivalent A
          (wallTranslate r τ fun x => toForm (w x)) := by
  have hρ : 0 < (sliceRadius K η : ℝ) / 10 := div_pos (sliceRadius_pos K hη) (by norm_num)
  have h0 := exists_norm_sub_wallForm_le hρ
  obtain ⟨δ, hδ, h0⟩ := h0
  have h1 := exists_exp_sq_sub_one_le hρ
  obtain ⟨δ', hδ', h1⟩ := h1
  refine ⟨min δ δ', lt_min hδ hδ', fun r hr hr' h A hA => ?_⟩
  have h4 := h0 r (hr'.trans_le (min_le_left _ _)) A hA
  obtain ⟨θ, g, hg, h4⟩ := h4
  have h5 : (wallLine r).toQuaternionBundle.IsSolution 0
    ((wallLine r).toQuaternionBundle.gaugeTransform g A) := hA.gaugeTransform hg fun x i => by simp
  have h6 := exists_isWallZero_of_norm_le h hr hη (h1 r hr (hr'.trans_le (min_le_right _ _))) h5 h4
  obtain ⟨τ, J, w, hJ, hw, hJw, h7⟩ := h6
  exact ⟨τ, J, w, hJ, hw, hJw, .trans ⟨g, hg, rfl⟩ h7⟩

end FurtherProofs.InstantonKnot
