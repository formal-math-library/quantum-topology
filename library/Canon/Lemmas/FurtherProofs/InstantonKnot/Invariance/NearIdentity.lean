/-
Gauge transformations near the identity act nearly as the identity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Smooth

/-!
# Gauge transformations near the identity

Let a gauge transformation be uniformly close to the identity, and let its derivative be the sum of
a small bounded part and of a part which is small in `L⁴`.  Then it acts on one-forms of class
`L²_1` nearly as the identity, in the norm of operators, as these forms lie in `L⁴`.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsNearOne F δ u`: the section `u` is within `δ` of
  the identity, in this sense.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_gradient_le`: the derivative, if the gauge
  transformation nearly preserves a connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_norm_conjugateJets_sub_le`: the action on
  one-forms.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace twistForm twistForm_apply)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- The length of a family of vectors whose lengths are bounded by those of another one. -/
theorem norm_le_mul_norm {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedAddCommGroup W] {p : PiLp 2 fun _ : ι => V} {q : PiLp 2 fun _ : ι => W} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, ‖q i‖ ≤ c * ‖p i‖) : ‖q‖ ≤ c * ‖p‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- A product with a function of class `L⁴`. -/
theorem eLpNorm_mul_norm_le {X V : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] {y : X → ℝ} {w : X → V} (hy : AEStronglyMeasurable y μ)
    (hw : AEStronglyMeasurable w μ) :
    eLpNorm (fun x => y x * ‖w x‖) 2 μ ≤ eLpNorm y 4 μ * eLpNorm w 4 μ := by
  have : ENNReal.HolderTriple 4 4 2 := SeibergWitten.holderTriple_four
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) hw.norm hy
  rwa [eLpNorm_norm] at h

section Pointwise

variable {M : Type*} {u : M → ℍ[ℝ]} {x : M}

/-- Conjugation of one-forms by a unit section which is close to `1`. -/
theorem norm_twistForm_sub_le (hu : ‖u x‖ = 1) (p : FormSpace) :
    ‖twistForm u x p - p‖ ≤ 2 * ‖u x - 1‖ * ‖p‖ := by
  refine norm_le_mul_norm (by positivity) fun i => ?_
  have h0 : u x ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  have h1 : twistForm u x p i - p i = ((u x - 1) * p i - p i * (u x - 1)) * (u x)⁻¹ := by
    rw [show (u x - 1) * p i - p i * (u x - 1) = u x * p i - p i * u x by noncomm_ring, sub_mul,
      mul_assoc (p i), mul_inv_cancel₀ h0, mul_one, twistForm_apply]
  rw [PiLp.sub_apply, h1, norm_mul, norm_inv, hu, inv_one, mul_one]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul]
  ring

/-- The same for one-forms with imaginary values. -/
theorem norm_conjugate_sub_le (hu : ‖u x‖ = 1) (a : ImaginaryForm 4) :
    ‖conjugate u x a - a‖ ≤ 2 * ‖u x - 1‖ * ‖a‖ := by
  rw [← toForm.norm_map, map_sub, toForm_conjugate, ← toForm.norm_map a]
  exact norm_twistForm_sub_le hu _

/-- Conjugation by a product. -/
theorem conjugate_mul_apply (u v : M → ℍ[ℝ]) (x : M) (a : ImaginaryForm 4) :
    conjugate (u * v) x a = conjugate u x (conjugate v x a) := toForm.injective <| by
  rw [toForm_conjugate, toForm_conjugate, toForm_conjugate]
  ext i : 1
  simp only [twistForm_apply, Pi.mul_apply, mul_inv_rev, mul_assoc]

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {u : M → ℍ[ℝ]}

/-- The derivatives of a gauge transformation which nearly preserves the connection `A`. -/
theorem norm_gradient_le (A : M → FormSpace) (x : M) :
    ‖F.gradient u x‖ ≤ ‖F.defect A A u x‖ + 2 * ‖u x - 1‖ * ‖A x‖ := by
  set P : FormSpace := WithLp.toLp 2 fun i => (u x - 1) * A x i - A x i * (u x - 1)
  have h1 : F.gradient u x = F.defect A A u x + P := PiLp.ext fun i => by
    rw [MetricBundle.gradient_apply, PiLp.add_apply, defect_apply]
    show F.deriv i u x = _ + ((u x - 1) * A x i - A x i * (u x - 1))
    noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add le_rfl (norm_le_mul_norm (by positivity) fun i => ?_))
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul]
  ring

variable [FiniteDimensional ℝ E]

/-- The derivatives of a conjugate, compared with those of the one-form. -/
private theorem norm_gradient_twistForm_sub_le (hu : u ∈ F.gaugeGroup) {a : M → FormSpace}
    (ha : F.forms.IsSmooth a) (x : M) :
    ‖F.forms.gradient (fun y => twistForm u y (a y) - a y) x‖ ≤
      2 * ‖u x - 1‖ * ‖F.forms.gradient a x‖ + 2 * ‖a x‖ * ‖F.gradient u x‖ := by
  set P : PiLp 2 fun _ : Fin 4 => FormSpace :=
    WithLp.toLp 2 fun k => twistForm u x (F.forms.deriv k a x) - F.forms.deriv k a x
  set Q : PiLp 2 fun _ : Fin 4 => FormSpace := WithLp.toLp 2 fun k => WithLp.toLp 2 fun i =>
    ⁅F.deriv k u x * (u x)⁻¹, twistForm u x (a x) i⁆
  have h1 : F.forms.gradient (fun y => twistForm u y (a y) - a y) x = P + Q := by
    ext k i : 2
    have h2 : F.forms.deriv k (fun y => twistForm u y (a y) - a y) x =
        F.forms.deriv k (fun y => twistForm u y (a y)) x - F.forms.deriv k a x :=
      MetricBundle.deriv_sub ((isSmooth_twistForm hu ha).isDiffAt x) (ha.isDiffAt x)
    rw [MetricBundle.gradient_apply, h2, PiLp.sub_apply, forms_deriv_twistForm hu (ha.isDiffAt x)]
    exact add_sub_right_comm _ _ _
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (norm_le_mul_norm (by positivity) fun k =>
    norm_twistForm_sub_le (hu.2 x) _) (norm_le_mul_norm (by positivity) fun k => ?_))
  rw [← PropertyP.norm_twistForm_apply (hu.2 x) (a x), mul_right_comm]
  refine norm_le_mul_norm (by positivity) fun i => ?_
  show ‖⁅F.deriv k u x * (u x)⁻¹, twistForm u x (a x) i⁆‖ ≤ 2 * ‖F.deriv k u x‖ * _
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul (twistForm u x (a x) i), norm_mul (F.deriv k u x), norm_inv, hu.2, inv_one,
    mul_one]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Gauge transformations near the identity act on square-integrable one-forms nearly as the
identity. -/
private theorem norm_conjugateLp_mul_sub_le (g g' : F.gaugeGroup) {δ : ℝ}
    (hg : ∀ x, ‖g.1 x - 1‖ ≤ δ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    ‖conjugateLp (g * g') f - conjugateLp g' f‖ ≤ 2 * δ * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (conjugateLp (g * g') f) (conjugateLp g' f),
    coeFn_conjugateLp (g * g') f, coeFn_conjugateLp g' f] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, ← norm_conjugate_apply (g'.2.2 x) (f x)]
  refine le_trans (le_of_eq (congrArg (fun v => ‖v - _‖) (conjugate_mul_apply g.1 g'.1 x (f x)))) ?_
  exact (norm_conjugate_sub_le (g.2.2 x) _).trans (by gcongr; exact hg x)

variable (F) in
/-- The section `u` is within `δ` of the identity: its values are, and its derivatives are bounded
by the sum of `δ` and of a function whose norm in `L⁴` is at most `δ`. -/
structure IsNearOne (δ : ℝ≥0) (u : M → ℍ[ℝ]) : Prop where
  norm_sub_one_le : ∀ x, ‖u x - 1‖ ≤ δ
  exists_norm_gradient_le : ∃ y : M → ℝ, AEStronglyMeasurable y T.volume ∧
    eLpNorm y 4 T.volume ≤ δ ∧ ∀ x, ‖F.gradient u x‖ ≤ δ + y x

variable [BoundarylessManifold I M] [T2Space M]

/-- Gauge transformations near the identity act on one-forms of class `L²_1` nearly as the
identity. -/
private theorem norm_conjugateJets_mul_sub_le {C δ : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (g g' : F.boundedGaugeGroup) (hg : F.IsNearOne δ g.1.1) (J : F.imaginaryForms.jets) :
    ‖conjugateJets (g * g') J - conjugateJets g' J‖ ≤
      (6 + 2 * C) * δ * ‖conjugateJets g' J‖ := by
  obtain ⟨hg, y, hy, hys, hgr⟩ := hg
  refine MetricBundle.jets_induction (P := fun J : F.imaginaryForms.jets =>
    ‖conjugateJets (g * g') J - conjugateJets g' J‖ ≤ (6 + 2 * C) * δ * ‖conjugateJets g' J‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  have hJ' := isJet_conjugateJets (g * g') hJ
  replace hJ := isJet_conjugateJets g' hJ
  set K := conjugateJets g' J
  set a : M → ImaginaryForm 4 := fun x => conjugate g'.1.1 x (w x)
  have hK : F.imaginaryForms.IsJet (conjugateJets (g * g') J - K).1
      fun x => conjugate g.1.1 x (a x) - a x := by
    refine (congrArg (F.imaginaryForms.IsJet _) (funext fun x => ?_)).mp (hJ'.sub hJ)
    exact congrArg (· - a x) (conjugate_mul_apply g.1.1 g'.1.1 x (w x))
  have hm := hJ.isSmooth.stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
  have hm' := hJ.isSmooth.stronglyMeasurable_gradient.aestronglyMeasurable (μ := T.volume)
  have hm'' : AEStronglyMeasurable (fun x => y x * ‖a x‖) T.volume := hy.mul hm.norm
  have h1 : eLpNorm a 2 T.volume ≤ ‖K‖ₑ := by
    rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ← Lp.enorm_def]
    exact enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ K.1)
  have h2 : eLpNorm (F.imaginaryForms.gradient a) 2 T.volume ≤ ‖K‖ₑ := by
    rw [← eLpNorm_congr_ae hJ.snd_ae_eq, ← Lp.enorm_def]
    exact enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ K.1)
  have h3 : eLpNorm (fun x => y x * ‖a x‖) 2 T.volume ≤ δ * (C * ‖K‖ₑ) :=
    (eLpNorm_mul_norm_le hy hm).trans
      (mul_le_mul' hys ((eLpNorm_congr_ae hJ.fst_ae_eq).symm.trans_le (hC K)))
  have h4 (x : M) : ‖conjugate g.1.1 x (a x) - a x‖ ≤ 2 * δ * ‖a x‖ :=
    (norm_conjugate_sub_le (g.1.2.2 x) _).trans (by gcongr; exact hg x)
  have h5 (x : M) : ‖F.imaginaryForms.gradient (fun x => conjugate g.1.1 x (a x) - a x) x‖ ≤
      2 * δ * ‖F.imaginaryForms.gradient a x‖ + (2 * δ * ‖a x‖ + 2 * (y x * ‖a x‖)) := by
    have hn (w : M → ImaginaryForm 4) : ‖F.imaginaryForms.gradient w x‖ =
        ‖F.forms.gradient (fun y => toForm (w y)) x‖ :=
      MetricBundle.norm_gradient_restrict F.isInvariant_imaginary.forms w x
    rw [hn, hn, ← toForm.norm_map (a x)]
    simp only [map_sub, toForm_conjugate]
    refine (norm_gradient_twistForm_sub_le (a := fun y => toForm (a y)) g.1.2
      (isParallel_toForm.isSmooth hJ.isSmooth) x).trans ?_
    have h6 := mul_le_mul_of_nonneg_left (hgr x) (norm_nonneg (toForm (a x)))
    have h7 := mul_le_mul_of_nonneg_right (hg x)
      (norm_nonneg (F.forms.gradient (fun y => toForm (a y)) x))
    linarith
  have hc (c : ℝ≥0) (f : M → ℝ) : eLpNorm (fun x => c * f x) 2 T.volume =
      c * eLpNorm f 2 T.volume := by
    refine (eLpNorm_const_smul (c : ℝ) f 2 T.volume).trans ?_
    rw [Real.enorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have h6 : ‖conjugateJets (g * g') J - K‖ₑ ≤ ((6 + 2 * C) * δ : ℝ≥0) * ‖K‖ₑ := by
    refine hK.enorm_le.trans ((add_le_add (eLpNorm_mono_real h4) ((eLpNorm_mono_real h5).trans
      ((eLpNorm_add_le (hm'.norm.const_mul _) ((hm.norm.const_mul _).add (hm''.const_mul _))
        one_le_two).trans (add_le_add le_rfl (eLpNorm_add_le (hm.norm.const_mul _)
          (hm''.const_mul _) one_le_two))))).trans ?_)
    have h7 := hc (2 * δ) fun x => ‖a x‖
    have h8 := hc (2 * δ) fun x => ‖F.imaginaryForms.gradient a x‖
    have h9 := hc 2 fun x => y x * ‖a x‖
    rw [eLpNorm_norm] at h7 h8
    push_cast at h7 h8 h9
    rw [h7, h8, h9]
    calc _ ≤ 2 * (δ : ℝ≥0∞) * ‖K‖ₑ + (2 * δ * ‖K‖ₑ + (2 * δ * ‖K‖ₑ + 2 * (δ * (C * ‖K‖ₑ)))) := by
          gcongr
      _ = _ := by
          push_cast
          ring
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h6
  exact_mod_cast h6

/-- **Multiplication by gauge transformations near the identity** changes the action of a gauge
transformation on one-forms little. -/
theorem exists_norm_conjugateJets_sub_le {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    (g : F.boundedGaugeGroup) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ w : F.boundedGaugeGroup, F.IsNearOne η w.1.1 →
      ‖(conjugateJets (w * g) : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets) -
        conjugateJets g‖ ≤ δ ∧
      ∀ f, ‖conjugateLp (w * g).1 f - conjugateLp g.1 f‖ ≤ δ * ‖f‖ := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ≥0, ∀ J, ‖conjugateJets g J‖ ≤ G * ‖J‖ :=
    ⟨‖(conjugateJets g : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets)‖₊,
      (conjugateJets g : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets).le_opNorm⟩
  obtain ⟨η, hη0, hη⟩ := exists_pos_mul_lt hδ (2 + (6 + 2 * C) * G)
  lift η to ℝ≥0 using hη0.le
  have hG0 : 0 ≤ (6 + 2 * C : ℝ) * G * η := by positivity
  rw [add_mul] at hη
  refine ⟨η, NNReal.coe_pos.1 hη0, fun w hw => ⟨ContinuousLinearMap.opNorm_le_bound _ hδ.le
    fun K => ?_, fun f => ?_⟩⟩
  · refine (norm_conjugateJets_mul_sub_le hC w g hw K).trans ?_
    refine (mul_le_mul_of_nonneg_left (hG K) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg K)
  · exact (norm_conjugateLp_mul_sub_le w.1 g.1 hw.norm_sub_one_le f).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))

end FurtherProofs.InstantonKnot.QuaternionBundle
