/-
Critical points of class `L²_k` of the perturbed Chern-Simons functional over the three-sphere with
a link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CauchyGradients
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Gap
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularForms.GaugeLimits
import Canon.Lemmas.FurtherProofs.SingularForms.RegularSlice
import Canon.Lemmas.FurtherProofs.SingularForms.SobolevHessian

/-!
# Critical points in Sobolev spaces of connections

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The critical
points of class `L²_k` of the perturbed Chern-Simons functional, for `k ≥ 3`, are the smooth ones up
to gauge transformations.  They are non-degenerate and irreducible if the smooth ones are.

## Main results

* `FurtherProofs.Orbifold.IsSphere.criticalSet_subset_sobolevCriticalSet`,
  `FurtherProofs.Orbifold.IsSphere.exists_gaugeTransform_mem_criticalSet`: smooth critical points.
* `FurtherProofs.Orbifold.IsSphere.forall_mem_criticalSet_iff`: non-degenerate and irreducible
  ones.
-/

open scoped Quaternion ENNReal Topology
open SingularInstanton MeasureTheory Set Filter
open FurtherProofs.InstantonKnot (readPair readForm)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

/-- Limits which are uniform up to a continuous factor are continuous. -/
private theorem continuousOn_of_norm_sub_le {s : Set ℍ[ℝ]} {m : ℍ[ℝ] → ℝ} (hm : ContinuousOn m s)
    {c : ℍ[ℝ] → ℍ[ℝ]} (h : ∀ ε > 0, ∃ c', ContinuousOn c' s ∧ ∀ x ∈ s, ‖c' x - c x‖ ≤ m x * ε) :
    ContinuousOn c s := by
  refine continuousOn_of_locally_uniform_approx_of_continuousWithinAt fun x hx u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨c', hc', h'⟩ := h (ε / (|m x| + 1)) (by positivity)
  refine ⟨{y | m y < |m x| + 1} ∩ s, inter_mem ((hm x hx).eventually_lt_const
    ((le_abs_self _).trans_lt (lt_add_one _))) self_mem_nhdsWithin, c', hc' x hx,
      fun y hy => hu ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (h' y hy.2).trans_lt ((mul_lt_mul_of_pos_right hy.1 (by positivity)).trans_eq ?_)
  field_simp

/-- Transforms by gauge transformations of class `C¹` are continuous. -/
private theorem continuousOn_gaugeTransform {V : Set ℍ[ℝ]} {g : ℍ[ℝ] → ℍ[ℝ]} {A : Form} {a : Fin 3}
    (hV : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V}) (h1 : V ⊆ Metric.sphere 0 1)
    (hg : ContDiffOn ℝ 1 (fun x => g (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V}) (hg1 : ∀ x ∈ V, ‖g x‖ = 1)
    (hA : ContinuousOn (A a) V) : ContinuousOn (gaugeTransform g A a) V := by
  have h2 {x : ℍ[ℝ]} (hx : x ∈ V) : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (h1 hx)
  have h3 : V ⊆ {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} := fun x hx => by simpa [h2 hx] using hx
  have h4 : ContinuousOn g V := (hg.continuousOn.mono h3).congr fun x hx => by simp [h2 hx]
  have h5 : ContinuousOn (frameDeriv a g) V :=
    (((hg.continuousOn_fderiv_of_isOpen hV le_rfl).mono h3).clm_apply
      (continuous_mul_const (imUnit a)).continuousOn).congr fun x hx =>
        (frameDeriv_radial a g (h2 hx)).symm.trans (frameDeriv_eq_of_hasFDerivAt a
          ((hg.contDiffAt (hV.mem_nhds (h3 hx))).differentiableAt one_ne_zero).hasFDerivAt)
  have h6 := h4.inv₀ fun x hx => norm_ne_zero_iff.1 (by simp [hg1 x hx])
  exact ((h6.mul hA).mul h4).add (h6.mul h5)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ B : Form} {r : X → ℍ[ℝ]} {k : ℕ}
  {ψ : ℕ → Form} {b : Form}

/-- The components of one-forms which are close to each other. -/
private theorem exists_norm_ofForm_sub_le (h : IsSphere V G A₀ R F r) :
    ∃ m : ℍ[ℝ] → ℝ, ContinuousOn m V ∧ ∀ (a a' : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (ε : ℝ),
      (∀ x, ‖a x - a' x‖ ≤ ε) → ∀ i, ∀ q ∈ V,
        ‖ofForm V R r a i q - ofForm V R r a' i q‖ ≤ m q * ε := by
  refine ⟨fun q => ∑ i, ∑ j, |(R q)⁻¹ i j|, continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => (SmoothOn.continuousOn ((smoothOn_sqrt_det
      h.isReading.smoothOn fun q hq => h.isReading.det_pos hq).2.2 i j) h.subset_sphere).abs,
        fun a a' ε hε i q hq => ?_⟩
  obtain ⟨x, rfl⟩ := h.subset_range hq
  have h0 : 0 ≤ ε := (norm_nonneg _).trans (hε x)
  rw [h.ofForm_apply i hq, h.ofForm_apply i hq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun i => ∑ j, |(R (r x))⁻¹ i j|) (fun i _ => by positivity)
      (Finset.mem_univ i)) h0))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (a x - a' x) j).trans (hε x)) (abs_nonneg _)

variable [I.Boundaryless] [CompactSpace (Cover I X)]

/-- The connections of a sequence. -/
private theorem isConnection_toForm_of_isFormLimit (h : IsSphere V G A₀ R F r)
    (hψ : IsFormLimit V G A₀ k ψ b) (n : ℕ) : A₀ + ψ n ∈ configurationSpace V G A₀ ∧
      F.IsConnection (toForm V R r F (ψ n)) := by
  have h1 : A₀ + ψ n ∈ configurationSpace V G A₀ := by
    show IsOrbifoldSmooth V G A₀ (0, A₀ + ψ n - A₀)
    rw [add_sub_cancel_left]
    exact hψ.1 n
  have h2 := h.isConnection_toForm h1
  rw [add_sub_cancel_left] at h2
  exact ⟨h1, h2⟩

/-- Uniform limits of smooth one-forms are continuous over the complement. -/
private theorem continuousOn_ofForm (h : IsSphere V G A₀ R F r)
    {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : ∀ ε > 0, ∃ a, F.IsConnection a ∧ ∀ x, ‖a x - b x‖ ≤ ε) (i : Fin 3) :
    ContinuousOn (ofForm V R r b i) V := by
  obtain ⟨m, hm, hmab⟩ := h.exists_norm_ofForm_sub_le
  refine continuousOn_of_norm_sub_le hm fun ε hε => ?_
  obtain ⟨a, ha, hab⟩ := hb ε hε
  have h1 := (h.add_ofForm_mem ha).2.1 i
  rw [add_sub_cancel_left] at h1
  exact ⟨_, SmoothOn.continuousOn h1 h.subset_sphere, hmab a b ε hab i⟩

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {f : Form → ℝ} {S : SliceTerm F}

/-- The gradient over the complement and over the orbifold. -/
private theorem pairNormSq_gradient (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hψ : IsFormLimit V G A₀ k ψ b) (n : ℕ) : pairNormSq V G A₀ 0 (0, starTwo G
      (curvatureForm (A₀ + ψ n) + variation V f (A₀ + ψ n))) =
        ∫⁻ x, ‖S.gradient (toForm V R r F (ψ n)) x‖ₑ ^ 2 ∂T.volume := by
  obtain ⟨h1, h2⟩ := h.isConnection_toForm_of_isFormLimit hψ n
  rw [h.pairNormSq_zero (f := fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]),
    S.gradient (toForm V R r F (ψ n)) x)) (MetricBundle.isSmooth_prod.2
      ⟨MetricBundle.isSmooth_zero, (S.isConnection_gradient h2).1⟩) fun x hx => ?_]
  · exact lintegral_congr fun x => congrArg (· ^ 2)
      (enorm_eq_iff_norm_eq.2 (WithLp.norm_toLp_snd 2 _ _ _))
  · have h3 := h.gradient_toForm hS h1 hx
    rw [add_sub_cancel_left] at h3
    rw [h3]
    rfl

/-- The gradients of a sequence which converges to a critical point. -/
private theorem eventually_norm_gradient_toForm_le (h : IsSphere V G A₀ R F r)
    (hS : IsTermOf V R r G A₀ f S) (hk : 3 ≤ k) (hψ : IsFormLimit V G A₀ k ψ b)
    (h0 : Tendsto (fun n => pairNormSq V G A₀ 0 (0, starTwo G
      (curvatureForm (A₀ + ψ n) + variation V f (A₀ + ψ n)))) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖S.gradient (toForm V R r F (ψ n)) x‖ ≤ ε :=
  S.eventually_norm_gradient_le (fun n => (h.isConnection_toForm_of_isFormLimit hψ n).2)
    (fun _ hε => h.eventually_orderSize_toForm_le hk hψ hε)
      (by simpa only [h.pairNormSq_gradient hS hψ] using h0) hε

omit [CompactSpace (Cover I X)] in
/-- The norm of a smooth section as an integral. -/
private theorem lintegral_enorm_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {F : MetricBundle T W} (u : SmoothSection F) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 ∂T.volume = ‖u‖ₑ ^ 2 := by
  rw [← u.eLpNorm_eq, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp

/-- **Smooth critical points** are critical points of class `L²_k`. -/
theorem criticalSet_subset_sobolevCriticalSet (h : IsSphere V G A₀ R F r)
    (hS : IsTermOf V R r G A₀ f S) (hk : 3 ≤ k) :
    criticalSet V G A₀ f ⊆ sobolevCriticalSet V G A₀ f k := by
  intro β hβ
  refine ⟨⟨_, h.isFormLimit_const hβ.1 k⟩, fun ψ hψ => ?_⟩
  obtain ⟨b, hb, hβb⟩ := h.exists_tendsto_toForm (F := F) hk hψ
  have hA (n : ℕ) := h.isConnection_toForm_of_isFormLimit hψ n
  have ha := (h.isCritical_toForm_iff hS hβ.1).2 hβ.2
  set a := toForm V R r F (β - A₀)
  -- the sequence tends to the critical point
  have h1 (i : Fin 3) : EqOn (ofForm V R r b i) ((β - A₀) i) V := by
    refine eqOn_of_ae_cylinderMeasure h.isReading.isOpen h.subset_sphere
      (h.continuousOn_ofForm (fun ε hε =>
        have ⟨n, hn⟩ := (hb ε hε).exists
        ⟨_, (hA n).2, hn⟩) i) (SmoothOn.continuousOn (hβ.1.2.1 i) h.subset_sphere) ?_
    filter_upwards [hβb] with p hp hV using (hp hV i).symm
  have h2 {x : X} (hx : r x ∈ V) : b x = a x := by
    rw [← h.readForm_ofForm b hx, show a x = _ from toForm_apply _ hx]
    simp only [readForm, fun i => h1 i hx]
  have h3 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, ‖toForm V R r F (ψ n) x - a x‖ ≤ ε := by
    filter_upwards [hb ε hε] with n hn x
    exact h.norm_le_of_forall ((hA n).2.1.sub ha.1.1) (fun x hx => by
      rw [← h2 hx]
      exact hn x) x
  -- with its first derivatives, so the gradients tend to zero
  have h4 {ε : ℝ} (hε : 0 < ε) := MetricBundle.eventually_orderSize_one_le (F := F.forms)
    (u := fun n => toForm V R r F (ψ n) - a) (fun n => (hA n).2.1.sub ha.1.1) (fun ε hε => by
      simpa only [sub_sub_sub_cancel_right] using h.eventually_orderSize_toForm_le hk hψ hε)
    (fun x => tendsto_zero_iff_norm_tendsto_zero.2 (Metric.tendsto_nhds.2 fun ε hε =>
      (h3 (half_pos hε)).mono fun n hn => by
        rw [dist_zero_right, norm_norm]
        exact (hn x).trans_lt (half_lt_self hε))) hε
  obtain ⟨K, hK⟩ := (isCompact_range ha.1.1.continuous_norm).bddAbove
  have h5 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, ‖S.gradient (toForm V R r F (ψ n)) x‖ ≤ ε := by
    obtain ⟨δ, hδ, hS⟩ := S.exists_norm_gradient_sub_le K hε
    filter_upwards [h4 hδ] with n hn x
    have h6 := hS a _ ha.1 (hA n).2 (fun x => hK (mem_range_self x)) hn x
    rwa [(S.isCritical_iff.1 ha).2 x, sub_zero] at h6
  simp only [h.pairNormSq_gradient hS hψ]
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h6 : Tendsto (fun δ => ENNReal.ofReal δ ^ 2 * T.volume univ) (𝓝[>] 0) (𝓝 0) := by
    have h7 := ENNReal.Tendsto.mul_const (b := T.volume univ)
      (ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))))
        (.inr (by finiteness))
    simp only [id, ENNReal.ofReal_zero, ne_eq, two_ne_zero, not_false_iff, zero_pow, zero_mul] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδε, hδ⟩ := ((h6.eventually_le_const hε).and self_mem_nhdsWithin).exists
  filter_upwards [h5 hδ] with n hn
  refine (lintegral_mono fun x => pow_le_pow_left' (?_ : _ ≤ ENNReal.ofReal δ) 2).trans
    ((lintegral_const _).trans_le hδε)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hn x)

variable [T2Space X] [ConnectedSpace X]

/-- **Critical points of class `L²_k` are non-degenerate** if the smooth ones are. -/
theorem isSobolevNondegenerate (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hk : 3 ≤ k) (hr : S.IsRegular) (hB : B ∈ sobolevCriticalSet V G A₀ f k) :
    IsSobolevNondegenerate V G A₀ f k B := by
  intro ψ φ b hψ hφ h0
  obtain ⟨δ, hδ, c, hc, hgap⟩ := S.exists_norm_le_hessian hr
  obtain ⟨b', hb', hb⟩ := h.exists_tendsto_toForm (F := F) hk hφ
  have hA (n : ℕ) := (h.isConnection_toForm_of_isFormLimit hψ n).1
  let s (n : ℕ) : SmoothSection F.imaginaryPairs := .mk F.imaginaryPairs
    (fun x => ⟨toSection V R r F (0, φ n) x, (h.re_toSection (hφ.1 n) x).1,
      (h.re_toSection (hφ.1 n) x).2⟩)
        ((MetricBundle.isSmooth_restrict _).2 (h.isSmooth_toSection (hφ.1 n)))
  have h1 (n : ℕ) : pairNormSq V G A₀ 0 (perturbedHessian V G f (A₀ + ψ n) (0, φ n)) =
      ‖S.hessian (h.isConnection_toForm (hA n)) (s n)‖ₑ ^ 2 := by
    rw [← lintegral_enorm_sq]
    exact h.pairNormSq_zero ((MetricBundle.isSmooth_restrict _).1
      (S.hessian (h.isConnection_toForm (hA n)) (s n)).isSmooth) fun x hx =>
        h.coe_hessian hS (hA n) (h.isConnection_toForm (hA n)) (hφ.1 n) (s := s n) rfl hx
  simp only [h1] at h0
  have h2 : ∀ᶠ n in atTop, ∫⁻ x, ‖toForm V R r F (φ n) x‖ₑ ^ 2 ∂T.volume ≤
      ENNReal.ofReal c⁻¹ ^ 2 * ‖S.hessian (h.isConnection_toForm (hA n)) (s n)‖ₑ ^ 2 := by
    filter_upwards [h.eventually_norm_gradient_toForm_le hS hk hψ (hB.2 ψ hψ) hδ] with n hn
    rw [← add_sub_cancel_left A₀ (ψ n)] at hn
    have h3 := hgap _ (h.isConnection_toForm (hA n)) hn (s n)
    rw [mul_comm, ← le_div_iff₀ hc, div_eq_inv_mul] at h3
    have h4 : ‖s n‖ₑ ≤ ENNReal.ofReal c⁻¹ * ‖S.hessian (h.isConnection_toForm (hA n)) (s n)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h3
    refine le_trans (lintegral_mono fun x => ?_) ((lintegral_enorm_sq (s n)).trans_le
      ((pow_le_pow_left' h4 2).trans_eq (mul_pow _ _ _)))
    exact pow_le_pow_left' (enorm_le_iff_norm_le.2 (WithLp.norm_snd_le _ _)) 2
  have h3 : Tendsto (fun n => ∫⁻ x, ‖toForm V R r F (φ n) x‖ₑ ^ 2 ∂T.volume) atTop (𝓝 0) := by
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c⁻¹ ^ 2) h0 (.inr (by finiteness))
    rw [mul_zero] at h4
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (.of_forall fun _ => zero_le) h2
  have h4 (x : X) : b' x = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨n, hn, hn'⟩ := ((hb' _ (half_pos hε)).and (F.forms.eventually_norm_le
      (fun n => (h.isConnection_toForm_of_isFormLimit hφ n).2.1)
        (fun _ => h.eventually_norm_toForm_sub_le hk hφ) h3 (half_pos hε))).exists
    have h5 := norm_sub_norm_le (b' x) (toForm V R r F (φ n) x)
    rw [norm_sub_rev] at h5
    linarith [hn x, hn' x]
  filter_upwards [hb] with p hp hV i
  obtain ⟨x, hx⟩ := h.subset_range hV
  rw [hp hV, ← hx, h.ofForm_apply i (hx ▸ hV)]
  simp [h4]

/-- **Critical points of class `L²_k` are smooth** after gauge transformations. -/
theorem exists_gaugeTransform_mem_criticalSet (h : IsSphere V G A₀ R F r)
    (hS : IsTermOf V R r G A₀ f S) (hk : 3 ≤ k) (hB : B ∈ sobolevCriticalSet V G A₀ f k) :
    ∃ A : Form, (∀ a, ContinuousOn (A a) V) ∧ (∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V →
      ∀ a, B a (toQuaternion p.2) = A a (toQuaternion p.2)) ∧ ∃ u : ℍ[ℝ] → ℍ[ℝ],
        ContDiffOn ℝ 1 (fun x => u (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} ∧ (∀ x ∈ V, ‖u x‖ = 1) ∧
          ∃ β ∈ criticalSet V G A₀ f, ∀ a, ∀ x ∈ V, gaugeTransform u A a x = β a x := by
  obtain ⟨ψ, hψ⟩ := hB.1
  obtain ⟨b, hb, hBb⟩ := h.exists_tendsto_toForm (F := F) hk hψ
  have hA (n : ℕ) := h.isConnection_toForm_of_isFormLimit hψ n
  obtain ⟨a, ha, hlim⟩ := S.exists_isCritical (l := hyperfilter ℕ) (fun n => (hA n).2) fun ε hε =>
    Nat.hyperfilter_le_atTop (h.eventually_norm_gradient_toForm_le hS hk hψ (hB.2 ψ hψ) hε)
  have h1 (j : ℕ) : ∃ n, (∀ x, ‖toForm V R r F (ψ n) x - b x‖ ≤ 1 / ((j : ℝ) + 1)) ∧
      ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g (toForm V R r F (ψ n)) x - a x‖ ≤
        1 / ((j : ℝ) + 1) :=
    (Filter.Eventually.and (Nat.hyperfilter_le_atTop (hb (1 / ((j : ℝ) + 1)) (by positivity)))
      (hlim (1 / ((j : ℝ) + 1)) (by positivity))).exists
  choose n hn g hg hga using h1
  choose g' hg' _ hgA using fun j => h.exists_gaugeTransform_eq (hg j)
  obtain ⟨m, hm, hmab⟩ := h.exists_norm_ofForm_sub_le
  have hψb {n : ℕ} {ε : ℝ} (hn : ∀ x, ‖toForm V R r F (ψ n) x - b x‖ ≤ ε) (i : Fin 3) (q : ℍ[ℝ])
      (hq : q ∈ V) : ‖(A₀ + ψ n) i q - (A₀ + ofForm V R r b) i q‖ ≤ m q * ε := by
    have h2 := hmab _ _ _ hn i q hq
    rw [h.ofForm_toForm _ _ hq] at h2
    rwa [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
  have h1 (i : Fin 3) := SmoothOn.continuousOn (h.smoothOn i) h.subset_sphere
  have h2 (i : Fin 3) : ContinuousOn ((A₀ + ofForm V R r b) i) V :=
    (h1 i).add (h.continuousOn_ofForm (fun ε hε =>
      have ⟨n, hn⟩ := (hb ε hε).exists
      ⟨_, (hA n).2, hn⟩) i)
  have h3 (i : Fin 3) : ContinuousOn ((A₀ + ofForm V R r a) i) V :=
    (h1 i).add (h.continuousOn_ofForm (fun ε hε => ⟨a, ha.1, fun x => by simpa using hε.le⟩) i)
  have h4 (j : ℕ) (i : Fin 3) (q : ℍ[ℝ]) (hq : q ∈ V) := hgA j _ (hA (n j)).1 i q hq
  simp only [add_sub_cancel_left] at h4
  obtain ⟨u, hu, hu1, huA⟩ := exists_gaugeTransform_limit h.isReading.isOpen h.eq_inter_sphere hm
    tendsto_one_div_add_atTop_nhds_zero_nat h2 (fun j => hψb (hn j)) h3 (fun j i q hq => by
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
      exact hmab _ _ _ (hga j) i q hq) hg' h4
  refine ⟨A₀ + ofForm V R r b, h2, ?_, u, hu, hu1, _, h.add_ofForm_mem_criticalSet hS ha, huA⟩
  filter_upwards [hBb] with p hp hV i
  rw [Pi.add_apply, Pi.add_apply, ← hp hV i, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

/-- **Critical points of class `L²_k` are irreducible** if the smooth ones are. -/
theorem isSobolevIrreducible (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hk : 3 ≤ k) (hi : ∀ β ∈ criticalSet V G A₀ f, IsIrreducible V β)
    (hB : B ∈ sobolevCriticalSet V G A₀ f k) : IsSobolevIrreducible V B := by
  intro g hg hg1 hgB
  obtain ⟨A, hA, hBA, u, hu, hu1, β, hβ, huA⟩ := h.exists_gaugeTransform_mem_criticalSet hS hk hB
  have hβ' (i : Fin 3) : SmoothOn (β i) V := by
    have h1 := (h.smoothOn i).add (hβ.1.2.1 i)
    exact h1.congr fun x _ => (add_sub_cancel _ _).symm
  refine eq_one_or_eq_neg_one_of_gaugeTransform_eq h.isReading.isOpen h.eq_inter_sphere hu hu1 hg
    hg1 hβ' (hi β hβ) huA fun a => eqOn_of_ae_cylinderMeasure h.isReading.isOpen h.subset_sphere
      (continuousOn_gaugeTransform h.isReading.isOpen h.subset_sphere hg hg1 (hA a)) (hA a) ?_
  filter_upwards [hgB, hBA] with p h1 h2 hp
  rw [← h2 hp, ← h1 hp, gaugeTransform, gaugeTransform, h2 hp]

/-- **All critical points are non-degenerate and irreducible** in the space `L²_k` exactly if the
smooth ones are. -/
theorem forall_mem_criticalSet_iff (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hk : 3 ≤ k) :
    (∀ β ∈ criticalSet V G A₀ f, HasInjectiveHessian V G A₀ f β ∧ IsIrreducible V β) ↔
      ∀ B ∈ sobolevCriticalSet V G A₀ f k,
        IsSobolevNondegenerate V G A₀ f k B ∧ IsSobolevIrreducible V B := by
  refine ⟨fun h1 B hB => ⟨h.isSobolevNondegenerate hS hk (h.isRegular hS fun β hβ =>
    (h1 β hβ).1) hB, h.isSobolevIrreducible hS hk (fun β hβ => (h1 β hβ).2) hB⟩, fun h1 β hβ => ?_⟩
  obtain ⟨h2, h3⟩ := h1 β (h.criticalSet_subset_sobolevCriticalSet hS hk hβ)
  have h4 : IsIrreducible V β := fun g hg h4 => h3 g (hg.1.of_le (by simp)) hg.2
    (.of_forall fun p hp a => h4 a _ hp)
  exact ⟨h.hasInjectiveHessian_of_isSobolevNondegenerate hS hβ h4 h2, h4⟩

end FurtherProofs.Orbifold.IsSphere
