/-
Obstructions cannot concentrate where the limit of instantons is regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Bubbling
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.LocalGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Open
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.SlowCutoff

/-!
# Obstructions near regular limits

Solutions on a cylinder converge to an instanton after they are cut off near finitely many points
and far out.  If the instanton is regular, then obstructions at the solutions tend to zero in the
mean during bounded times.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.tendsto_lintegral_obstruction`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

open QuaternionBundle (cutForm conjForm)

/-- The inequality of Hölder for two functions. -/
private theorem lintegral_mul_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hf hg).trans_eq ?_
  simp [eLpNorm_eq_lintegral_rpow_enorm_toReal]

/-- The inequality of Hölder for the errors. -/
theorem lintegral_mul_le_of_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : ℝ≥0∞}
    {f g d d' e Y : X → ℝ≥0∞} {Q R : Set X} (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hf : Measurable f) (hg : Measurable g) (hd : Measurable d) (hd' : Measurable d')
    (hY : Measurable Y) (h : ∀ x, e x ≤ 4 * Q.indicator (fun x => κ + Y x) x * g x +
      R.indicator (fun x => d x + d' x) x) :
    ∫⁻ x, f x * e x ∂μ ≤ 4 * (κ * eLpNorm f 2 (μ.restrict Q) * eLpNorm g 2 μ +
      eLpNorm Y 2 μ * eLpNorm f 4 (μ.restrict Q) * eLpNorm g 4 μ) +
        eLpNorm f 2 (μ.restrict R) * (eLpNorm d 2 μ + eLpNorm d' 2 μ) := by
  have h1 (x : X) : f x * e x ≤ Q.indicator (fun x => 4 * (κ * (f x * g x) + Y x * (f x * g x))) x +
      R.indicator (fun x => f x * (d x + d' x)) x := by
    refine (mul_le_mul_right (h x) _).trans ?_
    by_cases hxQ : x ∈ Q <;> by_cases hxR : x ∈ R <;> simp only [indicator_of_mem,
      indicator_of_notMem, hxQ, hxR, not_false_eq_true] <;> ring_nf <;> rfl
  have h2 {s : Set X} {k : X → ℝ≥0∞} (p : ℝ≥0∞) : eLpNorm k p (μ.restrict s) ≤ eLpNorm k p μ :=
    eLpNorm_mono_measure k Measure.restrict_le_self
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_indicator hQ, lintegral_indicator hR,
    lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_const_mul _ (by fun_prop)]
  refine add_le_add (mul_le_mul_right (add_le_add ?_ ?_) _) ?_
  · rw [mul_assoc]
    exact mul_le_mul_right ((lintegral_mul_le hf.aemeasurable hg.aemeasurable).trans
      (mul_le_mul_right (h2 2) _)) _
  · rw [mul_assoc]
    exact (lintegral_mul_le hY.aemeasurable (hf.mul hg).aemeasurable).trans (mul_le_mul' (h2 2)
      ((PropertyP.eLpNorm_mul_le_two hf.aemeasurable hg.aemeasurable).trans
        (mul_le_mul_right (h2 4) _)))
  · exact (lintegral_mul_le hf.aemeasurable (hd.add hd').aemeasurable).trans (mul_le_mul_right
      ((h2 2).trans (eLpNorm_add_le hd.aestronglyMeasurable hd'.aestronglyMeasurable one_le_two)) _)

/-- A vector which is almost orthogonal to the range of an operator near one with a bounded right
inverse is small. -/
theorem norm_le_of_abs_inner_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {D D' : X →L[ℝ] Y} {p : Y} {x : X} {K e c : ℝ}
    (hx : D x = p) (hxK : ‖x‖ ≤ K * ‖p‖) (he : ‖D - D'‖ ≤ e) (hK : K * e ≤ 1 / 2)
    (h : |⟪p, D' x⟫| ≤ c * ‖x‖) (hc : 0 ≤ c) (hK0 : 0 ≤ K) : ‖p‖ ≤ 2 * K * c := by
  have h0 := norm_nonneg p
  have h1 : ‖p‖ * ‖p‖ = ⟪p, (D - D') x⟫ + ⟪p, D' x⟫ := by
    rw [← inner_add_right, sub_apply, sub_add_cancel, hx,
      real_inner_self_eq_norm_mul_norm]
  have h2 : ⟪p, (D - D') x⟫ ≤ ‖p‖ * (e * (K * ‖p‖)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (((D - D').le_of_opNorm_le he x).trans
      (mul_le_mul_of_nonneg_left hxK ((norm_nonneg _).trans he))) h0)
  have h3 : ⟪p, D' x⟫ ≤ c * (K * ‖p‖) :=
    (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hxK hc))
  by_contra! h4
  have h5 : 0 < ‖p‖ := h4.trans_le' (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hK (mul_nonneg h0 h0), mul_lt_mul_of_pos_left h4 h5]

/-- Long slabs consist of short ones. -/
theorem apply_slab_le {N : Type*} {Φ : Set (ℝ × N) → ℝ≥0∞} (hΦ : Monotone Φ)
    (h : ∀ s t, Φ (s ∪ t) ≤ Φ s + Φ t) {c : ℝ≥0∞} {r : ℝ}
    (hc : ∀ t : ℝ, Φ (Icc t (t + 1) ×ˢ univ) ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    Φ (Icc r (r + k) ×ˢ univ) ≤ k * c := by
  induction k, hk using Nat.le_induction with
  | base => simpa using hc r
  | succ k hk ih =>
    refine (hΦ (b := Icc r (r + k) ×ˢ univ ∪ Icc (r + k) (r + k + 1) ×ˢ univ) ?_).trans
      ((h _ _).trans ((add_le_add ih (hc _)).trans_eq ?_))
    · rw [← union_prod]
      refine prod_mono_left fun t ht => ?_
      push_cast at ht
      rcases le_total t (r + k) with h1 | h1
      · exact .inl ⟨ht.1, h1⟩
      · exact .inr ⟨h1, by linarith [ht.2]⟩
    · push_cast
      ring

/-- The norm in `L²`. -/
private theorem eLpNorm_two_sq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] (f : X → V)
    (μ : Measure X) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero (f := f) (μ := μ)

/-- Obstructions on long slabs. -/
theorem eLpNorm_two_slab_le {N V : Type*} [MeasurableSpace N] [NormedAddCommGroup V]
    {ψ : ℝ × N → V} {μ : Measure (ℝ × N)}
    (h : ∀ t : ℝ, ∫⁻ p in Icc t (t + 1) ×ˢ univ, ‖ψ p‖ₑ ^ 2 ∂μ ≤ 1) {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    eLpNorm ψ 2 (μ.restrict (Icc r (r + (k ^ 2 : ℕ)) ×ˢ univ)) ≤ k := by
  have h1 := apply_slab_le (Φ := fun s => ∫⁻ p in s, ‖ψ p‖ₑ ^ 2 ∂μ) (r := r)
    (fun s t hst => lintegral_mono_set hst) (fun s t => lintegral_union_le _ _ _) h
    (Nat.one_le_pow 2 k hk)
  simp only [← eLpNorm_two_sq, mul_one, Nat.cast_pow] at h1
  exact_mod_cast (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1

/-- The constants. -/
theorem exists_constants (K K' D C C' V : ℝ≥0) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ (δ ε : ℝ≥0) (m : ℕ), 1 ≤ m ∧ 0 < ε ∧
      ((2 * K * (3 * δ) : ℝ≥0) : ℝ≥0∞) ^ 2 + (δ : ℝ≥0∞) ^ 2 ≤ η ∧
      4 * (D / m ^ 2 * (2 * m)) ≤ δ ∧ 4 * (ε * ((2 * m) ^ 2 * C') * C) ≤ δ ∧
        (2 * K' + 1) * ((2 * m) ^ 2 * C' * (ε * V) ^ (1 / 4 : ℝ)) ≤ δ := by
  obtain ⟨δ, hδ, hδη⟩ : ∃ δ : ℝ≥0, 0 < δ ∧
      ((2 * K * (3 * δ) : ℝ≥0) : ℝ≥0∞) ^ 2 + (δ : ℝ≥0∞) ^ 2 ≤ η := by
    have h : Continuous fun δ : ℝ≥0 =>
        ((2 * K * (3 * δ) : ℝ≥0) : ℝ≥0∞) ^ 2 + (δ : ℝ≥0∞) ^ 2 := by fun_prop
    have h1 := (h.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_le_const hη).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (8 * D / δ + 1)
  have hm1 : 1 ≤ m := by exact_mod_cast le_add_self.trans hm
  have h : Continuous fun ε : ℝ≥0 => 4 * (ε * ((2 * m) ^ 2 * C') * C) +
      (2 * K' + 1) * ((2 * m) ^ 2 * C' * (ε * V) ^ (1 / 4 : ℝ)) := by
    have h1 : Continuous fun x : ℝ≥0 => x ^ (1 / 4 : ℝ) :=
      NNReal.continuous_rpow_const (by norm_num)
    have h2 : Continuous fun ε : ℝ≥0 => (ε * V) ^ (1 / 4 : ℝ) := h1.comp (by fun_prop)
    fun_prop
  have h1 := (h.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨ε, h2, h3⟩ := ((h1.eventually_le_const hδ).and self_mem_nhdsWithin).exists
  refine ⟨δ, ε, m, hm1, h3, hδη, ?_, le_self_add.trans h2, le_add_self.trans h2⟩
  have h4 : 8 * D / δ ≤ m := le_self_add.trans hm
  have h5 : (0 : ℝ≥0) < m := by exact_mod_cast hm1
  have h6 : 4 * (D / m ^ 2 * (2 * m)) = 8 * D / m := by
    field_simp
    ring
  rw [h6, div_le_iff₀ h5, mul_comm δ]
  rwa [div_le_iff₀ hδ] at h4

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A B a ψ : ℝ × N → FormSpace} {w : ℝ × N → ℍ[ℝ]} {Z Z₀ : Set (ℝ × N)} {θ : ℝ × N → ℝ}
  {J : Set ℝ} {Y : ℝ × N → ℝ≥0∞} {L : ℝ} {κ ε : ℝ≥0∞}

/-- The linearised equations at the two connections. -/
private theorem enorm_cutForm_sub_le (h : F.cylinder.IsTransformOff Z w A B)
    (hθ : IsSlowCutoff T Z₀ L κ ε θ J Y) (hθZ : Disjoint (tsupport θ) Z)
    (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a) (p : ℝ × N) :
    ‖cutForm θ w (F.cylinder.deformation B a + S.line.deriv B a) p -
      (F.cylinder.deformation A (cutForm θ w a) p + S.line.deriv A (cutForm θ w a) p)‖ₑ ≤
      4 * (Icc (-(2 * L)) (2 * L) ×ˢ univ).indicator (fun p => κ + Y p) p * ‖a p‖ₑ +
        (J ×ˢ univ).indicator (fun p => ‖S.line.deriv B a p‖ₑ +
          ‖S.line.deriv A (cutForm θ w a) p‖ₑ) p := by
  obtain ⟨t, x⟩ := p
  rw [QuaternionBundle.cutForm_add, add_sub_add_comm]
  refine (enorm_add_le _ _).trans (add_le_add (h.enorm_cutForm_deformation_sub_le hθ.contMDiff
    hθZ ha (hθ.enorm_frameDeriv_le_indicator _)) ?_)
  by_cases ht : t ∈ J
  · rw [indicator_of_mem (show (t, x) ∈ J ×ˢ (univ : Set N) from ⟨ht, mem_univ _⟩)]
    refine (enorm_sub_le).trans (add_le_add ?_ le_rfl)
    refine enorm_le_iff_norm_le.2 ((QuaternionBundle.norm_cutForm (fun h0 => ?_) _).trans_le ?_)
    · exact h.norm_eq (disjoint_left.1 hθZ (subset_tsupport _ h0))
    · exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.2 ⟨by linarith [(hθ.mem_Icc (t, x)).1], (hθ.mem_Icc _).2⟩)
  · rw [S.cutForm_line_deriv h hθ.contMDiff hθZ hA ha (hθ.eq_of_notMem ht), sub_self, enorm_zero]
    exact zero_le

/-- The linearised equation carries forms with compact support to square integrable ones. -/
private theorem memLp_deformation_add (hA : F.cylinder.IsConnection A)
    (ha : F.cylinder.IsConnection a) (hac : HasCompactSupport a) :
    MemLp (F.cylinder.deformation A a + S.line.deriv A a) 2 T.cylinder.volume := by
  have h1 : F.cylinder.values.IsSmooth (F.cylinder.deformation A a) := MetricBundle.isSmooth_iff.2
    fun p => QuaternionBundle.isSmoothAt_deformation (hA.1.isSmoothAt p) (ha.1.isSmoothAt p)
  refine (h1.memLp 2 (hac.mono' fun p hp => ?_)).add
    ⟨(S.line.isSmooth_deriv hA ha).stronglyMeasurable.aestronglyMeasurable,
      (eLpNorm_line_deriv_le hA ha).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (ha.1.memLp 2 hac).eLpNorm_lt_top)⟩
  by_contra h
  exact hp (QuaternionBundle.deformation_eq_zero A (notMem_tsupport_iff_eventuallyEq.1 h))

/-- The pairing of an obstruction with the linearised equation at the other connection. -/
private theorem enorm_integral_le (hψ : S.line.IsObstruction A ψ)
    (h : F.cylinder.IsTransformOff Z w A B) (hθ : IsSlowCutoff T Z₀ L κ ε θ J Y)
    (hθZ : Disjoint (tsupport θ) Z) (hA : F.cylinder.IsConnection A)
    (hB : F.cylinder.IsConnection B) (ha : F.cylinder.IsConnection a) (hac : HasCompactSupport a)
    (hi : Integrable (fun x => ⟪ψ x, cutForm θ w (F.cylinder.deformation B a + S.line.deriv B a) x⟫)
      T.cylinder.volume) :
    ‖∫ x, ⟪ψ x, cutForm θ w (F.cylinder.deformation B a + S.line.deriv B a) x⟫
      ∂T.cylinder.volume‖ₑ ≤ 4 * (κ *
        eLpNorm ψ 2 (T.cylinder.volume.restrict (Icc (-(2 * L)) (2 * L) ×ˢ univ)) *
          eLpNorm a 2 T.cylinder.volume + ε *
        eLpNorm ψ 4 (T.cylinder.volume.restrict (Icc (-(2 * L)) (2 * L) ×ˢ univ)) *
          eLpNorm a 4 T.cylinder.volume) + 2 * S.majorant.bound *
        eLpNorm ψ 2 (T.cylinder.volume.restrict (J ×ˢ univ)) * eLpNorm a 2 T.cylinder.volume := by
  have ha' := h.isConnection_cutForm hθ.contMDiff hθZ ha
  have hle (x : ℝ × N) : ‖cutForm θ w a x‖ ≤ ‖a x‖ := by
    refine (QuaternionBundle.norm_cutForm (fun h0 => ?_) _).trans_le ?_
    · exact h.norm_eq (disjoint_left.1 hθZ (subset_tsupport _ h0))
    · exact mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.2 ⟨by linarith [(hθ.mem_Icc x).1], (hθ.mem_Icc x).2⟩)
  have hac' : HasCompactSupport (cutForm θ w a) := hac.mono fun x hx h0 =>
    hx (norm_le_zero_iff.1 ((hle x).trans_eq (by rw [h0, norm_zero])))
  have hV := memLp_deformation_add (S := S) hA ha' hac'
  have i2 : Integrable (fun x => ⟪ψ x, F.cylinder.deformation A (cutForm θ w a) x +
      S.line.deriv A (cutForm θ w a) x⟫) T.cylinder.volume :=
    (hψ.memLp.norm.integrable_mul hV.norm).mono' (hψ.memLp.1.inner hV.1)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have h1 := (integral_sub hi i2).trans (congrArg (_ - ·) (hψ.integral_eq_zero ha' hac'))
  rw [sub_zero] at h1
  rw [← h1]
  have hm {v : ℝ × N → FormSpace} (hv : F.cylinder.values.IsSmooth v) :
      Measurable fun x => ‖v x‖ₑ := hv.stronglyMeasurable.enorm
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono fun x => ?_).trans
    ((lintegral_mul_le_of_le (f := fun x => ‖ψ x‖ₑ) (e := fun x => _)
      (measurableSet_Icc.prod .univ) (hθ.measurableSet.prod .univ) (hm hψ.isSmooth)
      ha.1.stronglyMeasurable.enorm (hm (S.line.isSmooth_deriv hB ha))
      (hm (S.line.isSmooth_deriv hA ha')) hθ.measurable
      (enorm_cutForm_sub_le h hθ hθZ hA ha)).trans ?_))
  · rw [← inner_sub_right, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  · simp only [eLpNorm_enorm]
    refine add_le_add (mul_le_mul_right (add_le_add le_rfl ?_) _) ?_
    · exact mul_le_mul_left (mul_le_mul_left hθ.eLpNorm_le _) _
    · have h2 : eLpNorm (cutForm θ w a) 2 T.cylinder.volume ≤ eLpNorm a 2 T.cylinder.volume :=
        eLpNorm_mono hle
      refine (mul_le_mul_right (add_le_add (eLpNorm_line_deriv_le hB ha)
        ((eLpNorm_line_deriv_le hA ha').trans (mul_le_mul_right h2 _))) _).trans_eq ?_
      ring

/-- **Obstructions are almost orthogonal** to the range of the linearised equation at the other
connection, after they are cut off. -/
private theorem abs_inner_sliceDeriv_le (hψ : S.line.IsObstruction A ψ)
    (h : F.cylinder.IsTransformOff Z w A B) (hθ : IsSlowCutoff T Z₀ L κ ε θ J Y)
    (hθZ : Disjoint (tsupport θ) Z) (hA : F.cylinder.IsConnection A)
    (hB : F.cylinder.IsConnection B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) {C : ℝ≥0}
    (hC : F.cylinder.imaginaryForms.IsEmbedded C) {p : Lp (ImaginaryForm 4) 2 T.cylinder.volume}
    (hp : ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = θ x • conjForm w ψ x) {c : ℝ≥0}
    (hc : 4 * (κ * eLpNorm ψ 2 (T.cylinder.volume.restrict (Icc (-(2 * L)) (2 * L) ×ˢ univ)) +
      ε * eLpNorm ψ 4 (T.cylinder.volume.restrict (Icc (-(2 * L)) (2 * L) ×ˢ univ)) * C) +
        2 * S.majorant.bound * eLpNorm ψ 2 (T.cylinder.volume.restrict (J ×ˢ univ)) ≤ c)
    (K : F.cylinder.imaginaryForms.jets) : |⟪p, S.line.sliceDeriv hB hb hC 0 K⟫| ≤ c * ‖K‖ := by
  refine MetricBundle.jets_induction (P := fun K => |⟪p, S.line.sliceDeriv hB hb hC 0 K⟫| ≤ c * ‖K‖)
    (isClosed_le (by fun_prop) (by fun_prop)) (fun K u hu hK => ?_) K
  have ha : F.cylinder.IsConnection fun y => toForm (u y) :=
    QuaternionBundle.isConnection_toForm hK.isSmooth
  have hac : HasCompactSupport fun y => toForm (u y) := hu.comp_left (map_zero toForm)
  have h1 : ∀ᵐ x ∂T.cylinder.volume, ⟪p x, S.line.sliceDeriv hB hb hC 0 K x⟫ =
      ⟪ψ x, cutForm θ w (F.cylinder.deformation B (fun y => toForm (u y)) +
        S.line.deriv B fun y => toForm (u y)) x⟫ := by
    filter_upwards [hp, S.line.toForm_sliceDeriv hB hb hC hK] with x h2 h3
    rw [← toForm.inner_map_map, h2, h3]
    refine QuaternionBundle.inner_smul_conjForm (fun h0 => ?_) ψ (F.cylinder.deformation B
      (fun y => toForm (u y)) + S.line.deriv B fun y => toForm (u y))
    exact h.norm_eq (disjoint_left.1 hθZ (subset_tsupport _ h0))
  have h2 := enorm_integral_le hψ h hθ hθZ hA hB ha hac ((L2.integrable_inner _ _).congr h1)
  rw [← integral_congr_ae h1, ← L2.inner_def] at h2
  have h3 (q : ℝ≥0∞) : eLpNorm (fun y => toForm (u y)) q T.cylinder.volume =
      eLpNorm (F.cylinder.imaginaryForms.jetValue K) q T.cylinder.volume := by
    refine eLpNorm_congr_norm_ae (hK.fst_ae_eq.mono fun x hx => ?_)
    rw [toForm.norm_map, ← hx]
    rfl
  have h4 : eLpNorm (fun y => toForm (u y)) 2 T.cylinder.volume ≤ ‖K‖ₑ := by
    rw [h3, ← Lp.enorm_def]
    exact enorm_le_iff_norm_le.2 (MetricBundle.norm_jetValue_le K)
  have h5 : eLpNorm (fun y => toForm (u y)) 4 T.cylinder.volume ≤ C * ‖K‖ₑ := (h3 4).trans_le (hC K)
  have h6 : ‖⟪p, S.line.sliceDeriv hB hb hC 0 K⟫‖ₑ ≤ ((c * ‖K‖₊ : ℝ≥0) : ℝ≥0∞) := by
    refine h2.trans ((add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right h4 _)
      (mul_le_mul_right h5 _)) _) (mul_le_mul_right h4 _)).trans ?_)
    rw [ENNReal.coe_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_left hc _)
    rw [enorm_eq_nnnorm]
    ring
  exact NNReal.coe_le_coe.2 (enorm_le_coe.1 h6)

omit [I.Boundaryless] [T2Space N] [CompactSpace N] in
/-- An obstruction is small if it is almost orthogonal to the range of the linearised equation at a
regular connection, after it is cut off. -/
private theorem lintegral_unit_slab_le {D D' : F.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.cylinder.volume} {K c : ℝ≥0} {e : ℝ}
    (hinv : ∀ p, ∃ x, D x = p ∧ ‖x‖ ≤ K * ‖p‖) (he : ‖D - D'‖ ≤ e) (hKe : K * e ≤ 1 / 2)
    (hψ : F.cylinder.values.IsSmooth ψ) (hψ2 : MemLp ψ 2 T.cylinder.volume)
    (hψ0 : ∀ x i, (ψ x i).re = 0) (h : F.cylinder.IsTransformOff Z w A B)
    (hθ : IsSlowCutoff T Z₀ L κ ε θ J Y) (hθZ : Disjoint (tsupport θ) Z)
    (hD' : ∀ p : Lp (ImaginaryForm 4) 2 T.cylinder.volume,
      (∀ᵐ x ∂T.cylinder.volume, toForm (p x) = θ x • conjForm w ψ x) →
        ∀ x, |⟪p, D' x⟫| ≤ c * ‖x‖) :
    ∫⁻ p in Icc 0 1 ×ˢ univ, ‖ψ p‖ₑ ^ 2 ∂T.cylinder.volume ≤ ((2 * K * c : ℝ≥0) : ℝ≥0∞) ^ 2 +
      eLpNorm ψ 2 (T.cylinder.volume.restrict (J ×ˢ univ)) ^ 2 := by
  have hw {x : ℝ × N} (h0 : θ x ≠ 0) : ‖w x‖ = 1 :=
    h.norm_eq (disjoint_left.1 hθZ (subset_tsupport _ h0))
  set φ : ℝ × N → FormSpace := fun x => θ x • conjForm w ψ x
  have h1 : F.cylinder.values.IsSmooth φ := h.isSmooth_smul_conjForm hθ.contMDiff hθZ hψ
  have h2 : MemLp φ 2 T.cylinder.volume := hψ2.mono h1.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all _ fun x => (QuaternionBundle.norm_smul_conjForm hw ψ).trans_le
      (mul_le_of_le_one_left (norm_nonneg _)
        (abs_le.2 ⟨by linarith [(hθ.mem_Icc x).1], (hθ.mem_Icc x).2⟩)))
  have hre (x : ℝ × N) : toForm (imaginaryPart (φ x)) = φ x := toForm_imaginaryPart fun i => by
    by_cases h0 : θ x = 0
    · simp [φ, h0]
    · have h3 : w x ≠ 0 := norm_ne_zero_iff.1 (hw h0 ▸ one_ne_zero)
      have h4 : ((w x)⁻¹ * ψ x i * w x).re = 0 := by
        rw [PropertyP.re_mul_comm, mul_inv_cancel_left₀ h3, hψ0]
      simp [φ, conjForm, h4]
  have h3 := imaginaryPart.comp_memLp' h2
  have hp : ∀ᵐ x ∂T.cylinder.volume, toForm (h3.toLp _ x) = φ x := by
    filter_upwards [h3.coeFn_toLp] with x hx
    rw [hx, Function.comp_apply, hre]
  obtain ⟨x, hx, hxK⟩ := hinv (h3.toLp _)
  have h4 := norm_le_of_abs_inner_le hx hxK he hKe (hD' _ hp x) c.2 K.2
  have h4' : ‖h3.toLp _‖ₑ ≤ (2 * K * c : ℝ≥0) :=
    enorm_le_coe.2 (NNReal.coe_le_coe.1 (h4.trans_eq (by push_cast; rfl)))
  have h5 : eLpNorm φ 2 T.cylinder.volume ≤ (2 * K * c : ℝ≥0) := by
    refine le_trans (le_of_eq ?_) h4'
    rw [Lp.enorm_toLp]
    exact eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      rw [Function.comp_apply, ← toForm.norm_map, hre])
  have hm : MeasurableSet ((Icc 0 1 \ J) ×ˢ (univ : Set N)) :=
    (measurableSet_Icc.diff hθ.measurableSet).prod .univ
  refine (lintegral_mono_set (t := (Icc 0 1 \ J) ×ˢ univ ∪ J ×ˢ univ) ?_).trans
    ((lintegral_union_le _ _ _).trans (add_le_add ?_ (eLpNorm_two_sq _ _).ge))
  · rw [← union_prod, sdiff_union_self]
    exact prod_mono_left subset_union_left
  · refine le_trans ?_ (pow_le_pow_left₀ zero_le h5 2)
    rw [eLpNorm_two_sq]
    refine le_trans (le_of_eq (setLIntegral_congr_fun hm fun x hx => ?_))
      (setLIntegral_le_lintegral _ _)
    have h6 : θ x = 1 := hθ.eq_one hx.1 x.2
    have h7 : ‖φ x‖ = ‖ψ x‖ := by
      rw [QuaternionBundle.norm_smul_conjForm hw ψ, h6, abs_one, one_mul]
    show ‖ψ x‖ₑ ^ 2 = ‖φ x‖ₑ ^ 2
    rw [enorm_eq_iff_norm_eq.2 h7]

/-- **Obstructions are bounded in `L⁴` on long slabs.** -/
private theorem exists_eLpNorm_four_slab_le (S : SliceTerm F) {ι : Type*} [Fintype ι]
    (R : ι → SliceTerm F) : ∃ C : ℝ≥0, ∀ (c : ι → ℝ) (A ψ : ℝ × N → FormSpace), ‖c‖ ≤ 1 →
      (S + combination R c).IsSolutionOn univ A → (S + combination R c).line.IsObstruction A ψ →
      (∀ t : ℝ, ∫⁻ p in Icc t (t + 1) ×ˢ univ, ‖ψ p‖ₑ ^ 2 ∂T.cylinder.volume ≤ 1) →
      ∀ (r : ℝ) (k : ℕ), 1 ≤ k →
        eLpNorm ψ 4 (T.cylinder.volume.restrict (Icc r (r + k) ×ˢ univ)) ≤ k * C := by
  obtain ⟨K, hK⟩ := exists_add_combination_bound_le R S
  obtain ⟨C, hC⟩ := exists_eLpNorm_four_le F K
  refine ⟨C * 2, fun c A ψ hc hA hψ h r k hk => ?_⟩
  refine apply_slab_le (Φ := fun s => eLpNorm ψ 4 (T.cylinder.volume.restrict s))
    (fun s t hst => eLpNorm_mono_measure _ (Measure.restrict_mono hst le_rfl))
    (fun s t => PropertyP.eLpNorm_restrict_union_le (by norm_num) (by simp) ψ s t) (fun t => ?_) hk
  refine (hC _ A ψ (hK c hc).1 (hK c hc).2 hA hψ t).trans ?_
  rw [ENNReal.coe_mul]
  refine mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono
    (prod_mono_left (Icc_subset_Icc_right ?_)) le_rfl)).trans
      (eLpNorm_two_slab_le h one_le_two (t - 1))) _
  push_cast
  linarith

end Estimate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {τ : ℝ × N → ℝ} {S : SliceTerm F} {ι : Type*}
  [Fintype ι] {R : ι → SliceTerm F}

/-- **Obstructions cannot stay where the limit is regular.** -/
theorem tendsto_lintegral_obstruction [ConnectedSpace N] (hS : S.IsRegular) (hτ : Continuous τ)
    {κ : Type*} {l : Ultrafilter κ} {c : κ → ι → ℝ} (hc : Tendsto c l (𝓝 0))
    {A ψ : κ → ℝ × N → FormSpace} {𝓑 : Set (ℝ × N → FormSpace)} {ε : ℝ} {Z : Set (ℝ × N)}
    {B : ℝ × N → FormSpace} (hB : S.line.IsBubbleLimit τ 𝓑 ε l A Z B) (hB' : S.IsInstanton B)
    (hBr : S.IsRegularWith ∅ B) (hA : ∀ n, (S + combination R (c n)).IsSolutionOn univ (A n))
    (hψ : ∀ n, (S + combination R (c n)).line.IsObstruction (A n) (ψ n))
    (h1 : ∀ n t, ∫⁻ p in Icc t (t + 1) ×ˢ univ, ‖ψ n p‖ₑ ^ 2 ∂T.cylinder.volume ≤ 1) :
    Tendsto (fun n => ∫⁻ p in Icc 0 1 ×ˢ univ, ‖ψ n p‖ₑ ^ 2 ∂T.cylinder.volume) l (𝓝 0) := by
  obtain ⟨C, hC⟩ : ∃ C, F.cylinder.imaginaryForms.IsEmbedded C :=
    T.exists_isSobolevPiece_cylinder.imp' _ fun _ h => F.cylinder.imaginaryForms.isEmbedded h
  have hb := hB.exists_norm_le
  obtain ⟨K, hK, hinv⟩ := hB'.exists_preimage hS hb hC hBr (q := fun Q => Q.2.elim)
    fun Q => Q.2.elim
  lift K to ℝ≥0 using hK.le
  obtain ⟨D, hD⟩ := exists_isSlowCutoff T
  obtain ⟨C₄, hC₄⟩ := exists_eLpNorm_four_slab_le S R
  obtain ⟨K₁, hK₁⟩ := exists_add_combination_bound_le R S
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  obtain ⟨δ, ε', m, hm, hε', hδη, h2, h3, h4⟩ := exists_constants K K₁ D C C₄
    (T.volume univ).toNNReal hη
  -- the cut-off
  obtain ⟨θ, J, Y, hθ⟩ := hD hB.finite (L := m ^ 2) (one_le_pow₀ (by exact_mod_cast hm))
    (ENNReal.coe_pos.2 hε')
  have hθc : HasCompactSupport θ := HasCompactSupport.intro
    ((isCompact_Icc (a := -(2 * (m ^ 2 : ℝ))) (b := 2 * (m ^ 2 : ℝ))).prod isCompact_univ)
    fun p hp => hθ.eq_zero (le_of_not_ge fun h => hp ⟨abs_le.1 (h.trans_eq (by simp)), mem_univ _⟩)
  obtain ⟨r, hr⟩ := (hθc.image hτ).bddAbove
  obtain ⟨_, hcut⟩ := hB.exists_isCutNear
  have hW : (tsupport θ)ᶜ ∈ 𝓝ˢ Z := (isClosed_tsupport θ).isOpen_compl.mem_nhdsSet.2 fun z hz =>
    notMem_tsupport_iff_eventuallyEq.2 (hθ.eventuallyEq_zero hz)
  -- the distance of the connections
  obtain ⟨d, hd, hdK⟩ : ∃ d : ℝ≥0, 0 < d ∧ K * (S.line.linearBound C * d) ≤ 1 / 4 := by
    refine ⟨(4 * (K * S.line.linearBound C) + 1)⁻¹, by positivity, ?_⟩
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      mul_comm]
    exact le_self_add
  obtain ⟨K', Z', -, -, -, hZ', hn⟩ := hcut d (ENNReal.coe_pos.2 hd) _ hW (r + 1)
  have hθZ : Disjoint (tsupport θ) Z' := disjoint_left.2 fun x hx hx' => (hZ' hx').elim
    (fun h => h hx) fun h => by linarith [hr (mem_image_of_mem τ hx), show r + 1 ≤ τ x from h]
  have hc1 : ∀ᶠ n in (l : Filter κ), ‖c n‖ ≤ 1 :=
    hc.norm.eventually_le_const (by rw [norm_zero]; exact one_pos)
  have hc2 : ∀ᶠ n in (l : Filter κ), K * ∑ j, ‖c n j‖₊ * (R j).line.majorant.bound ≤ 1 / 4 := by
    have h : Continuous fun c : ι → ℝ => K * ∑ j, ‖c j‖₊ * (R j).line.majorant.bound := by fun_prop
    exact hc.eventually ((h.tendsto' 0 0 (by simp)).eventually_le_const (by positivity))
  filter_upwards [hn, hc1, hc2] with n ⟨A', hA', _⟩ hc1 hc2
  obtain ⟨u, hu⟩ := hA'.exists_gauge
  obtain ⟨g, hg, hgB⟩ := hA'.exists_isClose
  have hB₁ := hA'.isConnection.gaugeTransform hg
  have hb₁ : ∃ K, ∀ x, ‖F.cylinder.gaugeTransform g A' x‖ ≤ K := by
    obtain ⟨K, hK⟩ := hb
    obtain ⟨K', hK'⟩ := hgB.exists_norm_le
    exact ⟨K' + K, fun x => (norm_le_norm_sub_add _ (B x)).trans (add_le_add (hK' x) (hK x))⟩
  have h : F.cylinder.IsTransformOff Z' (u * g) (A n) (F.cylinder.gaugeTransform g A') := by
    refine ⟨hA'.isClosed, fun {x} hx => QuaternionBundle.isSmoothAt_mul (hu x hx).1.1
      (hg.1.isSmoothAt x), fun {x} hx => ?_, fun {x} hx => ?_⟩
    · rw [Pi.mul_apply, norm_mul, (hu x hx).1.2, hg.2, one_mul]
    rw [QuaternionBundle.gaugeTransform_mul_apply (hu x hx).1.1.isDiffAt (hg.1.isDiffAt x)
      (norm_ne_zero_iff.1 ((hu x hx).1.2 ▸ one_ne_zero)), QuaternionBundle.gaugeTransform,
      QuaternionBundle.gaugeTransform, (hu x hx).2]
  -- the norms of the obstruction
  have hm1 : 1 ≤ 2 * m := by omega
  have hQ : Icc (-(2 * ((m ^ 2 : ℝ≥0) : ℝ))) (2 * ((m ^ 2 : ℝ≥0) : ℝ)) =
      Icc (-(2 * (m : ℝ) ^ 2)) (-(2 * (m : ℝ) ^ 2) + ((2 * m) ^ 2 : ℕ)) := by
    push_cast
    ring_nf
  have hM₂ := eLpNorm_two_slab_le (h1 n) hm1 (-(2 * (m : ℝ) ^ 2))
  have hM₄ := hC₄ (c n) (A n) (ψ n) hc1 (hA n) (hψ n) (h1 n) (-(2 * (m : ℝ) ^ 2)) _
    (Nat.one_le_pow 2 _ hm1)
  rw [← hQ] at hM₂ hM₄
  have hMJ : eLpNorm (ψ n) 2 (T.cylinder.volume.restrict (J ×ˢ univ)) ≤
      ((2 * m) ^ 2 * C₄ * (ε' * (T.volume univ).toNNReal) ^ (1 / 4 : ℝ) : ℝ≥0) := by
    have h5 : T.cylinder.volume (J ×ˢ univ) ≤ (ε' * (T.volume univ).toNNReal : ℝ≥0) := by
      rw [MetricFrame.volume_cylinder, Measure.prod_prod, ENNReal.coe_mul,
        ENNReal.coe_toNNReal isCompact_univ.measure_ne_top]
      exact mul_le_mul_left hθ.volume_le _
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 4) (by norm_num)
      (hψ n).isSmooth.stronglyMeasurable.aestronglyMeasurable).trans ?_
    rw [Measure.restrict_apply_univ, ENNReal.coe_mul]
    refine mul_le_mul' ((eLpNorm_mono_measure _ (Measure.restrict_mono
      (prod_mono_left hθ.subset) le_rfl)).trans (hM₄.trans_eq (by push_cast; rfl))) ?_
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow h5 (by norm_num))
    norm_num
  have hMδ : (2 * K₁ + 1 : ℝ≥0) *
      eLpNorm (ψ n) 2 (T.cylinder.volume.restrict (J ×ˢ univ)) ≤ δ :=
    (mul_le_mul_right hMJ _).trans (by exact_mod_cast h4)
  have he : ‖S.line.sliceDeriv hB'.isConnection hb hC 0 -
      (S + combination R (c n)).line.sliceDeriv hB₁ hb₁ hC 0‖ ≤
        (S.line.linearBound C * d + ∑ j, ‖c n j‖₊ * (R j).line.majorant.bound : ℝ≥0) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.line.sliceDeriv hB₁ hb₁ hC 0) _).trans
      ((add_le_add (Perturbation.norm_sliceDeriv_sub_le_of_near (P := S.line) hB₁ hB'.isConnection
        hb₁ hb hC (hgB.symm.eLpNorm_le 4 (by simp))) ((norm_sub_rev _ _).trans_le
          (norm_sliceDeriv_add_combination_sub_le R (c n) hB₁ hb₁ hC))).trans_eq ?_)
    push_cast
    rfl
  have hKe : (K : ℝ) * (S.line.linearBound C * d +
      ∑ j, ‖c n j‖₊ * (R j).line.majorant.bound : ℝ≥0) ≤ 1 / 2 := by
    rw [← NNReal.coe_mul, mul_add]
    refine (NNReal.coe_le_coe.2 (add_le_add hdK hc2)).trans_eq ?_
    norm_num
  refine (lintegral_unit_slab_le (c := 3 * δ) (K := K) (D := S.line.sliceDeriv hB'.isConnection hb
    hC 0) (fun p => ?_) he hKe (hψ n).isSmooth (hψ n).memLp (hψ n).re_eq_zero h hθ hθZ fun p hp x =>
      abs_inner_sliceDeriv_le (hψ n) h hθ hθZ (hA n).isConnection hB₁ hb₁ hC hp ?_ x).trans ?_
  · obtain ⟨x, r, hx, hx', -⟩ := hinv p
    exact ⟨x, by simpa using hx, hx'⟩
  · have h5 : 4 * (D / m ^ 2 * (2 * m : ℕ) + ε' * (((2 * m) ^ 2 : ℕ) * C₄) * C) + δ ≤ 3 * δ := by
      push_cast
      rw [mul_add]
      refine (add_le_add (add_le_add h2 h3) le_rfl).trans_eq ?_
      ring
    have h6 : (2 * (S + combination R (c n)).majorant.bound : ℝ≥0∞) ≤ (2 * K₁ + 1 : ℝ≥0) := by
      exact_mod_cast (mul_le_mul_right (hK₁ (c n) hc1).2 2).trans le_self_add
    refine (add_le_add (mul_le_mul_right (add_le_add (mul_le_mul_right hM₂ _)
      (mul_le_mul_left (mul_le_mul_right hM₄ _) _)) _)
        ((mul_le_mul_left h6 _).trans hMδ)).trans ?_
    exact_mod_cast h5
  · refine le_trans (add_le_add le_rfl (pow_le_pow_left₀ zero_le ?_ 2)) hδη
    refine le_trans (le_mul_of_one_le_left zero_le ?_) hMδ
    exact_mod_cast le_add_self

end FurtherProofs.InstantonKnot.SliceTerm
