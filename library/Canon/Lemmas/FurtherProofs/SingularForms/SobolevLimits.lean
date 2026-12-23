/-
Limits of one-forms in Sobolev norms over the three-sphere with a link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.CauchySections
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.SingularCobordism.GaugeRegularity
import Canon.Lemmas.FurtherProofs.SingularForms.PairNorm
import Canon.Lemmas.FurtherProofs.SingularForms.SphereHessian

/-!
# Limits of one-forms in Sobolev norms

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  A sequence of
smooth one-forms which converges in `L²_k` for some `k ≥ 3` converges uniformly over the orbifold,
with its first derivatives.

## Main results

* `FurtherProofs.Orbifold.IsSphere.eventually_orderSize_toForm_le`,
  `FurtherProofs.Orbifold.IsSphere.eventually_norm_toForm_sub_le`: the derivatives and the values.
* `FurtherProofs.Orbifold.IsSphere.exists_tendsto_toForm`: the limit.
-/

open scoped Quaternion ENNReal Topology
open SingularInstanton MeasureTheory Set Filter
open FurtherProofs.InstantonKnot (readPair readForm)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace (Cover I X)] [CompactSpace X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]} {k : ℕ}
  {φ : ℕ → Form} {b : Form}

/-- A property which does not depend on the time. -/
theorem _root_.SingularInstanton.ae_of_ae_mem {P : EuclideanSpace ℝ (Fin 4) → Prop}
    (h : ∀ᵐ p ∂cylinderMeasure, p.1 ∈ Icc (0 : ℝ) 1 → P p.2) : ∀ᵐ p ∂cylinderMeasure, P p.2 := by
  have h1 := (ae_restrict_of_ae (s := Icc (0 : ℝ) 1) (Measure.ae_ae_of_ae_prod h)).and
    (ae_restrict_mem measurableSet_Icc)
  have : (ae ((volume : Measure ℝ).restrict (Icc 0 1))).NeBot := ae_restrict_neBot.2 (by simp)
  obtain ⟨t, ht, ht'⟩ := h1.exists
  exact Measure.quasiMeasurePreserving_snd.ae (ht.mono fun x hx => hx ht')

/-- Functions that are continuous over an open part of the sphere and equal almost everywhere there
are equal. -/
theorem _root_.SingularInstanton.eqOn_of_ae_cylinderMeasure {Z : Type*} [TopologicalSpace Z]
    [T2Space Z] {V : Set ℍ[ℝ]} (hV : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V})
    (h1 : V ⊆ Metric.sphere 0 1) {f g : ℍ[ℝ] → Z} (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (h : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V →
      f (toQuaternion p.2) = g (toQuaternion p.2)) : EqOn f g V := by
  intro x hx
  have h2 {y : ℍ[ℝ]} (hy : y ∈ V) : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 (h1 hy)
  have hr : ContinuousOn (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} := fun y hy =>
    (contDiffAt_inv_norm_smul fun h0 => by
      simpa [h0] using h2 hy).continuousAt.continuousWithinAt
  have hq : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 4) => toQuaternion p.2 :=
    continuous_toQuaternion.comp continuous_snd
  obtain ⟨y, rfl⟩ : ∃ y, toQuaternion y = x := ⟨Quaternion.linearIsometryEquivTuple x,
    Quaternion.linearIsometryEquivTuple.symm_apply_apply x⟩
  have h3 := eq_of_ae_cylinderMeasure (hV.preimage hq)
    ((hf.comp hr fun _ h => h).comp hq.continuousOn fun _ h => h)
    ((hg.comp hr fun _ h => h).comp hq.continuousOn fun _ h => h) (by
      filter_upwards [h, SobolevData.ae_norm_eq_one] with p hp hp1 hpV
      simp only [mem_preimage, mem_ofPred_eq, hp1, inv_one, one_smul, Function.comp_apply] at hpV ⊢
      exact hp hpV) (p := (0, y)) (by simpa [h2 hx] using hx)
        ((Quaternion.linearIsometryEquivTuple.symm.norm_map y).symm.trans (h2 hx))
  simpa [h2 hx] using h3

/-- **The first derivatives** of a sequence which converges in `L²_k`. -/
theorem eventually_orderSize_toForm_le (h : IsSphere V G A₀ R F r) (hk : 3 ≤ k)
    (hφ : IsFormLimit V G A₀ k φ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ × ℕ in atTop, ∀ x,
      F.forms.orderSize 1 (toForm V R r F (φ p.1) - toForm V R r F (φ p.2)) x ≤
        ENNReal.ofReal ε := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact .of_forall fun p x => (IsEmpty.false x).elim
  set u : ℕ × ℕ → X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) := fun p =>
    toSection V R r F (0, φ p.1) - toSection V R r F (0, φ p.2)
  have hu (p : ℕ × ℕ) : (F.prod F.forms).IsSmooth (u p) :=
    (h.isSmooth_toSection (hφ.1 p.1)).sub (h.isSmooth_toSection (hφ.1 p.2))
  have h1 : Tendsto (fun p => ∫⁻ x, (F.prod F.forms).orderSize (1 + 2) (u p) x ^ 2 ∂T.volume) atTop
      (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := (k + 1 : ℝ≥0∞)) hφ.2.1 (.inr (by finiteness))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun p => ?_
    have h3 := h.lintegral_orderSize_le (hu p) (u := (0, φ p.1) - (0, φ p.2)) (fun x hx => ?_) k
    · refine le_trans (lintegral_mono fun x => ?_) h3
      exact pow_le_pow_left' (MetricBundle.orderSize_le_orderSize hk) 2
    · refine (congrArg₂ (· - ·) (toSection_apply _ hx) (toSection_apply _ hx)).trans ?_
      rw [sub_eq_iff_eq_add, ← readPair_add, sub_add_cancel]
  have h2 : Module.finrank ℝ E < 2 * 2 := by
    rw [T.finrank_eq]
    norm_num
  filter_upwards [MetricBundle.eventually_orderSize_le hu h2 h1 hε] with p hp x
  exact (isParallel_sndL.orderSize_le (fun v => WithLp.norm_snd_le _ _) 1 (hu p) x).trans (hp x)

theorem eventually_norm_toForm_sub_le (h : IsSphere V G A₀ R F r) (hk : 3 ≤ k)
    (hφ : IsFormLimit V G A₀ k φ b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p : ℕ × ℕ in atTop, ∀ x,
      ‖toForm V R r F (φ p.1) x - toForm V R r F (φ p.2) x‖ ≤ ε := by
  filter_upwards [h.eventually_orderSize_toForm_le (F := F) hk hφ hε] with p hp x
  have h2 := (F.forms.enorm_le_orderSize 1 _ x).trans (hp x)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at h2

/-- **The limit** of a sequence which converges in `L²_k`. -/
theorem exists_tendsto_toForm (h : IsSphere V G A₀ R F r) (hk : 3 ≤ k)
    (hφ : IsFormLimit V G A₀ k φ b) : ∃ b' : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖toForm V R r F (φ n) x - b' x‖ ≤ ε) ∧
        ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V → ∀ i,
          b i (toQuaternion p.2) = ofForm V R r b' i (toQuaternion p.2) := by
  have h1 {ε : ℝ} (hε : 0 < ε) := h.eventually_norm_toForm_sub_le (F := F) hk hφ hε
  have h2 (x : X) : ∃ y, Tendsto (fun n => toForm V R r F (φ n) x) atTop (𝓝 y) := by
    refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2
      (Metric.tendsto_nhds.2 fun ε hε => (h1 (half_pos hε)).mono fun p hp => ?_))
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_norm]
    exact (hp x).trans_lt (half_lt_self hε)
  choose b' hb' using h2
  refine ⟨b', fun ε hε => ?_, ae_of_ae_mem (P := fun y => toQuaternion y ∈ V → ∀ i,
    b i (toQuaternion y) = ofForm V R r b' i (toQuaternion y)) ?_⟩
  · obtain ⟨⟨n, m⟩, hnm⟩ := eventually_atTop.1 (h1 hε)
    exact eventually_atTop.2 ⟨n, fun i hi x => le_of_tendsto ((hb' x).const_sub _).norm
      (eventually_atTop.2 ⟨m, fun j hj => hnm (i, j) ⟨hi, hj⟩ x⟩)⟩
  · filter_upwards [hφ.2.2] with p hp ht hV i
    obtain ⟨x, hx⟩ := h.subset_range hV
    refine tendsto_nhds_unique (((continuous_apply i).tendsto _).comp (hp ⟨hV, ht⟩).snd_nhds) ?_
    rw [← hx] at hV ⊢
    rw [h.ofForm_apply i hV]
    refine (tendsto_finsetSum _ fun j _ => (((PiLp.continuous_apply 2 _ j).tendsto _).comp
      (hb' x)).const_smul _).congr fun n => ?_
    refine (h.ofForm_apply i hV).symm.trans ((h.ofForm_toForm (φ n) i hV).trans ?_)
    rw [hx]
    rfl

end FurtherProofs.Orbifold.IsSphere
