/-
Limits in Sobolev norms over a cobordism of links are limits over its orbifold.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.SobolevConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.ReferenceNorm

/-!
# Sobolev spaces over a cobordism

Over a cobordism of links the Sobolev spaces of one-forms are the limits of smooth sections over the
complement of the surface and the sheet.  They are the limits, in the norms of the derivatives, of
smooth one-forms over the orbifold of the cobordism.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.exists_tendsToBy`,
  `FurtherProofs.Orbifold.IsCobordism.exists_isSobolevLimit`: limits.
* `FurtherProofs.Orbifold.IsCobordism.mem_sobolevForms_iff`: **the Sobolev spaces.**
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open SingularInstanton MeasureTheory Filter
open FurtherProofs.InstantonKnot (component readPath toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ A : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {a : X → FormSpace} {𝒯 : Set PairPath} {k : ℕ}

/-- Subsequences. -/
private theorem TendsToBy.comp {U W : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {i : U →ₗ[ℝ] W} {ν : Seminorm ℝ U} {u : ℕ → U} {x : W}
    (h : TendsToBy i ν u x) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendsToBy i ν (fun n => u (φ n)) x where
  tendsto := h.tendsto.comp hφ.tendsto_atTop
  tendsto_sub := by
    have h1 := h.tendsto_sub
    rw [← prod_atTop_atTop_eq] at h1 ⊢
    exact h1.comp (hφ.tendsto_atTop.prodMap hφ.tendsto_atTop)

/-- Differences of one-forms in the orthonormal frame. -/
theorem _root_.FurtherProofs.InstantonKnot.readPath_sub {N : Type*} (R : Gram4) (p : N → ℝ × ℍ[ℝ])
    (u v : PairPath) (y : N) : readPath R p (u - v) y = readPath R p u y - readPath R p v y := by
  rw [eq_sub_iff_add_eq, ← InstantonKnot.readPath_add, sub_add_cancel]

omit [Finite κ] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless] in
/-- Limits of values over the complement are limits in the orthonormal frame. -/
private theorem IsCobordism.tendsto_valueAt_iff (h : IsCobordism V G A₀ R F r) {ψ : ℕ → PairPath}
    {u : PairPath} {x : X} (hx : (r x).2 ∈ V (r x).1) :
    Tendsto (fun n => valueAt (ψ n) ((r x).1, Quaternion.linearIsometryEquivTuple (r x).2)) atTop
        (𝓝 (valueAt u ((r x).1, Quaternion.linearIsometryEquivTuple (r x).2))) ↔
      Tendsto (fun n => readPath R r (ψ n) x) atTop (𝓝 (readPath R r u x)) := by
  have h1 : toQuaternion (Quaternion.linearIsometryEquivTuple (r x).2) = (r x).2 :=
    Quaternion.linearIsometryEquivTuple.symm_apply_apply _
  have h2 (v : PairPath) (ν : Fin 4) : component v ν (r x).1 (r x).2 =
      ∑ μ, (R (r x).1 (r x).2)⁻¹ ν μ • readPath R r v x μ :=
    (h.component_eq hx (h.readPath_ofPath (a := readPath R r v) hx).symm ν).trans
      (h.component_ofPath hx ν)
  simp only [valueAt, h1]
  constructor <;> intro h3
  · have h4 (ν : Fin 4) : Tendsto (fun n => component (ψ n) ν (r x).1 (r x).2) atTop
        (𝓝 (component u ν (r x).1 (r x).2)) :=
      ν.cases h3.fst_nhds fun k => (tendsto_pi_nhds.1 h3.snd_nhds) k
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun μ =>
      tendsto_finsetSum _ fun ν _ => (h4 ν).const_smul _)
  · have h4 (ν : Fin 4) : Tendsto (fun n => component (ψ n) ν (r x).1 (r x).2) atTop
        (𝓝 (component u ν (r x).1 (r x).2)) := by
      simp only [h2]
      exact tendsto_finsetSum _ fun μ _ => (((PiLp.continuous_apply 2 _ μ).tendsto _).comp
        h3).const_smul _
    exact (h4 0).prodMk_nhds (tendsto_pi_nhds.2 fun k => h4 k.succ)

variable (h : IsCobordism V G A₀ R F r) (ha : F.IsConnection a)
  (haA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A - A₀) x)
  (hs : ∃ R, ∀ k y s t, R < ε k * s → R < ε k * t →
    a ((W.endAt k).map (s, y)) = a ((W.endAt k).map (t, y)))
include h ha haA hs

namespace IsCobordism

/-- Sections that approach each other in a Sobolev norm. -/
private theorem tendsto_sobolevNormSq_iff {ι : Type*} {l : Filter ι} {v w : ι → W.decayingForms} :
    Tendsto (fun i => sobolevNormSq G A V k (ofPath V R r (v i) - ofPath V R r (w i))) l (𝓝 0) ↔
      Tendsto (fun i => W.formSize k (v i - w i)) l (𝓝 0) := by
  obtain ⟨K, hK⟩ := h.exists_sobolevNormSq_le W ha haA hs k
  set f : ι → ℝ≥0∞ := fun i =>
    eLpNorm (F.forms.orderSize k (v i - w i : W.decayingForms).1) 2 T.volume
  set S : ι → ℝ≥0∞ := fun i =>
    sobolevNormSq G A V k (ofPath V R r (v i) - ofPath V R r (w i))
  have h1 (i : ι) : S i ≤ K * f i ^ 2 ∧ f i ^ 2 ≤ K * S i := by
    have e : f i ^ 2 = ∫⁻ x, F.forms.orderSize k (v i - w i : W.decayingForms).1 x ^ 2 ∂T.volume :=
      eLpNorm_sq _ _
    have hv := h.isSmoothSection_ofPath (v i).2.1
    have hw := h.isSmoothSection_ofPath (w i).2.1
    rw [e]
    exact hK _ _ (v i - w i).2.1.1 (fun μ => μ.cases (hv.1.sub hw.1) fun k =>
      (hv.2.1 k).sub (hw.2.1 k)) fun x hx => by
        rw [InstantonKnot.readPath_sub, h.readPath_ofPath hx, h.readPath_ofPath hx]
        rfl
  refine Iff.trans ?_ (ENNReal.tendsto_toReal_iff (fun i =>
    eLpNorm_orderSize_ne_top W k (v i - w i).2.2) ENNReal.zero_ne_top).symm
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have h3 := (ENNReal.Tendsto.const_mul (a := K) h2 (.inr ENNReal.coe_ne_top)).ennrpow_const
      ((2 : ℕ) : ℝ)⁻¹
    rw [mul_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun i => ?_
    exact (ENNReal.pow_rpow_inv_natCast two_ne_zero (f i)).symm.trans_le
      (ENNReal.rpow_le_rpow (h1 i).2 (by positivity))
  · have h3 := ENNReal.Tendsto.const_mul (a := K) (ENNReal.Tendsto.pow (n := 2) h2)
      (.inr ENNReal.coe_ne_top)
    rw [zero_pow two_ne_zero, mul_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun i => (h1 i).1

variable [T2Space X]

/-- **Limits over the complement** are limits over the orbifold. -/
theorem exists_tendsToBy (hk : 1 ≤ k) {w : ℕ → W.decayingForms} {u : PairPath}
    (hu : IsSobolevLimit V G A k (fun n => ofPath V R r (w n)) u) :
    ∃ K, TendsToBy W.formJet (W.formSize k) w K ∧
      ∀ᵐ x ∂T.volume, InstantonKnot.toForm (F.imaginaryForms.jetValue K x) = readPath R r u x := by
  have h1 : Tendsto (fun n : ℕ × ℕ => W.formSize k (w n.1 - w n.2)) atTop (𝓝 0) :=
    (h.tendsto_sobolevNormSq_iff ha haA hs (v := fun n : ℕ × ℕ => w n.1)
      (w := fun n => w n.2)).1 hu.1
  have h2 : CauchySeq fun n => W.formJet (w n) := by
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa using h1.const_mul 2))
    rw [dist_eq_norm, ← map_sub]
    refine (QuaternionBundle.Ends.norm_formJet_le _).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
    exact ENNReal.toReal_mono (eLpNorm_orderSize_ne_top W k (w n.1 - w n.2).2.2)
      (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_le_orderSize hk)
  obtain ⟨K, hK⟩ := cauchySeq_tendsto_of_complete h2
  refine ⟨K, ⟨hK, h1⟩, ?_⟩
  obtain ⟨φ, hφ, h4⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.imaginaryForms.jetValue.continuous.tendsto K).comp hK)).exists_seq_tendsto_ae
  filter_upwards [h4, ae_all_iff.2 fun n => (W.isJet_formJet (w n)).fst_ae_eq,
    h.isVolume.quasiMeasurePreserving.ae hu.2, h.ae_mem] with x h5 h6 h7 hx
  have h8 := (h.tendsto_valueAt_iff hx).1 (h7 (by
    rwa [show toQuaternion (Quaternion.linearIsometryEquivTuple (r x).2) = (r x).2 from
      Quaternion.linearIsometryEquivTuple.symm_apply_apply _]))
  refine tendsto_nhds_unique ((InstantonKnot.toForm.continuous.tendsto _).comp h5)
    ((h8.comp hφ.tendsto_atTop).congr fun n => ?_)
  refine (h.readPath_ofPath hx).trans (Eq.trans ?_ (congrArg InstantonKnot.toForm (h6 (φ n)).symm))
  exact (toForm_imaginaryPart ((w (φ n)).2.1.2 x)).symm

/-- **Limits over the orbifold** are limits over the complement. -/
theorem exists_isSobolevLimit {K : F.imaginaryForms.jets}
    (hK : K ∈ limitSpace W.formJet (W.formSize k)) {u : PairPath}
    (hu : ∀ᵐ x ∂T.volume, InstantonKnot.toForm (F.imaginaryForms.jetValue K x) = readPath R r u x) :
    ∃ w : ℕ → W.decayingForms, (∀ n, HasCompactSupport (w n : X → FormSpace)) ∧
      IsSobolevLimit V G A k (fun n => ofPath V R r (w n)) u := by
  obtain ⟨w, hw, hc⟩ := exists_tendsToBy_of_dense
    (p := fun w : W.decayingForms => HasCompactSupport (w : X → FormSpace))
    (fun w => (QuaternionBundle.Ends.exists_tendsto_forms w).imp fun v hv =>
      ⟨hv.1, hv.2.1, hv.2.2 k⟩) hK
  obtain ⟨φ, hφ, h4⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((F.imaginaryForms.jetValue.continuous.tendsto K).comp hw.tendsto)).exists_seq_tendsto_ae
  refine ⟨fun n => w (φ n), fun n => hc _, ?_, h.isVolume.ae_of_ae ?_⟩
  · exact (h.tendsto_sobolevNormSq_iff ha haA hs (v := fun n : ℕ × ℕ => w (φ n.1))
      (w := fun n => w (φ n.2))).2 (hw.comp hφ).tendsto_sub
  · filter_upwards [h4, ae_all_iff.2 fun n => (W.isJet_formJet (w n)).fst_ae_eq, hu, h.ae_mem]
      with x h5 h6 h7 hx
    refine (h.tendsto_valueAt_iff hx).2 ?_
    rw [← h7]
    refine ((InstantonKnot.toForm.continuous.tendsto _).comp h5).congr fun n => ?_
    refine Eq.trans ?_ (h.readPath_ofPath hx).symm
    exact (congrArg InstantonKnot.toForm (h6 (φ n))).trans
      (toForm_imaginaryPart ((w (φ n)).2.1.2 x))

/-- **The Sobolev spaces** over the complement are those over the orbifold. -/
theorem mem_sobolevForms_iff (h𝒯 : ∀ u, u ∈ 𝒯 ↔ ∃ w, F.IsConnection w ∧ HasCompactSupport w ∧
    u = ofPath V R r w) (hk : 1 ≤ k) {u : PairPath} : u ∈ sobolevForms 𝒯 V G A k ↔
      ∃ K ∈ limitSpace W.formJet (W.formSize k), ∀ᵐ x ∂T.volume,
        InstantonKnot.toForm (F.imaginaryForms.jetValue K x) = readPath R r u x := by
  constructor
  · rintro ⟨ψ, hψ, hu⟩
    choose w hw hc hψw using fun n => (h𝒯 (ψ n)).1 (hψ n)
    obtain rfl := funext hψw
    obtain ⟨K, hK, hK'⟩ := h.exists_tendsToBy ha haA hs hk
      (w := fun n => (⟨w n, hw n, exists_orderSize_le_exp_of_hasCompactSupport W (hw n).1 (hc n)⟩ :
        W.decayingForms)) hu
    exact ⟨K, ⟨_, hK⟩, hK'⟩
  · rintro ⟨K, hK, hu⟩
    obtain ⟨w, hc, hw⟩ := h.exists_isSobolevLimit ha haA hs hK hu
    exact ⟨_, fun n => (h𝒯 _).2 ⟨_, (w n).2.1, hc n, rfl⟩, hw⟩

end IsCobordism

end FurtherProofs.Orbifold
