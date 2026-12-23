/-
The derivatives of one-forms along loops are bounded by their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.GaugeBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopForm

/-!
# Derivatives along maps and covariant derivatives

A section of a metric bundle, read in a gauge along a smooth map from a vector space, is a function
on this space.  On compact sets its partial derivatives are bounded by the covariant derivatives of
the section.  So the derivatives of a path of one-forms along the loops of a system, in the time of
the path, the time of the loop and its parameter, are bounded by the covariant derivatives of the
path on the cylinder.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.IsFormBound`: bounds of forms along loops.

## Main results

* `FurtherProofs.InstantonKnot.exists_enorm_iteratedFDeriv_clm_apply_le`: images under smooth
  fields of linear maps.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_iteratedFDeriv_read_comp_le`: sections
  in a gauge along a map.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_isFormBound`: forms along loops.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K : Set Z}

/-- **Derivatives of images** under a smooth field of linear maps, on compact sets. -/
theorem exists_enorm_iteratedFDeriv_clm_apply_le {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set Z} (hU : IsOpen U)
    {Φ : Z → V →L[ℝ] W} (hΦ : ContDiffOn ℝ ∞ Φ U) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u : Z → V, ContDiffOn ℝ ∞ u U → ∀ z ∈ K, ∀ B : ℝ≥0∞,
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i u z‖ₑ ≤ B) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => Φ y (u y)) z‖ₑ ≤ C * B := by
  choose D hD using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hΦ.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hU.uniqueDiffOn).mono hKU)
  refine ⟨∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
    ((i.choose j : ℝ) * D j).toNNReal, fun u hu z hz B hB i hi => ?_⟩
  have h1 := norm_iteratedFDerivWithin_clm_apply (n := i) hΦ hu hU.uniqueDiffOn (hKU hz)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU (hKU hz)] at h1
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine (Finset.sum_le_sum (g := fun j => (((i.choose j : ℝ) * D j).toNNReal : ℝ≥0∞) * B)
    fun j hj => ?_).trans ?_
  · have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h2 := hD j z hz
    rw [iteratedFDerivWithin_of_isOpen _ hU (hKU hz)] at h2
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (hB _ ((Nat.sub_le i j).trans hi))
  · rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
    exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (i + 1),
      ((i.choose j : ℝ) * D j).toNNReal) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ Z] {θ : Z → M}

/-- **Derivatives in a gauge along a map** are bounded by covariant derivatives, on compact
sets. -/
theorem exists_enorm_iteratedFDeriv_read_comp_le (F : MetricBundle T V)
    (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) (hK : IsCompact K) (hKk : K ⊆ θ ⁻¹' T.source k) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ z ∈ K, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (fun z => F.read k f (θ z)) z‖ₑ ≤ C * F.orderSize m f (θ z) := by
  obtain ⟨B, hB, h⟩ := F.exists_isGaugeBound hθ hK hKk m
  obtain ⟨C, N, hC⟩ := F.exists_enorm_iteratedFDeriv_read_le_of_isGaugeBound (Z := Z) m
  exact ⟨C * B ^ N, fun f hf z hz => hC k θ B z hθ hB (h z hz) f hf⟩

end MetricBundle

namespace LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
  {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) (j : ι)

/-- The forms along the loops are images of the forms in a gauge. -/
private theorem exists_form_eq (k : T.Index) :
    ∃ Φ : ℝ × Plane → (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] ℍ[ℝ],
      ContDiffOn ℝ ∞ Φ (S.domain ∩ S.loop j ⁻¹' T.source k) ∧
        ∀ a p, S.loop j p ∈ T.source k →
          S.form j a p = Φ p (F.forms.read k a (S.loop j p)) := by
  let c (i : Fin n) (p : ℝ × Plane) : ℝ :=
    (T.isLocalFrameOn k).coeff i (S.loop j p) (velocity I (S.loop j) p)
  refine ⟨fun p => S.bump p • (((S.gauge j).turn p).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L
    ((F.turn k (S.loop j p)).symm.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L
      ∑ i, c i p • PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i, contDiffOn_clm_apply.2 fun a => ?_,
    fun a p hp => ?_⟩
  · have hc (i : Fin n) : ContDiffOn ℝ ∞ (c i) (S.domain ∩ S.loop j ⁻¹' T.source k) := fun p hp =>
      (contDiffAt_coeff_velocity (S.contMDiff_loop j) hp.2 i).contDiffWithinAt
    have h1 := (S.gauge j).contDiffOn_turn_apply (Z := ℝ) (U := univ) (k := k)
      (w := fun z => ∑ i, c i z.2 • a i) (ContDiffOn.sum fun i _ =>
        ((hc i).comp contDiffOn_snd fun z hz => hz.2).smul contDiffOn_const)
    refine (S.contDiff_bump.contDiffOn.smul (h1.comp (f := fun p : ℝ × Plane => ((0 : ℝ), p))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩)).congr
        fun p _ => ?_
    simp [c]
  · have h1 := F.toMetricBundle.turn_value hp a (velocity I (S.loop j) p)
    rw [← LinearIsometryEquiv.eq_symm_apply] at h1
    refine (congrArg (fun v => S.bump p • (S.gauge j).turn p v) h1).trans ?_
    simp [c]

/-- The derivatives of a path of forms along a loop are bounded by its covariant derivatives on the
cylinder. -/
private theorem exists_iteratedFDeriv_form_le (m : ℕ) : ∃ C : ℝ≥0,
    ∀ A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ],
      F.forms.cylinder.IsSmooth (fun q : ℝ × N => A q.1 q.2) → ∀ (t : ℝ) (p : ℝ × Plane),
        ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (t, p)‖ₑ ≤
          C * F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (t, S.loop j p) := by
  -- the estimate at the time zero
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ p ∈ tsupport S.bump, ∀ A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ],
      F.forms.cylinder.IsSmooth (fun q : ℝ × N => A q.1 q.2) →
        ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (0, p)‖ₑ ≤
          C * F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (0, S.loop j p) := by
    refine S.hasCompactSupport_bump.isCompact.induction_on (p := fun L => ∃ C : ℝ≥0, ∀ p ∈ L,
      ∀ A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ],
        F.forms.cylinder.IsSmooth (fun q : ℝ × N => A q.1 q.2) →
          ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (0, p)‖ₑ ≤
            C * F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (0, S.loop j p)) ⟨0, by simp⟩
      (fun L L' h ⟨C, hC⟩ => ⟨C, fun p hp => hC p (h hp)⟩) (fun L L' ⟨C, hC⟩ ⟨C', hC'⟩ =>
        ⟨max C C', fun p hp A hA => ?_⟩) fun p₀ hp₀ => ?_
    · rcases hp with hp | hp
      · exact (hC p hp A hA).trans (mul_le_mul' (by exact_mod_cast le_max_left C C') le_rfl)
      · exact (hC' p hp A hA).trans (mul_le_mul' (by exact_mod_cast le_max_right C C') le_rfl)
    set k := T.index (S.loop j p₀)
    have hO : IsOpen (S.domain ∩ S.loop j ⁻¹' T.source k) :=
      S.isOpen_domain.inter ((T.isOpen_source k).preimage (S.contMDiff_loop j).continuous)
    obtain ⟨L, hL, hpL, hLO⟩ := exists_compact_subset hO
      (x := p₀) ⟨S.tsupport_bump hp₀, T.mem_source_index _⟩
    obtain ⟨Φ, hΦ, hSΦ⟩ := S.exists_form_eq j k
    have hθ : ContMDiff 𝓘(ℝ, ℝ × (ℝ × Plane)) (𝓘(ℝ, ℝ).prod I) ∞
        fun z : ℝ × (ℝ × Plane) => (z.1, S.loop j z.2) :=
      contDiff_fst.contMDiff.prodMk ((S.contMDiff_loop j).comp contDiff_snd.contMDiff)
    have hK : IsCompact ({0} ×ˢ L : Set (ℝ × (ℝ × Plane))) := isCompact_singleton.prod hL
    obtain ⟨C, hC⟩ := MetricBundle.exists_enorm_iteratedFDeriv_read_comp_le (T := T.cylinder)
      (k := k) F.forms.cylinder hθ hK (fun z hz => (hLO hz.2).2) m
    obtain ⟨D, hD⟩ := exists_enorm_iteratedFDeriv_clm_apply_le (isOpen_univ.prod hO)
      (Φ := fun z : ℝ × (ℝ × Plane) => Φ z.2) (hΦ.comp contDiffOn_snd fun z hz => hz.2) hK
        (prod_mono (subset_univ _) hLO) m
    refine ⟨L, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hpL), D * C,
      fun p hp A hA => ?_⟩
    have hz : ((0, p) : ℝ × (ℝ × Plane)) ∈ ({0} ×ˢ L : Set (ℝ × (ℝ × Plane))) := ⟨rfl, hp⟩
    have h1 : (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) =ᶠ[𝓝 (0, p)]
        fun z => Φ z.2 (F.forms.read k (A z.1) (S.loop j z.2)) := by
      filter_upwards [(isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hLO hp⟩] with z hz
      exact hSΦ (A z.1) z.2 hz.2.2
    rw [(h1.iteratedFDeriv ℝ m).eq_of_nhds, ENNReal.coe_mul, mul_assoc]
    refine hD _ (fun z hz => ?_) (0, p) hz _ (hC _ hA (0, p) hz) m le_rfl
    exact ((MetricBundle.IsSmooth.contMDiffAt (T := T.cylinder) (k := k)
      (x := (z.1, S.loop j z.2)) hA hz.2.2).comp z hθ.contMDiffAt).contDiffAt.contDiffWithinAt
  refine ⟨C, fun A hA t p => ?_⟩
  by_cases hp : p ∈ tsupport S.bump
  · have h1 := hC p hp (fun s => A (s + t)) ?_
    · have h2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
        (f := fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) m (t, 0) (0, p)
      have h3 := (F.forms.isIdentification_translate t).orderSize_comp m
        (x := ((0 : ℝ), S.loop j p)) (mem_univ _) (hA.isSmoothAt _)
      simp only [Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk, zero_add] at h2
      rw [← h2]
      refine h1.trans_eq (congrArg ((C : ℝ≥0∞) * ·) (h3.trans ?_))
      show F.forms.cylinder.orderSize m _ ((0 : ℝ) + t, S.loop j p) = _
      rw [zero_add]
    · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          fun q : ℝ × N => (q.1 + t, q.2) :=
        (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
      exact fun k => (hA k).comp h2.contMDiffOn fun q hq => hq
  · have h1 : (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) =ᶠ[𝓝 (t, p)] fun _ => 0 := by
      filter_upwards [((isClosed_tsupport S.bump).preimage continuous_snd).isOpen_compl.mem_nhds
        (show (t, p) ∈ _ from hp)] with z hz
      rw [form, image_eq_zero_of_notMem_tsupport hz, zero_smul]
    rw [← ofReal_norm, (h1.iteratedFDeriv ℝ m).eq_of_nhds]
    simp

/-- The derivatives of the order `m` of paths of forms along the loops are at most `K` times the
covariant derivatives up to this order. -/
def IsFormBound (m : ℕ) (K : ℝ≥0) : Prop :=
  ∀ (j : ι) (A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
    F.forms.cylinder.IsSmooth (fun q : ℝ × N => A q.1 q.2) → ∀ (t : ℝ) (p : ℝ × Plane),
      ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => S.form j (A z.1) z.2) (t, p)‖ₑ ≤
        K * F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (t, S.loop j p)

/-- **The derivatives of paths of forms along the loops** are bounded by the covariant derivatives
on the cylinder. -/
theorem exists_isFormBound [Fintype ι] (m : ℕ) : ∃ K, S.IsFormBound m K := by
  choose C hC using fun j => S.exists_iteratedFDeriv_form_le j m
  exact ⟨∑ j, C j, fun j A hA t p => (hC j A hA t p).trans (mul_le_mul_left (ENNReal.coe_le_coe.2
    (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))) _)⟩

namespace IsFormBound

variable {S} {m : ℕ} {K K' : ℝ≥0}

omit [FiniteDimensional ℝ E] in
theorem mono (h : S.IsFormBound m K) (hK : K ≤ K') : S.IsFormBound m K' := fun j A hA t p =>
  (h j A hA t p).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hK) _)

omit [FiniteDimensional ℝ E] in
theorem enorm_form_le (h : S.IsFormBound 0 K) {a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) (j : ι) (p : ℝ × Plane) :
    ‖S.form j a p‖ₑ ≤ K * ‖a (S.loop j p)‖ₑ := by
  have h1 := h j (fun _ => a) (fun k => (ha k).comp contMDiff_snd.contMDiffOn fun _ hp => hp) 0 p
  rwa [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm] at h1

end IsFormBound

end LoopSystem

end FurtherProofs.InstantonKnot
