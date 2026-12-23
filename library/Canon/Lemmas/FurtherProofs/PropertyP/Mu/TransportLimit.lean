/-
Limits of transports and of their first variations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransportQuotient

/-!
# Limits of transports

Let connections tend to a connection uniformly near a path, let forms tend to a form there, and let
points tend to the end point of the path.  Then the transports of the connections to the points and
their first variations along the forms tend to those of the limits.

## Main results

* `FurtherProofs.PropertyP.PathSystem.tendsto_holonomy`: the transports.
* `FurtherProofs.PropertyP.PathSystem.tendsto_holonomyDeriv`: the first variations.
* `FurtherProofs.PropertyP.IsTransportWeight.tendsto_transportSumDeriv`: weighted sums.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {D : Type*} {𝓕 : Filter D}

section Path

open scoped unitInterval

variable {b a : D → ℝ → ℍ[ℝ]} {b₀ a₀ : ℝ → ℍ[ℝ]}

/-- The first variation of the transport in terms of the functions on the unit interval. -/
private theorem transportMapDeriv_apply_one {b a : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b)
    (ha : ∀ s ∈ I, (a s).re = 0) {β α : C(I, ℍ[ℝ])} (hβ : ∀ s : I, β s = b s)
    (hα : ∀ s : I, α s = a s) :
    transportMapDeriv (transportMap β) α 1 = transportDeriv b a := by
  have h1 : ∀ s : I, transportMap β s = transport b s := hb.transportMap_apply hβ
  have h2 : pathPrimitive (conjugation.compLeftContinuous ℝ I (transportMap β) *
      imaginaryPart.compLeftContinuous ℝ I α * transportMap β) 1 =
        ∫ s in (0 : ℝ)..1, dressed b a s := by
    rw [pathPrimitive_apply]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Icc.coe_one, uIcc_of_le zero_le_one] at hs
    show star (transportMap β (projIcc (0 : ℝ) 1 zero_le_one s)) *
      (α (projIcc (0 : ℝ) 1 zero_le_one s)).im *
        transportMap β (projIcc (0 : ℝ) 1 zero_le_one s) = _
    rw [projIcc_of_mem zero_le_one hs, h1, hα, eq_im (ha s hs)]
    rfl
  exact congrArg₂ (fun x y => -(x * y)) (h1 1) h2

/-- Functions which converge uniformly on the unit interval. -/
private theorem tendsto_onCompact (h : TendstoUniformlyOn b b₀ 𝓕 I)
    (hb : ∀ᶠ n in 𝓕, ContinuousOn (b n) I) (hb₀ : ContinuousOn b₀ I) :
    Tendsto (fun n => FurtherTheory.Faithful.onCompact I (b n)) 𝓕
      (𝓝 (FurtherTheory.Faithful.onCompact I b₀)) := by
  refine ContinuousMap.tendsto_iff_tendstoUniformly.2 fun u hu => ?_
  filter_upwards [h u hu, hb] with n h1 h2 s
  rw [FurtherTheory.Faithful.onCompact_apply hb₀, FurtherTheory.Faithful.onCompact_apply h2]
  exact h1 s s.2

/-- **Limits of transports.** -/
theorem tendsto_transport (hb : ∀ᶠ n in 𝓕, IsImaginaryPath (b n)) (hb₀ : IsImaginaryPath b₀)
    (h : TendstoUniformlyOn b b₀ 𝓕 I) :
    Tendsto (fun n => transport (b n) 1) 𝓕 (𝓝 (transport b₀ 1)) := by
  have h1 := tendsto_onCompact h (hb.mono fun n h => h.continuous.continuousOn)
    hb₀.continuous.continuousOn
  have h2 : Continuous fun β : C(I, ℍ[ℝ]) => transportMap β 1 :=
    (ContinuousMap.evalCLM ℝ (1 : I)).continuous.comp (contDiff_transportMap 0).continuous
  have h3 : ∀ {b : ℝ → ℍ[ℝ]}, IsImaginaryPath b →
      transportMap (FurtherTheory.Faithful.onCompact I b) 1 = transport b 1 := fun hb =>
    hb.transportMap_apply (FurtherTheory.Faithful.onCompact_apply hb.continuous.continuousOn) 1
  have h4 := (h2.tendsto _).comp h1
  rw [h3 hb₀] at h4
  exact h4.congr' (hb.mono fun n hn => h3 hn)

/-- **Limits of first variations.** -/
theorem tendsto_transportDeriv (hb : ∀ᶠ n in 𝓕, IsImaginaryPath (b n)) (hb₀ : IsImaginaryPath b₀)
    (h : TendstoUniformlyOn b b₀ 𝓕 I)
    (ha : ∀ᶠ n in 𝓕, ContinuousOn (a n) I ∧ ∀ s ∈ I, (a n s).re = 0)
    (ha₀ : ContinuousOn a₀ I ∧ ∀ s ∈ I, (a₀ s).re = 0) (h' : TendstoUniformlyOn a a₀ 𝓕 I) :
    Tendsto (fun n => transportDeriv (b n) (a n)) 𝓕 (𝓝 (transportDeriv b₀ a₀)) := by
  have h1 := (tendsto_onCompact h (hb.mono fun n h => h.continuous.continuousOn)
    hb₀.continuous.continuousOn).prodMk_nhds (tendsto_onCompact h' (ha.mono fun n h => h.1) ha₀.1)
  have h2 : Continuous fun p : C(I, ℍ[ℝ]) × C(I, ℍ[ℝ]) =>
      transportMapDeriv (transportMap p.1) p.2 1 :=
    (ContinuousMap.evalCLM ℝ (1 : I)).continuous.comp ((contDiff_transportMapDeriv.continuous.comp
      ((contDiff_transportMap 0).continuous.comp continuous_fst)).clm_apply continuous_snd)
  have h3 : ∀ {b a : ℝ → ℍ[ℝ]}, IsImaginaryPath b → ContinuousOn a I ∧ (∀ s ∈ I, (a s).re = 0) →
      transportMapDeriv (transportMap (FurtherTheory.Faithful.onCompact I b))
        (FurtherTheory.Faithful.onCompact I a) 1 = transportDeriv b a := fun hb ha =>
    transportMapDeriv_apply_one hb ha.2
      (FurtherTheory.Faithful.onCompact_apply hb.continuous.continuousOn)
      (FurtherTheory.Faithful.onCompact_apply ha.1)
  have h4 := (h2.tendsto _).comp h1
  rw [h3 hb₀ ha₀] at h4
  exact h4.congr' ((hb.and ha).mono fun n hn => h3 hn.1 hn.2)

end Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ x : M} {γ : PathSystem e G x₀}
  {O : Set M} {A a : D → ι → M → ℍ[ℝ]} {A₀ a₀ : ι → M → ℍ[ℝ]} {y : D → M}

namespace PathSystem

/-- Forms which converge near a path converge along the paths to nearby points. -/
theorem tendstoUniformlyOn_along (hO : IsOpen O) (hx : x ∈ γ.source)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, x) ∈ O) (ha₀ : ∀ i, ContinuousOn (a₀ i) O)
    (ha : IsVanishingFamily 𝓕 O fun n => a n - a₀) (hy : Tendsto y 𝓕 (𝓝 x)) :
    (∀ᶠ n in 𝓕, y n ∈ γ.source ∧ ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, y n) ∈ O) ∧
      TendstoUniformlyOn (fun n => γ.along (a n) (y n)) (γ.along a₀ x) 𝓕 (Icc 0 1) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hs := γ.isOpen_source
  have hp : ∀ s, ContinuousAt (fun p : M × ℝ => γ.point (p.2, p.1)) (x, s) := fun s =>
    (γ.contMDiffOn_point.continuousOn.continuousAt ((isOpen_univ.prod hs).mem_nhds
      ⟨mem_univ s, hx⟩)).comp (f := fun p : M × ℝ => (p.2, p.1)) (by fun_prop)
  have hv : ∀ i s, ContinuousAt (fun p : M × ℝ => γ.velocity i (p.2, p.1)) (x, s) := fun i s =>
    ((γ.contMDiffOn_velocity i).continuousOn.continuousAt ((isOpen_univ.prod hs).mem_nhds
      ⟨mem_univ s, hx⟩)).comp (f := fun p : M × ℝ => (p.2, p.1)) (by fun_prop)
  obtain ⟨K, hK, hK₀, hKO⟩ := exists_compact_between (isCompact_Icc.image (γ.continuous_point hx))
    hO (image_subset_iff.2 hγ)
  have h1 : ∀ᶠ z in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, z) ∈ K :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => (hp s).eventually
      (mem_of_superset (isOpen_interior.mem_nhds (hK₀ (mem_image_of_mem _ hs))) interior_subset)
  refine ⟨?_, ?_⟩
  · filter_upwards [hy.eventually h1, hy.eventually (hs.mem_nhds hx)] with n h2 h3
    exact ⟨h3, fun s hs => hKO (h2 s hs)⟩
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt (fun p : M × ℝ => γ.along a₀ p.1 p.2) (x, s) :=
    fun s hs => tendsto_finsetSum _ fun i _ => (hv i s).smul
      (((ha₀ i).continuousAt (hO.mem_nhds (hγ s hs))).comp_of_eq (hp s) rfl)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun s => ∑ i, ‖γ.velocity i (s, x)‖)
    (continuous_finsetSum _ fun i _ => (γ.continuous_velocity hx i).norm).continuousOn
  have h2 : ∀ᶠ z in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, ∑ i, ‖γ.velocity i (s, z)‖ < C + 1 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (tendsto_finsetSum _ fun i _ => (hv i s).norm).eventually_lt_const
        ((le_abs_self _).trans_lt ((hC s hs).trans_lt (lt_add_one C)))
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have h3 : ∀ᶠ z in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, ‖γ.along a₀ x s - γ.along a₀ z s‖ < ε / 2 :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => by
      have h4 : ContinuousAt (fun p : M × ℝ => ‖γ.along a₀ x p.2 - γ.along a₀ p.1 p.2‖) (x, s) :=
        (((hc s hs).comp_of_eq (f := fun p : M × ℝ => (x, p.2)) (by fun_prop) rfl).sub
          (hc s hs)).norm
      exact h4.eventually_lt_const (by simpa using half_pos hε)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  filter_upwards [hy.eventually h1, hy.eventually h2, hy.eventually h3,
    ha K hK hKO (ε / (2 * (C + 1))) (by positivity)] with n h4 h5 h6 h7 s hs
  have h8 : γ.along a₀ x s - γ.along (a n) (y n) s = γ.along a₀ x s - γ.along a₀ (y n) s -
      ∑ i, γ.velocity i (s, y n) • (a n - a₀) i (γ.point (s, y n)) := by
    simp [along, smul_sub, Finset.sum_sub_distrib]
  have h9 : ‖∑ i, γ.velocity i (s, y n) • (a n - a₀) i (γ.point (s, y n))‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h7 i _ (h4 s hs))
      (norm_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (h5 s hs).le (by positivity)).trans_eq ?_
    field_simp
  rw [dist_eq_norm, h8]
  linarith [norm_sub_le (γ.along a₀ x s - γ.along a₀ (y n) s)
    (∑ i, γ.velocity i (s, y n) • (a n - a₀) i (γ.point (s, y n))), h6 s hs]

variable (hO : IsOpen O) (hx : x ∈ γ.source) (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, x) ∈ O)
  (hA : ∀ᶠ n in 𝓕, ∀ i, Continuous (A n i) ∧ ∀ z, (A n i z).re = 0)
  (hA₀ : ∀ i, Continuous (A₀ i) ∧ ∀ z, (A₀ i z).re = 0)
  (hlim : IsVanishingFamily 𝓕 O fun n => A n - A₀) (hy : Tendsto y 𝓕 (𝓝 x))

include hO hx hγ hA hA₀ hlim hy

/-- **Limits of transports** to nearby points. -/
theorem tendsto_holonomy :
    Tendsto (fun n => γ.holonomy q (A n) (y n)) 𝓕 (𝓝 (γ.holonomy q A₀ x)) := by
  obtain ⟨h1, h2⟩ := tendstoUniformlyOn_along hO hx hγ (fun i => (hA₀ i).1.continuousOn) hlim hy
  exact (tendsto_transport ((hA.and h1).mono fun n h =>
    isImaginaryPath_along (fun i => (h.1 i).1) (fun i => (h.1 i).2) h.2.1)
      (isImaginaryPath_along (fun i => (hA₀ i).1) (fun i => (hA₀ i).2) hx) h2).const_mul _

/-- **Limits of the first variations of transports** to nearby points. -/
theorem tendsto_holonomyDeriv
    (ha : ∀ᶠ n in 𝓕, ∀ i, ContinuousOn (a n i) O ∧ ∀ z ∈ O, (a n i z).re = 0)
    (ha₀ : ∀ i, ContinuousOn (a₀ i) O ∧ ∀ z ∈ O, (a₀ i z).re = 0)
    (hlim' : IsVanishingFamily 𝓕 O fun n => a n - a₀) :
    Tendsto (fun n => γ.holonomyDeriv q (A n) (a n) (y n)) 𝓕 (𝓝 (γ.holonomyDeriv q A₀ a₀ x)) := by
  obtain ⟨h1, h2⟩ := tendstoUniformlyOn_along hO hx hγ (fun i => (hA₀ i).1.continuousOn) hlim hy
  obtain ⟨-, h3⟩ := tendstoUniformlyOn_along hO hx hγ (fun i => (ha₀ i).1) hlim' hy
  have h4 : ∀ {a : ι → M → ℍ[ℝ]} {z : M}, (∀ i, ContinuousOn (a i) O ∧ ∀ z ∈ O, (a i z).re = 0) →
      z ∈ γ.source → (∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, z) ∈ O) →
      ContinuousOn (γ.along a z) (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, (γ.along a z s).re = 0 :=
    fun {a z} ha hz hO => ⟨continuousOn_finsetSum _ fun i _ =>
      (continuous_velocity hz i).continuousOn.smul ((ha i).1.comp
        (continuous_point hz).continuousOn hO), fun s hs => by
      rw [along, ← realPart_apply, map_sum]
      exact Finset.sum_eq_zero fun i _ => by simp [(ha i).2 _ (hO s hs)]⟩
  exact (tendsto_transportDeriv ((hA.and h1).mono fun n h =>
    isImaginaryPath_along (fun i => (h.1 i).1) (fun i => (h.1 i).2) h.2.1)
      (isImaginaryPath_along (fun i => (hA₀ i).1) (fun i => (hA₀ i).2) hx) h2
        ((ha.and h1).mono fun n h => h4 h.1 h.2.1 h.2.2) (h4 ha₀ hx hγ) h3).const_mul _

end PathSystem

/-- **Limits of the first variations of sums of transports** to nearby points. -/
theorem IsTransportWeight.tendsto_transportSumDeriv {κ : Type*} [Fintype κ]
    {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ} (hw : IsTransportWeight γ w) (hO : IsOpen O)
    (hγ : ∀ k, x ∈ tsupport (w k) → ∀ s ∈ Icc (0 : ℝ) 1, (γ k).point (s, x) ∈ O)
    (hA : ∀ᶠ n in 𝓕, ∀ i, Continuous (A n i) ∧ ∀ z, (A n i z).re = 0)
    (hA₀ : ∀ i, Continuous (A₀ i) ∧ ∀ z, (A₀ i z).re = 0)
    (hlim : IsVanishingFamily 𝓕 O fun n => A n - A₀)
    (ha : ∀ᶠ n in 𝓕, ∀ i, ContinuousOn (a n i) O ∧ ∀ z ∈ O, (a n i z).re = 0)
    (ha₀ : ∀ i, ContinuousOn (a₀ i) O ∧ ∀ z ∈ O, (a₀ i z).re = 0)
    (hlim' : IsVanishingFamily 𝓕 O fun n => a n - a₀) (hy : Tendsto y 𝓕 (𝓝 x)) :
    Tendsto (fun n => transportSumDeriv q γ w (A n) (a n) (y n)) 𝓕
      (𝓝 (transportSumDeriv q γ w A₀ a₀ x)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  by_cases hx : x ∈ tsupport (w k)
  · exact (((hw.contMDiff k).continuous.tendsto x).comp hy).smul
      (PathSystem.tendsto_holonomyDeriv hO (hw.tsupport_subset k hx) (hγ k hx) hA hA₀ hlim hy ha
        ha₀ hlim')
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hy.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with n hn
    rw [image_eq_zero_of_notMem_tsupport hn, zero_smul]

end FurtherProofs.PropertyP
