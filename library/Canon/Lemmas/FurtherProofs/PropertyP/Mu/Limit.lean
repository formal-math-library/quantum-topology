/-
Transports along paths for connections which converge modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Jets

/-!
# Limits of transports

If connections converge modulo gauge transformations, uniformly on the compact subsets of an open
set, then so do their transports along the paths in this set.  Conditions on sums of transports pass
to the limit.

## Main definition

* `FurtherProofs.PropertyP.ConvergesOn e q l A B O`: on the compact subsets of `O`, transforms of
  the connections `A n` converge uniformly to `B`.

## Main results

* `FurtherProofs.PropertyP.ConvergesOn.exists_strictMono`: subsequences.
* `FurtherProofs.PropertyP.ConvergesOn.eventually_norm_holonomy_sub_le`: the transports.
* `FurtherProofs.PropertyP.ConvergesOn.transportSum_eq_zero`: the conditions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {x₀ : M} {A B : ι → M → ℍ[ℝ]}

variable (e q) in
/-- Uniformly on the compact subsets of `O`, the connections `A n` converge to `B` modulo twisted
functions of norm one. -/
def ConvergesOn {ν : Type*} (l : Filter ν) (A : ν → ι → M → ℍ[ℝ]) (B : ι → M → ℍ[ℝ]) (O : Set M) :
    Prop :=
  ∀ L ⊆ O, IsCompact L → ∀ ε > 0, ∀ᶠ n in l, ∃ f : M → ℍ[ℝ], IsTwisted q f ∧
    ∀ x ∈ L, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f x ∧ ‖f x‖ = 1 ∧
      ∀ i, ‖gaugeTransform e f (A n) i x - B i x‖ ≤ ε

omit [IsManifold I ∞ M] [T2Space M] in
/-- **Subsequences**: a sequence which converges along some filter has a convergent subsequence. -/
theorem ConvergesOn.exists_strictMono {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {A : ℕ → ι → M → ℍ[ℝ]} {O : Set M} (h : ConvergesOn e q l A B O) (hO : IsOpen O) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesOn e q atTop (fun n => A (φ n)) B O := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  have := hO.locallyCompactSpace
  let K : CompactExhaustion O := default
  have hK : ∀ m, IsCompact (Subtype.val '' K m) := fun m =>
    (K.isCompact m).image continuous_subtype_val
  obtain ⟨φ, hφ, hφK⟩ := extraction_forall_of_frequently fun m : ℕ =>
    ((h (Subtype.val '' K m) (by simp) (hK m) (1 / (m + 1)) (by positivity)).frequently).filter_mono
      hl
  refine ⟨φ, hφ, fun L hL hLc ε hε => ?_⟩
  obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact
    ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hL)).2 hLc)
  have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [eventually_ge_atTop m, h1.eventually (ge_mem_nhds hε)] with n hn hnε
  obtain ⟨f, hf, hfK⟩ := hφK n
  refine ⟨f, hf, fun x hx => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hfK x ⟨⟨x, hL hx⟩, K.subset hn (hm hx), rfl⟩
  exact ⟨h2, h3, fun i => (h4 i).trans hnε⟩

variable [Fintype ι]

/-- A function which intertwines two connections up to an error along a path intertwines the
transports up to the error. -/
theorem PathSystem.norm_mul_holonomy_sub_le (he : IsLocalFrameOn I E ∞ e univ)
    {γ : PathSystem e G x₀} (hq : ‖q γ.element‖ = 1) (hA : ∀ i, Continuous (A i))
    (hA' : ∀ i y, (A i y).re = 0) (hB : ∀ i, Continuous (B i)) (hB' : ∀ i y, (B i y).re = 0)
    {f : M → ℍ[ℝ]} (hft : IsTwisted q f) {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ f O) {x : M} (hx : x ∈ γ.source)
    (hxO : ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, x) ∈ O) {ε C : ℝ} (hε : 0 ≤ ε)
    (h : ∀ y ∈ O, ∀ i, ‖defect e A B f i y‖ ≤ ε)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∑ i, ‖γ.velocity i (s, x)‖ ≤ C) :
    ‖f x * γ.holonomy q B x - γ.holonomy q A x * f x₀‖ ≤ C * ε := by
  have hq0 : q γ.element ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have h1 := (isImaginaryPath_along hA hA' hx).norm_mul_transport_sub_le
    (isImaginaryPath_along hB hB' hx) (f := fun s => f (γ.point (s, x)))
    (f' := γ.along (fun i => frameDeriv e i f) x)
    (fun s hs => (γ.hasVelocityAt hx s).hasDerivAt_comp
      ((hf.contMDiffAt (hO.mem_nhds (hxO s hs))).mdifferentiableAt (by simp)))
    (continuousOn_finsetSum _ fun i _ => (continuous_velocity hx i).continuousOn.smul
      ((continuousOn_frameDeriv he hO hf i).comp (continuous_point hx).continuousOn hxO))
  have h2 (s : ℝ) : γ.along (fun i => frameDeriv e i f) x s +
      γ.along A x s * f (γ.point (s, x)) - f (γ.point (s, x)) * γ.along B x s =
        ∑ i, γ.velocity i (s, x) • defect e A B f i (γ.point (s, x)) := by
    simp only [along, defect, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  have h3 : ‖f (γ.point (1, x)) * transport (γ.along B x) 1 -
      transport (γ.along A x) 1 * f (γ.point (0, x))‖ ≤ C * ε := by
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C * ε)
      (f := fun s => ‖γ.along (fun i => frameDeriv e i f) x s +
        γ.along A x s * f (γ.point (s, x)) - f (γ.point (s, x)) * γ.along B x s‖) fun s hs => ?_
    · rw [sub_zero, abs_one, mul_one] at h3
      exact h1.trans ((le_abs_self _).trans h3)
    rw [uIoc_of_le zero_le_one] at hs
    have hs' := Ioc_subset_Icc_self hs
    rw [norm_norm, h2]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hC s hs') hε))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (h _ (hxO s hs') i) (norm_nonneg _)
  rw [γ.point_one hx, γ.point_zero hx, hft γ.element x] at h3
  refine le_of_eq_of_le ?_ h3
  rw [holonomy, holonomy, ← one_mul ‖f x * _ - _‖, ← hq, ← norm_mul]
  congr 1
  simp only [mul_sub, mul_assoc, mul_inv_cancel_left₀ hq0]

variable [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The transports depend continuously on the point. -/
theorem PathSystem.continuousAt_holonomy {γ : PathSystem e G x₀} (hB : IsConnection I q B) {y : M}
    (hy : y ∈ γ.source) : ContinuousAt (γ.holonomy q B) y := by
  have h1 := γ.contMDiffAt_holonomy (q := q) (A := fun _ : ℝ => B) (z := 0) 0
    (Eventually.of_forall fun _ i => (hB i).1.continuous)
    (Eventually.of_forall fun _ i => (hB i).2.1) hy fun s _ i =>
      ((hB i).1.contMDiffAt.comp _ contMDiffAt_snd).of_le (by simp)
  exact h1.continuousAt.comp (f := fun x => ((0 : ℝ), x)) (by fun_prop)

/-- **Transports converge** if the connections do, up to unit quaternions which do not depend on the
path. -/
theorem ConvergesOn.eventually_norm_holonomy_sub_le {ν : Type*} {l : Filter ν}
    {A : ν → ι → M → ℍ[ℝ]} {O : Set M} (h : ConvergesOn e q l A B O)
    (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O) (hq : ∀ g, ‖q g‖ = 1)
    (hA : ∀ n, IsConnection I q (A n)) (hB : IsConnection I q B) {κ : Type*} [Finite κ]
    {γ : κ → PathSystem e G x₀} {x : ν → M} {y : M} (hx : Tendsto x l (𝓝 y))
    (hy : ∀ k, y ∈ (γ k).source ∧ ∀ s ∈ Icc (0 : ℝ) 1, (γ k).point (s, y) ∈ O) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in l, ∃ a b : ℍ[ℝ], ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ∀ k, ‖(γ k).holonomy q (A n) (x n) - a * (γ k).holonomy q B y * b‖ ≤ ε := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨k₀⟩⟩
  · exact Eventually.of_forall fun n => ⟨1, 1, norm_one, norm_one, isEmptyElim⟩
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  -- a compact set which contains the paths in its interior
  have h1 (k : κ) : ∃ L, IsCompact L ∧ (∀ s ∈ Icc (0 : ℝ) 1, (γ k).point (s, y) ∈ interior L) ∧
      L ⊆ O := by
    obtain ⟨L, hL, hL1, hL2⟩ := exists_compact_between
      (isCompact_Icc.image (PathSystem.continuous_point (hy k).1)) hO
      (image_subset_iff.2 (hy k).2)
    exact ⟨L, hL, fun s hs => hL1 (mem_image_of_mem _ hs), hL2⟩
  choose L hL hLy hLO using h1
  set K := ⋃ k, L k
  have hK : IsCompact K := isCompact_iUnion hL
  have hKO : K ⊆ O := iUnion_subset hLO
  have h2 (k : κ) : ∃ C : ℝ, ∀ᶠ z in 𝓝 y, ∀ s ∈ Icc (0 : ℝ) 1,
      (γ k).point (s, z) ∈ interior K ∧ ∑ i, ‖(γ k).velocity i (s, z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
      (f := fun s => ∑ i, ‖(γ k).velocity i (s, y)‖) (continuousOn_finsetSum _ fun i _ =>
        (PathSystem.continuous_velocity (hy k).1 i).norm.continuousOn)
    refine ⟨C + 1, isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_⟩
    have hU : univ ×ˢ (γ k).source ∈ 𝓝 (s, y) :=
      (isOpen_univ.prod (γ k).isOpen_source).mem_nhds ⟨mem_univ _, (hy k).1⟩
    have hsw : Tendsto (fun z : M × ℝ => (z.2, z.1)) (𝓝 (y, s)) (𝓝 (s, y)) :=
      continuous_swap.tendsto _
    have h3 : Tendsto (fun z => ∑ i, ‖(γ k).velocity i z‖) (𝓝 (s, y))
        (𝓝 (∑ i, ‖(γ k).velocity i (s, y)‖)) := tendsto_finsetSum _ fun i _ =>
      (((γ k).contMDiffOn_velocity i).continuousOn.continuousAt hU).norm
    have h4 := ((γ k).contMDiffOn_point.continuousOn.continuousAt hU).tendsto
    exact ((h4.comp hsw).eventually_mem
      (isOpen_interior.mem_nhds (interior_mono (subset_iUnion L k) (hLy k s hs)))).and
        ((h3.comp hsw).eventually_le_const (((le_abs_self _).trans (hC s hs)).trans_lt
          (lt_add_one C)))
  choose C hC using h2
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  set η := ε / (2 * (|D| + 1))
  have hη : 0 < η := by positivity
  have hDη (k : κ) : C k * η ≤ ε / 2 := by
    have h3 : C k ≤ |D| + 1 := (hD (mem_range_self k)).trans (by linarith [le_abs_self D])
    calc C k * η ≤ (|D| + 1) * η := by gcongr
      _ = ε / 2 := by
          simp only [η]
          field_simp
  filter_upwards [h K hKO hK η hη, hx.eventually (eventually_all.2 hC),
    hx.eventually (eventually_all.2 fun k => (γ k).isOpen_source.mem_nhds (hy k).1),
    hx.eventually (eventually_all.2 fun k => (PathSystem.continuousAt_holonomy hB
      (hy k).1).eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))]
    with n ⟨f, hft, hf⟩ h3 h4 h5
  have hfU : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ f (interior K) := fun z hz =>
    (hf z (interior_subset hz)).1.contMDiffWithinAt
  have hfK {k : κ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖f ((γ k).point (s, x n))‖ = 1 :=
    (hf _ (interior_subset (h3 k s hs).1)).2.1
  have hf0 : ‖f x₀‖ = 1 := by
    rw [← (γ k₀).point_zero (h4 k₀)]
    exact hfK ⟨le_rfl, zero_le_one⟩
  have hf1 : ‖f (x n)‖ = 1 := by
    have h6 := hfK (k := k₀) (s := 1) ⟨zero_le_one, le_rfl⟩
    rwa [(γ k₀).point_one (h4 k₀), hft, norm_mul, norm_mul, norm_inv, hq, one_mul, inv_one,
      mul_one] at h6
  refine ⟨f (x n), (f x₀)⁻¹, hf1, by rw [norm_inv, hf0, inv_one], fun k => ?_⟩
  have h6 := PathSystem.norm_mul_holonomy_sub_le he (γ := γ k) (hq _)
    (fun i => (hA n i).1.continuous) (fun i => (hA n i).2.1) (fun i => (hB i).1.continuous)
    (fun i => (hB i).2.1) hft isOpen_interior hfU (h4 k) (fun s hs => (h3 k s hs).1) hη.le
    (fun z hz i => by
      rw [← norm_gaugeTransform_sub (hf z (interior_subset hz)).2.1]
      exact (hf z (interior_subset hz)).2.2 i) fun s hs => (h3 k s hs).2
  have h7 : ‖f (x n) * ((γ k).holonomy q B (x n) - (γ k).holonomy q B y)‖ ≤ ε / 2 := by
    rw [norm_mul, hf1, one_mul, ← dist_eq_norm]
    exact h5 k
  have h8 : f x₀ ≠ 0 := norm_ne_zero_iff.1 (by simp [hf0])
  have h9 : (γ k).holonomy q (A n) (x n) - f (x n) * (γ k).holonomy q B y * (f x₀)⁻¹ =
      (f (x n) * ((γ k).holonomy q B (x n) - (γ k).holonomy q B y) -
        (f (x n) * (γ k).holonomy q B (x n) - (γ k).holonomy q (A n) (x n) * f x₀)) * (f x₀)⁻¹ := by
    rw [mul_sub, sub_sub_sub_cancel_left, sub_mul, mul_assoc _ (f x₀), mul_inv_cancel₀ h8, mul_one]
  rw [h9, norm_mul, norm_inv, hf0, inv_one, mul_one]
  linarith [norm_sub_le (f (x n) * ((γ k).holonomy q B (x n) - (γ k).holonomy q B y))
    (f (x n) * (γ k).holonomy q B (x n) - (γ k).holonomy q (A n) (x n) * f x₀), hDη k]

/-- **Conditions on sums of transports pass to the limit**, also with weights which converge. -/
theorem ConvergesOn.transportSum_eq_zero {ν : Type*} {l : Filter ν} [l.NeBot]
    {A : ν → ι → M → ℍ[ℝ]} {O : Set M} (h : ConvergesOn e q l A B O)
    (he : IsLocalFrameOn I E ∞ e univ) (hO : IsOpen O) (hq : ∀ g, ‖q g‖ = 1)
    (hA : ∀ n, IsConnection I q (A n)) (hB : IsConnection I q B) {κ : Type*} [Fintype κ]
    {γ : κ → PathSystem e G x₀} {w : ν → κ → M → ℝ} {w₀ : κ → M → ℝ} {x : ν → M} {y : M}
    (hx : Tendsto x l (𝓝 y)) (hw : ∀ k, Tendsto (fun n => w n k (x n)) l (𝓝 (w₀ k y)))
    (hy : ∀ k, w₀ k y ≠ 0 → y ∈ (γ k).source ∧ ∀ s ∈ Icc (0 : ℝ) 1, (γ k).point (s, y) ∈ O)
    (h0 : Tendsto (fun n => transportSum q γ (w n) (A n) (x n)) l (𝓝 0)) :
    transportSum q γ w₀ B y = 0 := by
  have key (ε : ℝ) (hε : 0 < ε) : ‖transportSum q γ w₀ B y‖ ≤ ∑ k, |w₀ k y| * ε := by
    have hlim : Tendsto (fun n => ‖transportSum q γ (w n) (A n) (x n)‖ +
        ∑ k, (|w n k (x n) - w₀ k y| + |w₀ k y| * ε)) l (𝓝 (∑ k, |w₀ k y| * ε)) := by
      have h1 (k : κ) : Tendsto (fun n => |w n k (x n) - w₀ k y| + |w₀ k y| * ε) l
          (𝓝 (|w₀ k y| * ε)) := by
        simpa using ((hw k).sub_const (w₀ k y)).abs.add_const (|w₀ k y| * ε)
      simpa using h0.norm.add (tendsto_finsetSum Finset.univ fun k _ => h1 k)
    refine ge_of_tendsto hlim ?_
    filter_upwards [h.eventually_norm_holonomy_sub_le he hO hq hA hB (κ := {k // w₀ k y ≠ 0})
      (γ := fun k => γ k) hx (fun k => hy k k.2) hε] with n ⟨a, b, ha, hb, h1⟩
    have h2 : ‖a * transportSum q γ w₀ B y * b‖ = ‖transportSum q γ w₀ B y‖ := by
      rw [norm_mul, norm_mul, ha, hb, one_mul, mul_one]
    have h3 : ‖transportSum q γ (w n) (A n) (x n) - a * transportSum q γ w₀ B y * b‖ ≤
        ∑ k, (|w n k (x n) - w₀ k y| + |w₀ k y| * ε) := by
      rw [transportSum, transportSum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h4 : w n k (x n) • (γ k).holonomy q (A n) (x n) -
          a * w₀ k y • (γ k).holonomy q B y * b =
          (w n k (x n) - w₀ k y) • (γ k).holonomy q (A n) (x n) +
            w₀ k y • ((γ k).holonomy q (A n) (x n) - a * (γ k).holonomy q B y * b) := by
        rw [mul_smul_comm, smul_mul_assoc]
        module
      rw [h4]
      refine norm_add_le_of_le ?_ ?_
      · rw [norm_smul, PathSystem.norm_holonomy (hq _) fun i => (hA n i).2.1, mul_one,
          Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_eq_abs]
        by_cases hk : w₀ k y = 0
        · simp [hk]
        · exact mul_le_mul_of_nonneg_left (h1 ⟨k, hk⟩) (abs_nonneg _)
    rw [← h2]
    linarith [norm_le_norm_add_norm_sub (transportSum q γ (w n) (A n) (x n))
      (a * transportSum q γ w₀ B y * b)]
  have h1 : Tendsto (fun ε : ℝ => ∑ k, |w₀ k y| * ε) (𝓝[>] 0) (𝓝 0) := by
    refine (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact norm_le_zero_iff.1 (ge_of_tendsto h1 (by
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε))

end FurtherProofs.PropertyP
