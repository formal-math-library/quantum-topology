/-
Generic parameters for a family of equations on a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.NearbySolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularParameters
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Terms
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Generic parameters

Let the perturbations depend on parameters in two spaces `W` and `T`.  For generic values in `W`,
the linearised equation with the variables in `T` is onto at every solution at which the linearised
equation with all variables is onto.

## Main definition

* `FurtherProofs.PropertyP.IsFredholmFamily hP hN hA₀ ht hC hd n`: the equations are a Fredholm
  family of index `n` near `A₀`.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.secondCountableTopology`: the topology of the space of
  solutions has a countable basis.
* `FurtherProofs.PropertyP.IsFredholmFamily.exists_isGδ_surjective_linearisation`: the theorem.
* `FurtherProofs.PropertyP.IsFredholmFamily.exists_small_surjective_linearisation`: small regular
  parameters.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [SigmaCompactSpace M] {A₀ : Fin 4 → M → ℍ[ℝ]}

/-- **The space of solutions has a countable basis.** -/
theorem SolutionSpace.secondCountableTopology {Λ : Type*} [NormedAddCommGroup Λ]
    [SecondCountableTopology Λ] (P : Λ → Perturbation (I := I) e q) :
    SecondCountableTopology (SolutionSpace he P A₀) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := isLocallyFiniteMeasure_frameVolume he
  exact (Topology.IsInducing.mk rfl : Topology.IsInducing fun z : SolutionSpace he P A₀ =>
    (z.time, z.isNear.memLp_two.toLp, z.isNear.memLp_four.toLp)).secondCountableTopology

variable [BoundarylessManifold I M] [T2Space M] [Fintype G] {κ : Type*} [Fintype κ]
  {Q : κ → Perturbation (I := I) e q}

/-- **A Fredholm family of equations of index `n`** near the form `A₀`: at each solution the
covariant derivative bounds functions, the small zeros of the equation with gauge fixing are smooth
and bounded, and the linearised equation for fixed parameters is a Fredholm operator of index
`n`. -/
structure IsFredholmFamily {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    {C : ℝ≥0} (ht : IsTwist e q) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (n : ℤ) : Prop where
  exists_hasGap (z : SolutionSpace he P A₀) : ∃ C₀, HasGap (I := I) e q z.form C₀
  exists_isSmoothJet (z : SolutionSpace he P A₀) : ∃ r > 0, ∀ s J, ‖s‖ < r → ‖J‖ < r →
    z.equation hP hN hA₀ ht hC hd (s, J) = 0 → ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K
  isFredholm (z : SolutionSpace he P A₀) :
    (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _).IsFredholm
  index_eq (z : SolutionSpace he P A₀) :
    (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _).toLinearMap.index = n

namespace IsFredholmFamily

open SolutionSpace

/-- **Fredholm families with other parameters.** -/
theorem comp {Λ T : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T]
    [NormedSpace ℝ T] {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
    {hP : IsPerturbationPath P Q c} {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N}
    {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C : ℝ≥0} {ht : IsTwist e q} {hC : IsEmbedded he q C}
    {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {n : ℤ}
    (h : IsFredholmFamily hP hN hA₀ ht hC hd n) {f : T → Λ} (hf : ContDiff ℝ 1 f) :
    IsFredholmFamily (hP.comp hf) hN hA₀ ht hC hd n := by
  have h1 : ∀ z : SolutionSpace he (P ∘ f) A₀,
      z.linearisation (hP.comp hf) hN hA₀ ht hC hd ∘L .inr ℝ T _ =
        (z.reindex f).linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _ := fun z => by
    rw [linearisation_comp hN hA₀ ht hC hd hP hf]
    ext J
    simp
  refine ⟨fun z => h.exists_hasGap (z.reindex f), fun z => ?_, fun z => h1 z ▸ h.isFredholm _,
    fun z => h1 z ▸ h.index_eq _⟩
  obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet (z.reindex f)
  have h2 : ContinuousAt (fun s => ‖f (z.time + s) - f z.time‖) 0 :=
    (((hf.continuous.comp (continuous_const.add continuous_id)).sub
      continuous_const).norm).continuousAt
  obtain ⟨δ, hδ, hδr⟩ := Metric.eventually_nhds_iff_ball.1
    (h2.eventually_lt_const (u := r) (by simpa using hr))
  refine ⟨min δ r, lt_min hδ hr, fun s J hs hJ h0 => hreg _ J (hδr s ?_) (hJ.trans_le
    (min_le_right _ _)) ?_⟩
  · exact mem_ball_zero_iff.2 (hs.trans_le (min_le_left _ _))
  · exact (equation_comp hN hA₀ ht hC hd hP hf z s J).symm.trans h0

variable {W T : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [SecondCountableTopology W] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {P : W × T → Perturbation (I := I) e q} {c : κ → W × T → ℝ} {hP : IsPerturbationPath P Q c}
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K}
  {C : ℝ≥0} [ht : Fact (IsTwist e q)] {hC : IsEmbedded he q C}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {n : ℤ}
  (h : IsFredholmFamily hP hN hA₀ ht.out hC hd n) (hn : n + finrank ℝ T < 2)
  (hc : ∀ m, ContDiff ℝ 2 (c m)) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
  (hτ : IsExhaustion e τ)
include h hn hc hχ hτ

/-- **Generic parameters.**  For a dense `G_δ` of parameters `w`, each solution with the parameters
`(w, t)` at which the linearised equation is onto is regular for fixed `w`. -/
theorem exists_isGδ_surjective_linearisation :
    ∃ S : Set W, IsGδ S ∧ Dense S ∧ ∀ z : SolutionSpace he P A₀, z.time.1 ∈ S →
      Surjective (z.linearisation hP hN hA₀ ht.out hC hd) →
      Surjective (z.linearisation hP hN hA₀ ht.out hC hd ∘L
        (ContinuousLinearMap.inr ℝ W T).prodMap (.id ℝ _)) := by
  have := secondCountableTopology (he := he) (A₀ := A₀) P
  set X := TwistedJets (twistForm q) imaginaryForms he
  set Y := TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)
  set L : SolutionSpace he P A₀ → _ := (linearisation hP hN hA₀ · ht.out hC hd)
  set a := (ContinuousLinearMap.inr ℝ W T).prodMap (.id ℝ X)
  suffices h' : ∀ s ∈ {z | Surjective (L z) ∧ ¬ Surjective (L z ∘L a)},
      ∃ (U : Set ((T × X) × W)) (F : (T × X) × W → Y), IsOpen U ∧ ContDiffOn ℝ (2 : ℕ) F U ∧
      (0, s.time.1) ∈ U ∧ F (0, s.time.1) = 0 ∧ Surjective (fderiv ℝ F (0, s.time.1)) ∧
      ((fderiv ℝ F (0, s.time.1)).comp (.inl ℝ (T × X) W)).IsFredholm ∧
      ((fderiv ℝ F (0, s.time.1)).comp (.inl ℝ (T × X) W)).toLinearMap.index < (2 : ℕ) ∧
      ∀ N ∈ 𝓝 (0 : T × X), ∀ᶠ s' in 𝓝 s, s' ∈ {z | Surjective (L z) ∧ ¬ Surjective (L z ∘L a)} →
        ∃ x ∈ N, F (x, s'.time.1) = 0 ∧
          ¬ Surjective ((fderiv ℝ F (x, s'.time.1)).comp (.inl ℝ (T × X) W)) by
    obtain ⟨S, hS, hSd, hS'⟩ := exists_isGδ_regular_parameters one_le_two
      (continuous_fst.comp continuous_time) h'
    exact ⟨S, hS, hSd, fun z hz hL => by_contra fun hn => hS' z hz ⟨hL, hn⟩⟩
  rintro s ⟨hs, -⟩
  set Ψ := s.equation hP hN hA₀ ht.out hC hd
  set σ : (T × X) × W →L[ℝ] (W × T) × X :=
    ((ContinuousLinearMap.snd ℝ (T × X) W).prod (.fst ℝ T X ∘L .fst ℝ (T × X) W)).prod
      (.snd ℝ T X ∘L .fst ℝ (T × X) W)
  set φ : (T × X) × W → (W × T) × X := fun x => σ x - ((s.time.1, 0), 0)
  have hφ : ∀ x, HasFDerivAt φ σ x := fun x => σ.hasFDerivAt.sub_const _
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_two_pathMap _ _ hC hd hP _ _ hc
  have hF : ∀ x, fderiv ℝ (Ψ ∘ φ) x = fderiv ℝ Ψ (φ x) ∘L σ := fun x =>
    ((hΨ.differentiable two_ne_zero (φ x)).hasFDerivAt.comp x (hφ x)).fderiv
  have h0 : φ (0, s.time.1) = 0 := by simp [φ, σ]
  have hΨ0 : fderiv ℝ Ψ 0 = L s := (hasFDerivAt_pathMap hP ht.out _ hC hd _ _).fderiv
  have ha : (L s ∘L a) ∘L .inr ℝ T X = L s ∘L .inr ℝ (W × T) X :=
    ContinuousLinearMap.ext fun _ => rfl
  obtain ⟨hfr, hi⟩ := isFredholm_of_comp_inr (L := L s ∘L a) (ha ▸ h.isFredholm s)
  refine ⟨univ, Ψ ∘ φ, isOpen_univ, (hΨ.comp (σ.contDiff.sub contDiff_const)).contDiffOn,
    mem_univ _, ?_, ?_, ?_, ?_, fun N hN' => ?_⟩
  · rw [comp_apply, h0]
    exact s.equation_zero hP hN hA₀ hC hd
  · rw [hF, h0, hΨ0]
    exact hs.comp fun x => ⟨((x.1.2, x.2), x.1.1), rfl⟩
  · rw [hF, h0, hΨ0]
    exact hfr
  · rw [hF, h0, hΨ0]
    refine hi.trans_lt ?_
    rw [ha]
    exact (congrArg (· + _) (h.index_eq s)).trans_lt hn
  · obtain ⟨C₀, hC₀⟩ := h.exists_hasGap s
    obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet s
    rw [← Prod.mk_zero_zero, nhds_prod_eq] at hN'
    obtain ⟨N₁, hN₁, N₂, hN₂, hsub⟩ := mem_prod_iff.1 hN'
    have h1 : ∀ᶠ y : SolutionSpace he P A₀ in 𝓝 s, y.time.2 - s.time.2 ∈ N₁ :=
      ((continuous_snd.comp continuous_time).sub continuous_const).continuousAt.preimage_mem_nhds
        (by simpa)
    filter_upwards [h1, eventually_exists_isTranslate hP hN hA₀ hC hd hχ hτ hC₀ hr hreg hN₂] with y
      hy ⟨g, J, hJ, hy0, hyJ⟩ hyC
    have h2 : φ ((y.time.2 - s.time.2, J), y.time.1) = (y.time - s.time, J) := by
      simp [φ, σ, Prod.ext_iff]
    refine ⟨(y.time.2 - s.time.2, J), hsub ⟨hy, hJ⟩, by rwa [comp_apply, h2], fun h3 => hyC.2 ?_⟩
    rw [hF, h2] at h3
    obtain ⟨C₁, hC₁⟩ := h.exists_hasGap (g • y)
    have h4 := surjective_linearisation_smul hP hN hA₀ hC hd (.inr ℝ W T) g⁻¹
      (hyJ.surjective_linearisation hP hN hA₀ hC hd (.inr ℝ W T) hτ hC₁ (h.isFredholm _) h3)
    rwa [inv_smul_smul] at h4

/-- **Small regular parameters.**  If all solutions with the parameters `(0, t)`, for `t` in the
closed set `K`, are regular, and if the solutions with small parameters `w` are compact modulo gauge
transformations, then there are arbitrarily small `w` for which all solutions with the parameters
`(w, t)` are regular for fixed `w`. -/
theorem exists_small_surjective_linearisation {K : Set T} (hK : IsClosed K)
    (hreg : ∀ z : SolutionSpace he P A₀, z.time.1 = 0 → z.time.2 ∈ K →
      Surjective (z.linearisation hP hN hA₀ ht.out hC hd))
    (hcompact : ∀ y : ℕ → SolutionSpace he P A₀, Tendsto (fun n => (y n).time.1) atTop (𝓝 0) →
      (∀ n, (y n).time.2 ∈ K) → ∃ (z : SolutionSpace he P A₀) (φ : ℕ → ℕ)
        (g : ℕ → nearGauge e q A₀), StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) : ∃ w : W, ‖w‖ < ε ∧ ∀ z : SolutionSpace he P A₀, z.time.1 = w →
      z.time.2 ∈ K → Surjective (z.linearisation hP hN hA₀ ht.out hC hd ∘L
        (ContinuousLinearMap.inr ℝ W T).prodMap (.id ℝ _)) := by
  obtain ⟨S, -, hS, hS'⟩ := h.exists_isGδ_surjective_linearisation hn hc hχ hτ
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ z : SolutionSpace he P A₀, ‖z.time.1‖ < δ → z.time.2 ∈ K →
      Surjective (z.linearisation hP hN hA₀ ht.out hC hd) := by
    by_contra! h'
    choose y hy hyK hyn using fun n : ℕ => h' (1 / (n + 1)) Nat.one_div_pos_of_nat
    have h1 : Tendsto (fun n => (y n).time.1) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hy n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨z, φ, g, hφ, hz⟩ := hcompact y h1 hyK
    have h2 : Tendsto (fun n => (g n • y (φ n)).time) atTop (𝓝 z.time) :=
      (continuous_time.tendsto z).comp hz
    have h3 : z.time.1 = 0 := tendsto_nhds_unique ((continuous_fst.tendsto _).comp h2)
      (h1.comp hφ.tendsto_atTop)
    have h4 : z.time.2 ∈ K := hK.mem_of_tendsto ((continuous_snd.tendsto _).comp h2)
      (Eventually.of_forall fun n => hyK (φ n))
    obtain ⟨C₀, hC₀⟩ := h.exists_hasGap z
    obtain ⟨r, hr, hreg'⟩ := h.exists_isSmoothJet z
    have h5 := eventually_surjective_linearisation hP hN hA₀ hC hd (.id ℝ (W × T)) hχ hτ hC₀ hr
      hreg' (h.isFredholm z) (hreg z h3 h4)
    obtain ⟨n, hn⟩ := (hz.eventually h5).exists
    have h6 := surjective_linearisation_smul hP hN hA₀ hC hd (.id ℝ (W × T)) (g n)⁻¹ hn
    rw [inv_smul_smul] at h6
    exact hyn _ h6
  obtain ⟨w, hwS, hw⟩ := hS.exists_mem_open Metric.isOpen_ball
    ⟨(0 : W), Metric.mem_ball_self (lt_min hδ hε)⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hw
  exact ⟨w, hw.2, fun z hz hzK => hS' z (hz ▸ hwS) (hδ' z (hz ▸ hw.1) hzK)⟩

end IsFredholmFamily

end FurtherProofs.PropertyP
