/-
Generic weights and places for solutions of the equation of anti-self-duality with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ConditionParameters
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Chart
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Transverse

/-!
# Generic insertions

Let the equation and the conditions of insertions depend on parameters in two spaces `R` and `T`.
For generic values in `R`, the equation and the conditions are transverse with the parameters in
`T` as variables, wherever they are transverse with all parameters as variables.

## Main results

* `FurtherProofs.PropertyP.IsFredholmFamily.exists_isGδ_isTransverse`: the theorem.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ T : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {y : SolutionSpace he P A₀}

variable {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ' Φ} {n : ℕ} {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {φ : Λ → ι → M → Φ}

namespace SolutionSpace

/-- **Solutions and points near `y` and `x'`**, which are given by coordinates at `z` and `x`, have
coordinates at `y` and `x'` of proportional size. -/
private theorem exists_transition {z : SolutionSpace he P A₀} {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q y.form C₀) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → y.equation hP hN hA₀ ht.out hC₁ hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K) (hC : C.IsFamily n F W φ)
    {V V' : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) → ι → ℍ[ℝ] × Φ}
    {x x' : ι → M} {u₀ : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ])}
    (hV : ∀ᶠ u in 𝓝 u₀, z.equation hP hN hA₀ ht.out hC₁ hd u.1 = 0 → ∃ y', z.IsTranslate u.1 y' ∧
      V u = (C.vary (W y'.time) (φ y'.time)).value q y'.form fun i => frameShift e (x i) (u.2 i))
    (hV' : ∀ᶠ u in 𝓝 0, y.equation hP hN hA₀ ht.out hC₁ hd u.1 = 0 → ∃ y', y.IsTranslate u.1 y' ∧
      V' u = (C.vary (W y'.time) (φ y'.time)).value q y'.form fun i => frameShift e (x' i) (u.2 i))
    {g : nearGauge e q A₀} (h : z.IsTranslate u₀.1 (g • y))
    (hx : ∀ i, frameShift e (x i) (u₀.2 i) = x' i)
    (hx' : ∀ i, ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) I ∞ (frameShift e (x i)) (u₀.2 i)) :
    ∃ K, ∀ᶠ u in 𝓝 u₀, z.equation hP hN hA₀ ht.out hC₁ hd u.1 = 0 → V u = 0 → ∃ J ξ,
      y.equation hP hN hA₀ ht.out hC₁ hd (u.1.1 - u₀.1.1, J) = 0 ∧
        V' ((u.1.1 - u₀.1.1, J), ξ) = 0 ∧ ‖J‖ ≤ K * ‖u - u₀‖ ∧ ‖ξ‖ ≤ K * ‖u - u₀‖ := by
  obtain ⟨K₁, hK₁⟩ := h.exists_transition hP hN hA₀ hC₁ hd hχ hτ hgap hr hreg
  choose K₂ hK₂ using fun i => exists_frameShift_eq_norm_le he (hx' i)
  set K : ℝ := 1 + K₁ + ∑ i, |K₂ i|
  have hK₁' : (K₁ : ℝ) ≤ K := by
    have h1 : 0 ≤ ∑ i, |K₂ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    simp only [K]
    linarith
  have hK₂' : ∀ i, K₂ i ≤ K := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => |K₂ i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    have h2 := K₁.2
    have h3 := le_abs_self (K₂ i)
    simp only [K]
    linarith [K₁.coe_nonneg]
  have hK : 1 ≤ K := by
    have h1 : 0 ≤ ∑ i, |K₂ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    simp only [K]
    linarith [K₁.coe_nonneg]
  obtain ⟨ε, hε, hεV⟩ := Metric.eventually_nhds_iff_ball.1 hV'
  have h1 : ∀ᶠ u in 𝓝 u₀, K * ‖u - u₀‖ < ε := by
    have h2 : Continuous fun u => K * ‖u - u₀‖ := by fun_prop
    exact h2.continuousAt.eventually_lt_const (by simpa using hε)
  have h2 : ∀ᶠ u : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) in 𝓝 u₀,
      ∀ i, ∃ ζ, frameShift e (x' i) ζ = frameShift e (x i) (u.2 i) ∧
        ‖ζ‖ ≤ K₂ i * ‖u.2 i - u₀.2 i‖ := eventually_all.2 fun i => by
    have h3 := hK₂ i
    rw [hx i] at h3
    exact ((continuous_apply i).comp continuous_snd).continuousAt.eventually h3
  refine ⟨K, ?_⟩
  filter_upwards [hV, continuous_fst.continuousAt.eventually hK₁, h1, h2] with u hu hu₁ huε hu₂ h0
    hVu
  obtain ⟨y', hy', hVy⟩ := hu h0
  obtain ⟨g', J, hJ, hJ0, hJy⟩ := hu₁ y' hy'
  choose ξ hξ hξn using hu₂
  have ht' : y'.time - y.time = u.1.1 - u₀.1.1 := by
    have h3 : y.time = z.time + u₀.1.1 := h.time_eq
    rw [hy'.time_eq, h3, add_sub_add_left_eq_sub]
  have hn : ‖u.1 - u₀.1‖ ≤ ‖u - u₀‖ := le_max_left _ _
  have hJK : ‖J‖ ≤ K * ‖u - u₀‖ := hJ.trans (mul_le_mul hK₁' hn (norm_nonneg _) (by linarith))
  have hξK : ‖ξ‖ ≤ K * ‖u - u₀‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
    have h4 : ‖u.2 i - u₀.2 i‖ ≤ ‖u - u₀‖ := (norm_le_pi_norm (u.2 - u₀.2) i).trans
      (le_max_right _ _)
    exact (hξn i).trans ((mul_le_mul_of_nonneg_right (hK₂' i) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h4 (by linarith)))
  rw [ht'] at hJ0 hJy
  refine ⟨J, ξ, hJ0, ?_, hJK, hξK⟩
  have h5 : ((u.1.1 - u₀.1.1, J), ξ) ∈ Metric.ball
      (0 : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ])) ε := by
    rw [mem_ball_zero_iff, Prod.norm_mk, Prod.norm_mk]
    refine max_lt (max_lt ?_ (hJK.trans_lt huε)) (hξK.trans_lt huε)
    refine lt_of_le_of_lt ?_ huε
    have h6 : ‖u.1.1 - u₀.1.1‖ ≤ ‖u - u₀‖ := (le_max_left _ _).trans hn
    nlinarith [norm_nonneg (u - u₀)]
  obtain ⟨y₁, hy₁, hVy₁⟩ := hεV _ h5 hJ0
  rw [hVy₁, hy₁.eq hJy, time_smul, form_smul]
  refine hC.value_gaugeTransform_eq_zero ht.out he y'.isSolution.isConnection (g'⁻¹).2.1 ?_
  simp only [hξ]
  exact hVy.symm.trans hVu

variable (C W φ) in
/-- The conditions `V` in local coordinates at the solution `y` and the points `x`. -/
private structure IsValueMap (y : SolutionSpace he P A₀) (x : ι → M)
    (V : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) → ι → ℍ[ℝ] × Φ)
    (D : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ) :
    Prop where
  contDiffAt : ContDiffAt ℝ (2 : ℕ) V 0
  hasFDerivAt : HasFDerivAt V D 0
  eventually_eq : ∀ᶠ u in 𝓝 0, y.equation hP hN hA₀ ht.out hC₁ hd u.1 = 0 → ∃ y',
    y.IsTranslate u.1 y' ∧ V u = (C.vary (W y'.time) (φ y'.time)).value q y'.form
      fun i => frameShift e (x i) (u.2 i)
  eq_familyDeriv (v w ξ) : y.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 →
    (∀ i, HasValueOn v.2 (C.region i) w) →
      D (v, ξ) = C.familyDeriv q W φ y.time v.1 y.form (components w) x ξ

private theorem exists_isValueMap [FiniteDimensional ℝ Λ] (hc : ∀ m, ContDiff ℝ 2 (c m)) {r : ℝ}
    (hr : 0 < r)
    (hreg : ∀ s J, ‖s‖ < r → ‖J‖ < r → y.equation hP hN hA₀ ht.out hC₁ hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hfred : (y.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ Λ _).IsFredholm)
    (hsurj : Surjective (y.linearisation hP hN hA₀ ht.out hC₁ hd))
    (hC : C.IsFamily 2 F W φ) (hCP : ∀ i, ∀ᶠ t in 𝓝 y.time, Disjoint (C.region i) (P t).support)
    {x : ι → M} (hx : ∀ i, x i ∈ C.region i) :
    ∃ V D, IsValueMap hP hN hA₀ hC₁ hd C W φ y x V D := by
  have hker := (isFredholm_of_comp_inr hfred).1.finite_ker
  have := FiniteDimensional.complete ℝ Λ
  have hs : ∀ᶠ u in 𝓝 0, y.equation hP hN hA₀ ht.out hC₁ hd u = 0 → ∃ y', y.IsTranslate u y' := by
    filter_upwards [Metric.ball_mem_nhds _ hr] with u hu h0
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hu
    obtain ⟨w, hw, hb⟩ := hreg _ _ hu.1 hu.2 h0
    obtain ⟨y', h1, h2⟩ := y.exists_of_equation_eq_zero hP hN hA₀ ht.out hC₁ hd hw hb h0
    exact ⟨y', h1, by rw [h2, add_sub_cancel_left]; exact hw⟩
  obtain ⟨V, D, hV, hVD, hVy, hD⟩ := y.exists_valueMap hP hN hA₀ hC₁ hd two_ne_zero
    (contDiff_two_pathMap _ _ hC₁ hd hP _ _ hc).contDiffAt hsurj hs hC hCP hx
  refine ⟨V, D, hV, hVD, ?_, hD⟩
  filter_upwards [hVy, continuous_fst.continuousAt.eventually hs] with u hu hu' h0
  obtain ⟨y', hy'⟩ := hu' h0
  exact ⟨y', hy', hu h0 y' hy'⟩

end SolutionSpace

variable {hP hN hA₀ hC₁ hd} in
/-- The derivative of the conditions on the kernel of the linearised equation extends to a bounded
operator. -/
theorem IsFredholmFamily.exists_eq_familyDeriv [FiniteDimensional ℝ Λ] {m : ℤ}
    (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd m) (hc : ∀ m, ContDiff ℝ 2 (c m))
    (hsurj : Surjective (y.linearisation hP hN hA₀ ht.out hC₁ hd)) (hC : C.IsFamily 2 F W φ)
    (hCP : ∀ i, ∀ᶠ t in 𝓝 y.time, Disjoint (C.region i) (P t).support) {x : ι → M}
    (hx : ∀ i, x i ∈ C.region i) :
    ∃ D : (Λ × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ,
      ∀ v w ξ, y.linearisation hP hN hA₀ ht.out hC₁ hd v = 0 →
        (∀ i, HasValueOn v.2 (C.region i) w) →
          D (v, ξ) = C.familyDeriv q W φ y.time v.1 y.form (components w) x ξ := by
  obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet y
  obtain ⟨V, D, hD⟩ := SolutionSpace.exists_isValueMap hP hN hA₀ hC₁ hd hc hr hreg (h.isFredholm y)
    hsurj hC hCP hx
  exact ⟨D, hD.eq_familyDeriv⟩

section Generic

open SolutionSpace

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [FiniteDimensional ℝ T] [FiniteDimensional ℝ Φ]
  {P : R × T → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → R × T → ℝ}
  {W : R × T → ι → κ' → M → ℝ} {φ : R × T → ι → M → Φ}

/-- **Generic insertions.**  For a dense `G_δ` of parameters `r`, transverse insertions with the
parameters `(r, t)` are transverse for fixed `r`. -/
theorem IsFredholmFamily.exists_isGδ_isTransverse {hP : IsPerturbationPath P Q c} {m : ℤ}
    (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd m)
    (hm : m + finrank ℝ T < 2 + Fintype.card ι * finrank ℝ Φ) (hc : ∀ m, ContDiff ℝ 2 (c m))
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    (hC : C.IsFamily 2 F W φ) (hCP : ∀ i t, Disjoint (C.region i) (P t).support) :
    ∃ S : Set R, IsGδ S ∧ Dense S ∧ ∀ (z : SolutionSpace he P A₀) (x : ι → M),
      (∀ i, x i ∈ C.region i) → (C.vary (W z.time) (φ z.time)).value q z.form x = 0 →
      z.time.1 ∈ S → z.IsTransverse hP hN hA₀ hC₁ hd C W φ (.id ℝ (R × T)) x →
        z.IsTransverse hP hN hA₀ hC₁ hd C W φ (.inr ℝ R T) x := by
  have := secondCountableTopology (he := he) (A₀ := A₀) P
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  let B : Set (SolutionSpace he P A₀ × (ι → M)) := {s | (∀ i, s.2 i ∈ C.region i) ∧
    (C.vary (W s.1.time) (φ s.1.time)).value q s.1.form s.2 = 0 ∧
    s.1.IsTransverse hP hN hA₀ hC₁ hd C W φ (.id ℝ (R × T)) s.2 ∧
    ¬ s.1.IsTransverse hP hN hA₀ hC₁ hd C W φ (.inr ℝ R T) s.2}
  have hCP' : ∀ (z : SolutionSpace he P A₀) i, ∀ᶠ t in 𝓝 z.time,
      Disjoint (C.region i) (P t).support := fun z i => .of_forall (hCP i)
  have hchart : ∀ s ∈ B, ∃ V D, IsValueMap hP hN hA₀ hC₁ hd C W φ s.1 s.2 V D := fun s hs => by
    obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet s.1
    exact exists_isValueMap hP hN hA₀ hC₁ hd hc hr hreg (h.isFredholm s.1)
      (Surjective.of_comp hs.2.2.1.surjective_linearisation) hC (hCP' s.1) hs.1
  choose! Γ D hΓ using hchart
  suffices h' : ∃ S : Set R, IsGδ S ∧ Dense S ∧ ∀ s : SolutionSpace he P A₀ × (ι → M),
      s.1.time.1 ∈ S → s ∉ B by
    obtain ⟨S, hS, hSd, hS'⟩ := h'
    exact ⟨S, hS, hSd, fun z x hx h0 hz hL => by_contra fun hn => hS' (z, x) hz ⟨hx, h0, hL, hn⟩⟩
  refine exists_isGδ_conditionOperator (Γ := Γ) (D := D)
    (Ψ := fun s => s.1.equation hP hN hA₀ ht.out hC₁ hd)
    (L := fun s => s.1.linearisation hP hN hA₀ ht.out hC₁ hd)
    (continuous_time.comp continuous_fst)
    (fun s hs => (contDiff_two_pathMap _ _ hC₁ hd hP _ _ hc).contDiffAt)
    (fun s hs => (hΓ s hs).contDiffAt) (fun s hs => hasFDerivAt_pathMap hP ht.out _ hC₁ hd _ _)
    (fun s hs => (hΓ s hs).hasFDerivAt) (fun s hs => s.1.equation_zero hP hN hA₀ hC₁ hd)
    (fun s hs => ?_) (fun s _ => ⟨h.isFredholm s.1, ?_⟩)
    (fun s hs => (surjective_conditionOperator_iff_isTransverse hP hN hA₀ hC₁ hd hC.isOpen_region
      (hCP' s.1) (hΓ s hs).eq_familyDeriv).2 hs.2.2.1)
    (fun s hs h => hs.2.2.2 ((surjective_conditionOperator_iff_isTransverse hP hN hA₀ hC₁ hd
      hC.isOpen_region (hCP' s.1) (hΓ s hs).eq_familyDeriv).1 h)) fun s hs N hN' => ?_
  · obtain ⟨y', hy', h1⟩ := (hΓ s hs).eventually_eq.self_of_nhds
      (s.1.equation_zero hP hN hA₀ hC₁ hd)
    rw [h1, hy'.eq s.1.isTranslate_zero]
    simpa using hs.2.1
  · have h1 := h.index_eq s.1
    have h2 : (finrank ℝ (ι → ℍ[ℝ]) : ℤ) = Fintype.card ι * 4 := by
      simp [finrank_pi_fintype, Quaternion.finrank_eq_four]
    have h3 : (finrank ℝ (ι → ℍ[ℝ] × Φ) : ℤ) =
        Fintype.card ι * (4 + finrank ℝ Φ) := by
      simp [finrank_pi_fintype, Quaternion.finrank_eq_four]
    rw [h1, h2, h3]
    linarith
  · obtain ⟨z, x⟩ := s
    have h1 : ∀ᶠ u : ((R × T) × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ]) in 𝓝 0,
        ∀ i, ContMDiffAt 𝓘(ℝ, ℍ[ℝ]) I ∞ (frameShift e (x i)) (u.2 i) := eventually_all.2 fun i =>
      ((continuous_apply i).comp continuous_snd).continuousAt.eventually
        eventually_contMDiffAt_frameShift
    obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff_ball.1
      ((eventually_of_mem hN' fun u hu => hu).and
        ((hΓ _ hs).eventually_eq.eventually_nhds.and h1))
    obtain ⟨C₀, hC₀⟩ := h.exists_hasGap z
    obtain ⟨r, hr, hreg⟩ := h.exists_isSmoothJet z
    have h2 : ∀ᶠ s' : SolutionSpace he P A₀ × (ι → M) in 𝓝 (z, x), s'.1.time - z.time ∈
        Metric.ball 0 ε := ((continuous_time.comp continuous_fst).sub
      continuous_const).continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds _ hε)
    have h3 := (continuous_fst.tendsto (z, x)).eventually (eventually_exists_isTranslate hP hN hA₀
      hC₁ hd hχ hτ hC₀ hr hreg (Metric.ball_mem_nhds _ hε))
    have h4 : ∀ᶠ s' : SolutionSpace he P A₀ × (ι → M) in 𝓝 (z, x), ∀ i, ∃ ξ ∈ Metric.ball 0 ε,
        frameShift e (x i) ξ = s'.2 i := eventually_all.2 fun i =>
      (((continuous_apply i).comp continuous_snd).tendsto (z, x)).eventually
        (eventually_exists_frameShift_eq he (x i) (Metric.ball_mem_nhds _ hε))
    filter_upwards [h2, h3, h4] with ⟨y, x'⟩ ht' ⟨g, J, hJ, hJ0, hJy⟩ hx' hs'
    choose ξ hξ hξx using hx'
    have hmem : ((y.time - z.time, J), ξ) ∈ Metric.ball
        (0 : ((R × T) × TwistedJets (twistForm q) imaginaryForms he) × (ι → ℍ[ℝ])) ε := by
      simp only [mem_ball_zero_iff, Prod.norm_mk, max_lt_iff, pi_norm_lt_iff hε] at ht' hJ hξ ⊢
      exact ⟨⟨ht', hJ⟩, hξ⟩
    obtain ⟨hN'', hVz, hsm⟩ := hεN _ hmem
    refine ⟨_, hN'', rfl, hJ0, ?_, ?_⟩
    · obtain ⟨y', hy', h5⟩ := hVz.self_of_nhds hJ0
      rw [h5, hy'.eq hJy, time_smul, form_smul]
      refine hC.value_gaugeTransform_eq_zero ht.out he y.isSolution.isConnection (g⁻¹).2.1 ?_
      simp only [hξx]
      exact hs'.2.1
    · obtain ⟨C₀', hC₀'⟩ := h.exists_hasGap y
      obtain ⟨r', hr', hreg'⟩ := h.exists_isSmoothJet y
      exact exists_transition hP hN hA₀ hC₁ hd hχ hτ hC₀' hr' hreg' hC hVz
        (hΓ _ hs').eventually_eq hJy hξx hsm

end Generic

end FurtherProofs.PropertyP
