/-
Solutions at which all conditions hold become transverse by small changes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.StrataDescent
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.RegularGauge

/-!
# Regular solutions with insertions

In an adjustable class of families of equations without solutions in strata of negative dimension,
small changes make the solutions at which all conditions hold transverse, if their expected
dimension is zero.  Without parameters the equation and the insertions are in general position then.

## Main results

* `FurtherProofs.PropertyP.IsAdjustable.exists_frequently_isTransverse`: finitely many classes.
* `FurtherProofs.PropertyP.IsAdjustable.exists_isInGeneralPosition`: **general position**.
* `FurtherProofs.PropertyP.IsAdjustable.exists_isTransverse`: **transverse paths**.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

section Admissible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {ι κ ν Φ T : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ Φ}
  {W : T → ι → κ → M → ℝ} {φ : T → ι → M → Φ} {ρ : T → ℝ} {t : T}

/-- The changed insertions are admissible. -/
theorem Adjustment.isAdmissible (L : Adjustment C ν) (hC : (C.vary (W t) (φ t)).IsAdmissible P)
    (p : (ι → ν → ℝ) × (ι → Φ)) : (L.insertions W φ ρ (p, t)).IsAdmissible P := by
  have hsub : ∀ i k, tsupport (fun x => ρ t * p.1 i k * L.weight i k x) ⊆ tsupport (L.weight i k) :=
    fun i k => tsupport_mul_subset_right
  exact
  { isOpen_region := hC.isOpen_region
    isOpen_domain := hC.isOpen_domain
    domain_subset := hC.domain_subset
    disjoint_support := hC.disjoint_support
    isTransportWeight := fun i =>
      ⟨Sum.rec (hC.isTransportWeight i).contMDiff fun k =>
          contMDiff_const.mul ((L.isTransportWeight i).contMDiff k),
        Sum.rec (hC.isTransportWeight i).tsupport_subset fun k =>
          (hsub i k).trans ((L.isTransportWeight i).tsupport_subset k)⟩
    point_mem := fun i => Sum.rec (hC.point_mem i) fun k x _ hx s _ =>
      L.runsIn i k x ((L.isTransportWeight i).tsupport_subset k (hsub i k hx)) s
    contMDiff_place := fun i => (hC.contMDiff_place i).add
      ((contMDiff_const.mul (L.contMDiff_cutoff i)).smul contMDiff_const) }

end Admissible

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ ν T : Type*} [Fintype κ] [Fintype ν] [Fintype ι]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {C : Insertions e G ι κ ℂ} {L : Adjustment C ν} {F : ι → κ → Set M} {W : T → ι → κ → M → ℝ}
  {φ : T → ι → M → ℂ} {ρ : T → ℝ} {K : Set T} {S : Set (FiniteTerm I e q)}
  {dim : (Fin 4 → M → ℍ[ℝ]) → ℤ} {𝒜 : Set (T → Perturbation (I := I) e q)}

namespace IsAdjustable

variable (h : IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜) {P : T → Perturbation (I := I) e q}
  (hP : P ∈ 𝒜) {ζ : ℕ → M → ℝ} (hζ : IsSlowCutoff e G ζ) {τ : M → ℝ} (hτ : IsExhaustion e τ)
  {p₀ : (ι → ν → ℝ) × (ι → ℂ)}
  (hp₀ : ∀ t ∈ K, ∀ i, ∀ x ∈ C.domain i, Insertions.addShifts φ L.cutoff ρ (p₀, t) i x = 0 →
    ∀ᶠ y in 𝓝 x, L.cutoff i y = 1)
  (hn : ∀ t ∈ K, (L.insertions W φ ρ (p₀, t)).LeDim he (P t) dim 0) {μ : Type*} [Fintype μ]
  {Q : μ → Perturbation (I := I) e q} {c : μ → T → ℝ} (hPQ : IsPerturbationPath P Q c)
  (hc : ∀ m, ContDiff ℝ 2 (c m)) {A₀ : Fin 4 → M → ℍ[ℝ]} (hA₀ : ∃ b, ∀ i x, ‖A₀ i x‖ ≤ b)
  (hF : ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S → IsFredholmFamily
    (hPQ.termFamily (fun m : R => m.1.2) (h.contDiff.of_le one_le_two)) hN hA₀ ht.out hC₁ hd
      (dim A₀))

include hP hc hF in
/-- **General position where `ρ` vanishes** gives transverse insertions there. -/
private theorem isTransverse_of_eq_zero (hdim : dim A₀ = 2 * Fintype.card ι)
    (z : SolutionSpace he P A₀) {x : ι → M} (hz : z.time ∈ K) (h0 : ρ z.time = 0)
    (hx : z.Meets (C.addPaths L.path) (fun t => Insertions.addWeights W L.weight ρ (p₀, t))
      (fun t => Insertions.addShifts φ L.cutoff ρ (p₀, t)) x) :
    z.IsTransverse hPQ hN hA₀ hC₁ hd (C.addPaths L.path)
      (fun t => Insertions.addWeights W L.weight ρ (p₀, t))
      (fun t => Insertions.addShifts φ L.cutoff ρ (p₀, t)) (0 : T →L[ℝ] T) x := by
  have hP₁ := (hPQ.termFamily (fun m : (∅ : Finset (FiniteTerm I e q)) => m.1.2)
    (h.contDiff.of_le one_le_two)).comp (f := fun t : T => (0, t))
      (contDiff_const.prodMk contDiff_id)
  have hF₁ := (hF ∅ (by simp)).comp (f := fun t : T => (0, t)) (contDiff_const.prodMk contDiff_id)
  have heq : ∀ t {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A →
      ((termFamily P (fun m : (∅ : Finset (FiniteTerm I e q)) => m.1.1) ρ ∘
        fun t => (0, t)) t).toFun A = (P t).toFun A := fun t A _ => by
    simp [termFamily, Perturbation.addTerms_toFun]
  let z₁ : SolutionSpace he (termFamily P (fun m : (∅ : Finset (FiniteTerm I e q)) => m.1.1) ρ ∘
    fun t => (0, t)) A₀ := ⟨z.time, z.form, (isSolution_congr (heq _)).2 z.isSolution, z.isNear⟩
  have hm := z.memLp_deformationPotential hN hA₀
  have hD := (isLinearization_congr (heq _) ht.out hC₁ hd z.isSolution.isConnection hm).1
    (z₁.isLinearization_linearisation hP₁ hN hA₀ hC₁ hd ht.out)
  have hval : (C.vary (W z.time) (φ z.time)).value q z.form x = 0 :=
    (Insertions.value_addPaths_of_eq_zero z.form x (.inl h0)).symm.trans hx.2
  have h1 := (isRegularInsertion_congr (heq _) ht.out hC₁ hd z.isSolution.isConnection hm).2
    ((h.isInGeneralPosition hP hz h0).isRegularInsertion z.isSolution (z.exists_norm_form_le hA₀) hD
      hx.1 hval ((hF₁.index_eq z₁).trans hdim))
  have h2 := (hF₁.isRegularInsertion_iff_isTransverse (T := T) (y := z₁) (by
    rw [hdim, Complex.finrank_real_complex]
    push_cast
    ring) (Sum.rec hc fun _ => h.contDiff.mul contDiff_const) h.isFamily
      (fun i => .of_forall fun t => h.disjoint_support_termFamily hP (by simp) i _ t)
      fun i => h.domain_subset i (hx.1 i)).1 h1
  have h3 := SolutionSpace.linearisation_congr hN hA₀ ht.out hC₁ hd hP₁ hPQ (y := z₁) (z := z) rfl
    fun hA => (heq _ hA).symm
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨⟨t, J⟩, rfl⟩ := h2.surjective_linearisation v
    exact ⟨(0, J), h3 J⟩
  · obtain ⟨t, J, w, ξ, h4, h5, h6⟩ := h2.exists_eq v
    exact ⟨0, J, w, ξ, (h3 J).trans h4, h5,
      (Insertions.familyDeriv_addPaths_of_eq_zero z.form x (.inl h0) rfl (components w) ξ).trans h6⟩

include hP hζ hτ hp₀ hn hc in
/-- **Transverse insertions** for finitely many classes of solutions, by small changes. -/
theorem exists_frequently_isTransverse (hT : finrank ℝ T ≤ 1)
    (hF : ∀ {A₀ : Fin 4 → M → ℍ[ℝ]} (hA₀ : ∃ b, ∀ i x, ‖A₀ i x‖ ≤ b) {t : T}, t ∈ K →
      IsSolution he (P t) A₀ → ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S → IsFredholmFamily
        (hPQ.termFamily (fun m : R => m.1.2) (h.contDiff.of_le one_le_two)) hN hA₀ ht.out hC₁ hd
          (dim A₀))
    (s : Finset (Fin 4 → M → ℍ[ℝ])) (hs : ∀ B ∈ s, (∃ b, ∀ i x, ‖B i x‖ ≤ b) ∧
      dim B = 0 + 2 * Fintype.card ι ∧ ∃ t ∈ K, IsSolution he (P t) B) :
    ∃ R : Finset (FiniteTerm I e q), ↑R ⊆ S ∧
      ∃ᶠ r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) in 𝓝 0, ∀ B ∈ s, ∀ (hB : ∃ b, ∀ i x, ‖B i x‖ ≤ b)
        (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ fun t => (r.1, t)) B) x,
        z.time ∈ K → z.Meets (C.addPaths L.path)
          (Insertions.addWeights W L.weight ρ ∘ fun t => (p₀ + r.2, t))
          (Insertions.addShifts φ L.cutoff ρ ∘ fun t => (p₀ + r.2, t)) x →
        z.IsTransverse ((hPQ.termFamily (fun m => m.1.2) (h.contDiff.of_le one_le_two)).comp
          (contDiff_const.prodMk contDiff_id)) hN hB hC₁ hd (C.addPaths L.path)
          (Insertions.addWeights W L.weight ρ ∘ fun t => (p₀ + r.2, t))
          (Insertions.addShifts φ L.cutoff ρ ∘ fun t => (p₀ + r.2, t)) (.id ℝ T) x := by
  refine exists_finset_frequently s fun B hBs => ?_
  obtain ⟨hb, hdim, t₀, ht₀, hB⟩ := hs B hBs
  obtain ⟨R₀, hR₀, h1⟩ := h.exists_isGδ_isTransverse hP hn (.refl ι) hb ⟨hb, P, hP, t₀, ht₀, hB⟩
    hdim hPQ hc (hF hb ht₀ hB) hζ hτ hp₀ le_rfl (by omega) fun z x hz hx h0 =>
      h.isTransverse_of_eq_zero hP hPQ hc hb (hF hb ht₀ hB) (hdim.trans (zero_add _)) z hz h0 hx
  refine ⟨R₀, hR₀, fun R hRR hR => ?_⟩
  obtain ⟨U, hU, hUd, h2⟩ := h1 R hRR hR
  refine ⟨U, hU, hUd, h2.mono fun r hr hrU hB z x hz hx => ?_⟩
  obtain ⟨h3, h4⟩ := hr hrU z x hz ⟨hx.1, funext fun j =>
    (L.value_insertions id (fun _ => rfl) (fun _ => rfl) z.time z.form x j).trans (congrFun hx.2 j)⟩
  refine ⟨h3, fun v => ?_⟩
  obtain ⟨t, J, w, ξ, h5, h6, h7⟩ := h4 v
  exact ⟨t, J, w, ξ, h5, h6, (L.familyDeriv_insertions (h.contDiff.differentiable two_ne_zero _) p₀
    r.2 t z.form (components w) x ξ).symm.trans h7⟩

include h hP hζ hτ in
/-- **General position** is reached by small changes if there are no parameters. -/
theorem exists_isInGeneralPosition (hT : finrank ℝ T = 0)
    (hadm : ∀ P ∈ 𝒜, ∀ t ∈ K, (C.vary (W t) (φ t)).IsAdmissible (P t))
    {U : Set ((ι → ν → ℝ) × (ι → ℂ))} (hU : U ∈ 𝓝 0) : ∃ P' ∈ 𝒜, ∃ p ∈ U, ∀ t ∈ K,
      IsInGeneralPosition he (P' t) (L.insertions W φ ρ (p, t)) := by
  obtain ⟨V, hVU, hV, hV0⟩ := mem_nhds_iff.1 (inter_mem hU h.eventually_cutoff_eq_one)
  obtain ⟨P₁, hP₁, p₁, hp₁, hn⟩ := h.exists_leDim_zero hP hζ hτ (by omega) (hV.mem_nhds hV0)
  obtain ⟨m, Q, c, hPQ, hc, hF⟩ := h.exists_isFredholmFamily hP₁
  obtain ⟨S₁, hS₁, hS₁'⟩ := h.exists_finset_inClass hP₁ hn Finset.univ
  obtain ⟨R, hR, h1⟩ := h.exists_frequently_isTransverse hP₁ hζ hτ (hVU hp₁).2 hn hPQ hc
    (by omega) hF S₁ hS₁
  have hp : Tendsto (fun r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) => p₁ + r.2) (𝓝 0) (𝓝 p₁) :=
    (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  obtain ⟨r, hr, hr1, hr2, hrV⟩ := (h1.and_eventually
    (((continuous_fst.tendsto 0).prodMk_nhds hp |>.eventually (h.eventually_leDim hP₁ hn hR
      (Z := fun J A => J = Finset.univ → ∃ B ∈ S₁, InClass e q B A)
      (fun J A _ B _ hAB hB hJ => (hB hJ).imp fun B' hB' => ⟨hB'.1, hAB.trans hB'.2⟩)
      fun t ht A hA hb J x hx hdim hJ => hS₁' t ht A hA hb x (hJ ▸ hx) (hJ ▸ hdim))).and
        (((continuous_fst.tendsto 0).eventually (h.termFamily_mem hP₁ hR)).and
          (hp (hV.mem_nhds hp₁))))).exists
  refine ⟨_, hr2, _, (hVU hrV).1, fun t ht' => ⟨fun {A x J D} hA hb hD hJ => ?_,
    fun {A x D} hA hb hD hx h0 hi => ?_⟩⟩
  · rw [h.index_eq hr2 ht' hA hb hD, ← zero_add (2 * (J.card : ℤ))]
    exact (hr1 t ht' A hA hb J x hJ).1
  · obtain ⟨B, hBs, u, hu, hnear⟩ := (hr1 t ht' A hA hb Finset.univ x
      fun i _ => ⟨hx i, congrFun h0 i⟩).2 (by
        rw [← h.index_eq hr2 ht' hA hb hD, hi, Finset.card_univ, zero_add]) rfl
    obtain ⟨hB, hdim, t₀, ht₀, hBt⟩ := hS₁ B hBs
    have hfam := L.isFamily h.isFamily h.contDiff
    have hval := hfam.value_gaugeTransform_eq_zero ht.out he hA.isConnection hu
      (z := (p₁ + r.2, t)) h0
    have hA' := hA.gaugeTransform hu ht.out
    let z : SolutionSpace he (termFamily P₁ (fun m : R => m.1.1) ρ ∘ fun t => (r.1, t)) B :=
      ⟨t, gaugeTransform e u A, hA', hnear⟩
    have h2 := hr B hBs hB z x ht' ⟨hx, hval⟩
    have : Subsingleton T := finrank_zero_iff.1 hT
    have hid : ContinuousLinearMap.id ℝ T = 0 :=
      ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _
    rw [hid] at h2
    have h3 := (((hF hB ht₀ hBt R hR).comp
      (contDiff_const.prodMk contDiff_id)).isRegularInsertion_iff_isTransverse (by
        rw [hdim, Complex.finrank_real_complex, Finset.card_univ]
        push_cast
        ring) (Sum.rec hc fun _ => h.contDiff.mul contDiff_const) (hfam.comp
          (contDiff_const.prodMk contDiff_id : ContDiff ℝ (2 : ℕ) fun t : T => (_, t)))
      (fun i => .of_forall fun t => h.disjoint_support_termFamily hP₁ hR i _ t)
      fun i => h.domain_subset i (hx i)).2 h2
    obtain ⟨v, hv, hvA⟩ := IsGaugeEquivalent.symm ⟨u, hu, rfl⟩
    obtain ⟨N, hN'⟩ := hN
    have h4 := h3.gaugeTransform ht.out hC₁ hd hN' (L.isAdmissible (hadm _ hr2 t ht') _)
      hA'.isConnection (z.exists_norm_form_le hB) hv (hvA ▸ hb) hval
    rwa [hvA] at h4

include h hP hζ hτ in
/-- **Transverse paths.**  By small changes of a path the insertions become transverse at the
solutions near `A₀`, and the strata of negative dimension become empty. -/
theorem exists_isTransverse (hT : finrank ℝ T ≤ 1) (hdim : ∀ A ∈ boundedSolutions he 𝒜 K,
      IsNear e A A₀ → dim A = 2 * Fintype.card ι) {U : Set ((ι → ν → ℝ) × (ι → ℂ))} (hU : U ∈ 𝓝 0) :
    ∃ P' ∈ 𝒜, ∃ p ∈ U, (∀ t ∈ K, (L.insertions W φ ρ (p, t)).LeDim he (P' t) dim 0) ∧
      ∀ {μ : Type*} [Fintype μ] {Q : μ → Perturbation (I := I) e q} {c : μ → T → ℝ}
        (hPQ : IsPerturbationPath P' Q c) (z : SolutionSpace he P' A₀) x, z.time ∈ K →
        z.Meets (C.addPaths L.path) (Insertions.addWeights W L.weight ρ ∘ fun t => (p, t))
          (Insertions.addShifts φ L.cutoff ρ ∘ fun t => (p, t)) x →
        z.IsTransverse hPQ hN hA₀ hC₁ hd (C.addPaths L.path)
          (Insertions.addWeights W L.weight ρ ∘ fun t => (p, t))
          (Insertions.addShifts φ L.cutoff ρ ∘ fun t => (p, t)) (.id ℝ T) x := by
  obtain ⟨V, hVU, hV, hV0⟩ := mem_nhds_iff.1 (inter_mem hU h.eventually_cutoff_eq_one)
  obtain ⟨P₁, hP₁, p₁, hp₁, hn⟩ := h.exists_leDim_zero hP hζ hτ hT (hV.mem_nhds hV0)
  by_cases hex : ∃ z : SolutionSpace he P₁ A₀, z.time ∈ K
  swap
  · exact ⟨P₁, hP₁, p₁, (hVU hp₁).1, hn, fun _ z _ hz => absurd ⟨z, hz⟩ hex⟩
  obtain ⟨z₀, hz₀⟩ := hex
  obtain ⟨m, Q, c, hPQ, hc, hF⟩ := h.exists_isFredholmFamily hP₁
  have hb := z₀.exists_norm_form_le hA₀
  obtain ⟨R, hR, h1⟩ := h.exists_frequently_isTransverse hP₁ hζ hτ (hVU hp₁).2 hn hPQ hc hT hF
    {z₀.form} fun B hB => by
      rw [Finset.mem_singleton.1 hB]
      exact ⟨hb, (hdim _ ⟨hb, P₁, hP₁, _, hz₀, z₀.isSolution⟩ z₀.isNear).trans (zero_add _).symm, _,
        hz₀, z₀.isSolution⟩
  have hp : Tendsto (fun r : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) => p₁ + r.2) (𝓝 0) (𝓝 p₁) :=
    (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  obtain ⟨r, hr, hr1, hr2, hrV⟩ := (h1.and_eventually
    (((continuous_fst.tendsto 0).prodMk_nhds hp |>.eventually (h.eventually_leDim hP₁ hn hR
      (Z := fun _ _ => True) (by simp) (by simp))).and
        (((continuous_fst.tendsto 0).eventually (h.termFamily_mem hP₁ hR)).and
          (hp (hV.mem_nhds hp₁))))).exists
  refine ⟨_, hr2, _, (hVU hrV).1, fun t ht A hA hb J x hx => (hr1 t ht A hA hb J x hx).1,
    fun hPQ' z x hz hx => ?_⟩
  have h2 := (hr _ (Finset.mem_singleton_self _) hb ⟨z.time, z.form, z.isSolution,
    z.isNear.trans z₀.isNear.symm⟩ x hz hx).of_path hPQ'
  exact ⟨h2.1, h2.2⟩

end IsAdjustable

end FurtherProofs.PropertyP
