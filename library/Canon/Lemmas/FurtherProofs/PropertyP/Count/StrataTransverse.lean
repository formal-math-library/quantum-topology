/-
The strata of lowest dimension become transverse by small changes of the equations and conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InsertionSequence
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Strata
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransverseIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TransverseTerms

/-!
# Transverse strata

In an adjustable class of families of equations, small multiples of finitely many terms and small
changes of the conditions make the strata of lowest dimension transverse.  If their dimension is
too small, they become empty.

## Main results

* `FurtherProofs.PropertyP.IsAdjustable.exists_isGδ_isTransverse`: transverse strata.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

section Extend

variable {ι ι' : Type*} (f : ι' ↪ ι)

/-- Functions on a subset are extended by zero continuously. -/
theorem continuous_extend_zero {V : Type*} [TopologicalSpace V] [Zero V] :
    Continuous fun v : ι' → V => extend f v 0 := by
  refine continuous_pi fun i => ?_
  by_cases h : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := h
    simpa only [f.injective.extend_apply] using continuous_apply j
  · simpa only [extend_apply' _ _ _ h] using continuous_const

end Extend

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι ι' κ ν T : Type*} [Fintype κ] [Fintype ν] [Fintype ι] [Fintype ι']
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {C : Insertions e G ι κ ℂ} {L : Adjustment C ν} {F : ι → κ → Set M} {W : T → ι → κ → M → ℝ}
  {φ : T → ι → M → ℂ} {ρ : T → ℝ} {K : Set T} {S : Set (FiniteTerm I e q)}
  {dim : (Fin 4 → M → ℍ[ℝ]) → ℤ} {𝒜 : Set (T → Perturbation (I := I) e q)}

namespace IsAdjustable

variable (h : IsAdjustable hN hC₁ hd L F W φ ρ K S dim 𝒜) {P : T → Perturbation (I := I) e q}
  (hP : P ∈ 𝒜) {p₀ : (ι → ν → ℝ) × (ι → ℂ)} {n : ℤ}
  (hn : ∀ t ∈ K, (L.insertions W φ ρ (p₀, t)).LeDim he (P t) dim n) (f : ι' ↪ ι)
  {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ S) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ b, ∀ i x, ‖A₀ i x‖ ≤ b) (hA₀' : A₀ ∈ boundedSolutions he 𝒜 K)
  (hdim : dim A₀ = n + 2 * Fintype.card ι')

omit [Fintype ι'] in
include h in
/-- The changed conditions `f j` are a family of insertions. -/
theorem isFamily_select (f : ι' → ι) (p : (ι → ν → ℝ) × (ι → ℂ)) :
    ((C.addPaths L.path).select f).IsFamily 2
      (fun j => Sum.elim (F (f j)) fun k => tsupport (L.weight (f j) k))
      (fun t j => Insertions.addWeights W L.weight ρ (p, t) (f j))
      fun t j => Insertions.addShifts φ L.cutoff ρ (p, t) (f j) :=
  ((L.isFamily h.isFamily h.contDiff).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ (2 : ℕ) fun t : T => (p, t))).select f

include h hP hn hR hA₀ hA₀' hdim in
/-- **Solutions in the strata of lowest dimension have limits** when the coefficients tend to
zero. -/
private theorem exists_tendsto_smul
    (y : ℕ → SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ Prod.map Prod.fst id :
      ((R → ℝ) × ((ι' → ν → ℝ) × (ι' → ℂ))) × T → _) A₀)
    (x : ℕ → ι' → M) (hy : Tendsto (fun k => (y k).time.1) atTop (𝓝 0))
    (hyK : ∀ k, (y k).time.2 ∈ K)
    (hyx : ∀ k, (y k).Meets (((C.addPaths L.path).select f).addPaths (L.again f).path)
      (Insertions.addWeights (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
        (L.again f).weight ρ ∘ Prod.map Prod.snd id)
      (Insertions.addShifts (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j))
        (L.again f).cutoff ρ ∘ Prod.map Prod.snd id) (x k)) :
    ∃ (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ Prod.map Prod.fst id) A₀)
      (x' : ι' → M) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      ((L.again f).insertions (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
        (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j)) ρ
          (Prod.map Prod.snd id z.time)).value q z.form x' = 0 ∧ StrictMono ψ ∧
      Tendsto (fun k => (g k • y (ψ k), x (ψ k))) atTop (𝓝 (z, x')) := by
  have hy1 : Tendsto (fun k => (y k).time.1.1) atTop (𝓝 0) := (continuous_fst.tendsto _).comp hy
  obtain ⟨ψ₀, hψ₀, hmem⟩ := extraction_of_eventually_atTop
    (hy1.eventually (h.eventually_mem_boundedSolutions hP hR))
  replace hmem : ∀ k, (y (ψ₀ k)).form ∈ boundedSolutions he 𝒜 K := fun k =>
    hmem k _ (hyK _) _ (y _).isSolution ((y _).exists_norm_form_le hA₀)
  have hdim' : ∀ k, dim (y (ψ₀ k)).form = n + 2 * (Finset.univ.map f).card := fun k => by
    rw [h.dim_eq (hmem k) hA₀' (.of_isNear (y _).isNear), hdim, Finset.card_map, Finset.card_univ]
  set p : ℕ → (ι → ν → ℝ) × (ι → ℂ) := fun k =>
    p₀ + (extend f (y (ψ₀ k)).time.1.2.1 0, extend f (y (ψ₀ k)).time.1.2.2 0) with hpdef
  have hp : Tendsto p atTop (𝓝 p₀) := by
    have h1 : Continuous fun r : (R → ℝ) × ((ι' → ν → ℝ) × (ι' → ℂ)) =>
        p₀ + (extend f r.2.1 0, extend f r.2.2 0) :=
      continuous_const.add (((continuous_extend_zero f).comp (by fun_prop)).prodMk
        ((continuous_extend_zero f).comp (by fun_prop)))
    have h2 := ((h1.tendsto 0).comp hy).comp hψ₀.tendsto_atTop
    rwa [Prod.snd_zero, Prod.fst_zero, Prod.snd_zero, extend_zero, extend_zero, Prod.mk_zero_zero,
      add_zero] at h2
  set X : ℕ → ι → M := fun k => extend f (x (ψ₀ k)) C.base
  have hX : ∀ k, (fun j => X k (f j)) = x (ψ₀ k) := fun k =>
    funext fun j => f.injective.extend_apply _ _ _
  obtain ⟨ψ, t', x', B, hψ, ht', hlim, hlim', hB, hBb, hJ, g, hg⟩ := h.exists_isClose hP hn hR
    (hy1.comp hψ₀.tendsto_atTop) hp (fun k => hyK (ψ₀ k)) (fun k => (y (ψ₀ k)).isSolution)
    (fun k => (y _).exists_norm_form_le hA₀) (fun k => (hdim' k).le) (x := X) fun k i hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      have h1 := hyx (ψ₀ k)
      rw [← hX k] at h1
      have h2 : ∀ j, (p k).1 (f j) = p₀.1 (f j) + (y (ψ₀ k)).time.1.2.1 j := fun j => by
        simp [p, f.injective.extend_apply]
      have h3 : ∀ j, (p k).2 (f j) = p₀.2 (f j) + (y (ψ₀ k)).time.1.2.2 j := fun j => by
        simp [p, f.injective.extend_apply]
      exact ⟨h1.1 j, (L.value_insertions f h2 h3 _ _ _ _).symm.trans (congrFun h1.2 j)⟩
  obtain ⟨z, v, hz, ⟨u, hu, hzB⟩, hlimz⟩ := SolutionSpace.exists_tendsto_smul_of_isClose
    (fun k => y (ψ₀ (ψ k))) (t := (0, t')) (((hy.comp hψ₀.tendsto_atTop).comp
      hψ.tendsto_atTop).prodMk_nhds hlim) (hB.congr (by
        simp [termFamily, Perturbation.addTerms_toFun])) hg
  refine ⟨z, fun j => x' (f j), ψ₀ ∘ ψ, v, ?_, hψ₀.comp hψ, hlimz.prodMk_nhds
    (tendsto_pi_nhds.2 fun j => ?_)⟩
  · rw [hz, ← hzB]
    refine ((L.again f).isFamily (h.isFamily_select f p₀) h.contDiff).value_gaugeTransform_eq_zero
      ht.out he hB.isConnection hu (z := (0, t')) (funext fun j => ?_)
    exact (L.value_insertions f (p := p₀) (p' := 0) (by simp) (by simp) _ _ _ _).trans
      (hJ (f j) (Finset.mem_map_of_mem f (Finset.mem_univ j))).2
  · have h1 := hlim' (f j) (Finset.mem_map_of_mem f (Finset.mem_univ j))
    exact h1.congr fun k => congrFun (hX (ψ k)) j

variable [FiniteDimensional ℝ T] {μ : Type*} [Fintype μ] {Q : μ → Perturbation (I := I) e q}
  {c : μ → T → ℝ} (hPQ : IsPerturbationPath P Q c) (hc : ∀ m, ContDiff ℝ 2 (c m))
  (hF : ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S → IsFredholmFamily
    (hPQ.termFamily (fun m : R => m.1.2) (h.contDiff.of_le one_le_two)) hN hA₀ ht.out hC₁ hd
      (dim A₀))
  {ζ : ℕ → M → ℝ} (hζ : IsSlowCutoff e G ζ) {τ : M → ℝ} (hτ : IsExhaustion e τ)
  (hp₀ : ∀ t ∈ K, ∀ i, ∀ x ∈ C.domain i, Insertions.addShifts φ L.cutoff ρ (p₀, t) i x = 0 →
    ∀ᶠ y in 𝓝 x, L.cutoff i y = 1) (hn0 : n ≤ 0) (hnT : n + finrank ℝ T < 2)
  (hreg : ∀ (z : SolutionSpace he P A₀) x, z.time ∈ K → z.Meets ((C.addPaths L.path).select f)
    (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
    (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j)) x → ρ z.time = 0 →
      z.IsTransverse hPQ hN hA₀ hC₁ hd ((C.addPaths L.path).select f)
        (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
        (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j)) (0 : T →L[ℝ] T) x)

include hP hn hA₀' hdim hc hF hζ hτ hp₀ hn0 hnT hreg in
/-- **Transverse strata.**  Generic small changes make the conditions `f j` transverse at the
solutions in the class of `A₀`, if these are in a stratum of the lowest dimension. -/
theorem exists_isGδ_isTransverse : ∃ R₀ : Finset (FiniteTerm I e q), ↑R₀ ⊆ S ∧
    ∀ R : Finset (FiniteTerm I e q), R₀ ⊆ R → ↑R ⊆ S →
    ∃ U : Set ((R → ℝ) × ((ι' → ν → ℝ) × (ι' → ℂ))), IsGδ U ∧ Dense U ∧ ∀ᶠ r in 𝓝 0, r ∈ U →
      ∀ (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ fun t => (r.1, t)) A₀) x,
        z.time ∈ K → z.Meets (((C.addPaths L.path).select f).addPaths (L.again f).path)
          (Insertions.addWeights (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
            (L.again f).weight ρ ∘ fun t => (r.2, t))
          (Insertions.addShifts (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j))
            (L.again f).cutoff ρ ∘ fun t => (r.2, t)) x →
        z.IsTransverse ((hPQ.termFamily (fun m => m.1.2) (h.contDiff.of_le one_le_two)).comp
          (contDiff_const.prodMk contDiff_id)) hN hA₀ hC₁ hd
          (((C.addPaths L.path).select f).addPaths (L.again f).path)
          (Insertions.addWeights (fun t j => Insertions.addWeights W L.weight ρ (p₀, t) (f j))
            (L.again f).weight ρ ∘ fun t => (r.2, t))
          (Insertions.addShifts (fun t j => Insertions.addShifts φ L.cutoff ρ (p₀, t) (f j))
            (L.again f).cutoff ρ ∘ fun t => (r.2, t)) (.id ℝ T) x := by
  have hcard : Fintype.card ι' ≤ Fintype.card ι := Fintype.card_le_of_embedding f
  refine exists_isGδ_isTransverse_terms hPQ hN hA₀ hC₁ hd h.contDiff hF ?_ hc hζ hτ
    (h.isFamily_select f p₀) (fun j t => h.disjoint_support (f j) t hP)
    (fun R hR j => h.disjoint_term (f j) hR) (fun j => h.domain_subset (f j))
    (L.again f).isTransportWeight (L.again f).runsIn
    (fun j => contMDiff_infty.1 (L.contMDiff_cutoff (f j)) 2)
    (L.again f).tsupport_cutoff_subset h.isCompact.isClosed (fun t ht j => hp₀ t ht (f j)) hreg
    (fun z x hz _ _ v hv hvS => ?_) (fun R hR => ?_) fun R hR y x hy hyK _ hyx =>
      h.exists_tendsto_smul hP hn f hR hA₀ hA₀' hdim y x hy hyK hyx
  · rw [hdim, Complex.finrank_real_complex]
    push_cast
    linarith
  · exact h.eq_zero_of_terms z.isSolution hP hz (z.exists_norm_form_le hA₀)
      (z.isLinearization_linearisation hPQ hN hA₀ hC₁ hd ht.out) (fun J => hv (0, J)) hvS
  · filter_upwards [h.eventually_mem_boundedSolutions hP hR] with w hw z hz hzK j x hx
    have h1 := hw z.time.2 hzK z.form (hz ▸ z.isSolution) (z.exists_norm_form_le hA₀)
    refine h.surjective_transportSum h1 ?_ hx
    rw [h.dim_eq h1 hA₀' (.of_isNear z.isNear), hdim]
    omega

end IsAdjustable

end FurtherProofs.PropertyP
