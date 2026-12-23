/-
Finitely many small terms, weights and shifts make insertions transverse.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FiniteTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.FurtherPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.GenericInsertions

/-!
# Transverse insertions by small changes

Let a set of perturbations detect the cokernel of the linearised equation at the solutions of a
family of equations which meet the conditions of insertions, and let the transports along some
further paths span the quaternions.  If these solutions are compact modulo gauge transformations,
then small multiples of finitely many of the perturbations, of the further transports and of
constants make the insertions transverse.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.isTransverse_of_parameters`: insertions are transverse if
  the conditions take all values when the parameters vary.
* `FurtherProofs.PropertyP.exists_isGδ_isTransverse_terms`: generic small coefficients.
* `FurtherProofs.PropertyP.exists_isTransverse_terms`: the theorem.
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
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ T : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {Q : κ → Perturbation (I := I) e q} {A₀ : Fin 4 → M → ℍ[ℝ]} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)]

variable {ι κ' ν Φ : Type*} [Fintype κ'] [Fintype ν] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {C : Insertions e G ι κ' Φ}

namespace SolutionSpace

section Parameters

variable {P : Λ → Perturbation (I := I) e q} {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (hC₁ : IsEmbedded he q C₁) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {y : SolutionSpace he P A₀} {W : Λ → ι → κ' → M → ℝ} {φ : Λ → ι → M → Φ}

/-- Insertions are transverse if the conditions take all values when the parameters vary. -/
theorem isTransverse_of_parameters {a : T →L[ℝ] Λ} {x : ι → M}
    (h1 : Surjective (y.linearisation hP hN hA₀ ht.out hC₁ hd ∘L a.prodMap (.id ℝ _)))
    (h2 : ∀ v, ∃ t, y.linearisation hP hN hA₀ ht.out hC₁ hd (a t, 0) = 0 ∧
      (C.vary (fun i k z => fderiv ℝ (fun t => W t i k z) y.time (a t)) fun i z =>
        fderiv ℝ (fun t => φ t i z) y.time (a t)).value q y.form x = v) :
    y.IsTransverse hP hN hA₀ hC₁ hd C W φ a x := by
  refine ⟨h1, fun v => ?_⟩
  obtain ⟨t, h3, h4⟩ := h2 v
  refine ⟨t, 0, 0, 0, h3, fun i => ⟨continuousOn_const, ?_⟩, ?_⟩
  · exact ae_restrict_of_ae ((Lp.coeFn_zero _ _ _).mono fun x hx => congrArg Prod.fst hx)
  · have h5 : (C.vary (W y.time) (φ y.time)).derivForm q y.form (components 0) x = 0 := by
      refine funext fun i => Prod.ext ?_ rfl
      have h6 : ∀ k, ((C.vary (W y.time) (φ y.time)).path i k).along (components 0) (x i) = 0 :=
        fun k => funext fun s => by simp [PathSystem.along, components]
      simp [Insertions.derivForm, transportSumDeriv, PathSystem.holonomyDeriv, transportDeriv,
        dressed, h6]
    rw [Insertions.familyDeriv, h4, h5, map_zero, zero_add, add_zero]

end Parameters

end SolutionSpace

section Terms

variable {μ : Type*} [Fintype μ] {R : μ → Perturbation (I := I) e q}
  (hR : ∀ m, frameVolume e (R m).support ≠ ⊤) {P : T → Perturbation (I := I) e q} {c : κ → T → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (hC₁ : IsEmbedded he q C₁) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {W : T → ι → κ' → M → ℝ} {φ : T → ι → M → Φ} {F : ι → κ' → Set M} {ρ : T → ℝ}
  (hρ : ContDiff ℝ 1 ρ) {γ : ∀ i, ν → PathSystem e G (C.base i)} {u : ι → ν → M → ℝ}
  {ψ : ι → M → ℝ}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Z → (μ → ℝ) × T}
  (hf : ContDiff ℝ 1 f) {g : Z → ((ι → ν → ℝ) × (ι → Φ)) × T} {F' : ι → κ' ⊕ ν → Set M}
  {z : SolutionSpace he (termFamily P R ρ ∘ f) A₀} {x : ι → M}

/-- Where the new terms and the further paths have coefficients different from zero, they make the
insertions transverse. -/
private theorem isTransverse_of_ne_zero
    (hC : (C.addPaths γ).IsFamily 2 F' (Insertions.addWeights W u ρ ∘ g)
      (Insertions.addShifts φ ψ ρ ∘ g)) (hsurj : Surjective (fderiv ℝ f z.time))
    (hg : ∀ d, ∃ s, fderiv ℝ f z.time s = 0 ∧
      ∀ r : ℝ, g (z.time + r • s) = ((g z.time).1 + r • d, (g z.time).2))
    (hz : Surjective ((z.reindex f).linearisation (hP.termFamily hR hρ) hN hA₀ ht.out hC₁ hd))
    (h : ∀ i, Surjective fun v : ν → ℝ =>
      transportSum q (γ i) (fun k => v k • u i k) z.form (x i)) (hψ : ∀ i, ψ i (x i) = 1)
    (h0 : ρ (g z.time).2 ≠ 0) :
    z.IsTransverse ((hP.termFamily hR hρ).comp hf) hN hA₀ hC₁ hd (C.addPaths γ)
      (Insertions.addWeights W u ρ ∘ g) (Insertions.addShifts φ ψ ρ ∘ g) (.id ℝ Z) x := by
  set L := (z.reindex f).linearisation (hP.termFamily hR hρ) hN hA₀ ht.out hC₁ hd
  have h1 : z.linearisation ((hP.termFamily hR hρ).comp hf) hN hA₀ ht.out hC₁ hd =
      L ∘L (fderiv ℝ f z.time).prodMap (.id ℝ _) :=
    z.linearisation_comp hN hA₀ ht.out hC₁ hd (hP.termFamily hR hρ) hf
  refine SolutionSpace.isTransverse_of_parameters _ hN hA₀ hC₁ hd ?_ fun v => ?_
  · rw [h1]
    intro y
    obtain ⟨⟨s, J⟩, rfl⟩ := hz y
    obtain ⟨s, rfl⟩ := hsurj s
    exact ⟨(s, J), rfl⟩
  · choose d hd' using fun i => h i ((ρ (g z.time).2)⁻¹ • (v i).1)
    obtain ⟨s, hs, hs'⟩ := hg (d, fun i => (ρ (g z.time).2)⁻¹ • (v i).2)
    refine ⟨s, ?_, funext fun i => ?_⟩
    · have h2 : L (fderiv ℝ f z.time s, 0) = 0 := hs ▸ map_zero L
      rw [h1]
      exact h2
    · refine (hC.value_fderiv_addPaths two_ne_zero hs' z.form x i).trans ?_
      rw [hψ, mul_one]
      exact Prod.ext ((congrArg _ (hd' i)).trans (smul_inv_smul₀ h0 _)) (smul_inv_smul₀ h0 _)

/-- Where the coefficients are zero, insertions which are transverse for fixed parameters remain
transverse. -/
private theorem isTransverse_of_eq_zero {y : SolutionSpace he P A₀} (hy : (f z.time).2 = y.time)
    (hy' : (g z.time).2 = y.time) (h0 : ρ y.time = 0) (hform : z.form = y.form)
    (h : y.IsTransverse hP hN hA₀ hC₁ hd C W φ (0 : T →L[ℝ] T) x) :
    z.IsTransverse ((hP.termFamily hR hρ).comp hf) hN hA₀ hC₁ hd (C.addPaths γ)
      (Insertions.addWeights W u ρ ∘ g) (Insertions.addShifts φ ψ ρ ∘ g) (.id ℝ Z) x := by
  have h1 := SolutionSpace.linearisation_congr hN hA₀ ht.out hC₁ hd hP
    ((hP.termFamily hR hρ).comp hf) (y := y) (z := z) hform fun hA => by
      simp [termFamily, Perturbation.addTerms_toFun, h0, hy]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨⟨t, J⟩, rfl⟩ := h.surjective_linearisation v
    exact ⟨(0, J), h1 J⟩
  · obtain ⟨t, J, w, ξ, h3, h4, h5⟩ := h.exists_eq v
    refine ⟨0, J, w, ξ, (h1 J).trans h3, h4, ?_⟩
    rw [hform]
    exact (Insertions.familyDeriv_addPaths_of_eq_zero y.form x (.inl h0)
      (Prod.ext rfl hy' : g z.time = ((g z.time).1, y.time)) (components w) ξ).trans h5

end Terms

section Generic

open Insertions

variable [Fintype ι] {P : T → Perturbation (I := I) e q} {c : κ → T → ℝ}
  (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  (hC₁ : IsEmbedded he q C₁) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {W : T → ι → κ' → M → ℝ} {φ : T → ι → M → Φ} {F : ι → κ' → Set M} {ρ : T → ℝ}
  (hρ : ContDiff ℝ 2 ρ) {γ : ∀ i, ν → PathSystem e G (C.base i)} {u : ι → ν → M → ℝ}
  {χ : ι → M → ℝ} {S : Set (FiniteTerm I e q)} {m : ℤ}
  (hF : ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S → IsFredholmFamily
    (hP.termFamily (fun m : R => m.1.2) (hρ.of_le one_le_two)) hN hA₀ ht.out hC₁ hd m)
  (hm : m + finrank ℝ T < 2 + Fintype.card ι * finrank ℝ Φ) (hc : ∀ m, ContDiff ℝ 2 (c m))
  {ζ : ℕ → M → ℝ} (hζ : IsSlowCutoff e G ζ) {τ : M → ℝ} (hτ : IsExhaustion e τ)
  (hC : C.IsFamily 2 F W φ) (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
  (hS : ∀ R ∈ S, ∀ i, Disjoint (C.region i) R.1.support) (hdom : ∀ i, C.domain i ⊆ C.region i)
  (hu : ∀ i, IsTransportWeight (γ i) (u i)) (hγ : ∀ i k, (γ i k).RunsIn (C.region i))
  (hχ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) 2 (χ i)) (hχC : ∀ i, tsupport (χ i) ⊆ C.domain i)
  {K : Set T} (hK : IsClosed K)
  (hχ1 : ∀ t ∈ K, ∀ i, ∀ x ∈ C.domain i, φ t i x = 0 → ∀ᶠ y in 𝓝 x, χ i y = 1)
  (hreg : ∀ (z : SolutionSpace he P A₀) x, z.time ∈ K → z.Meets C W φ x → ρ z.time = 0 →
    z.IsTransverse hP hN hA₀ hC₁ hd C W φ (0 : T →L[ℝ] T) x)
  (hspan : ∀ (z : SolutionSpace he P A₀) x, z.time ∈ K → z.Meets C W φ x → ρ z.time ≠ 0 →
    ∀ v, (∀ x, ⟪v, z.linearisation hP hN hA₀ ht.out hC₁ hd x⟫ = 0) →
      (∀ R ∈ S, ⟪v, perturbationForm z.isSolution.isConnection R.2⟫ = 0) → v = 0)
  (hloops : ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S → ∀ᶠ w in 𝓝 (0 : R → ℝ),
    ∀ z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ) A₀, z.time.1 = w → z.time.2 ∈ K →
      ∀ i, ∀ x ∈ tsupport (χ i), Surjective fun v : ν → ℝ =>
        transportSum q (γ i) (fun k => v k • u i k) z.form x)
  (hcompact : ∀ R : Finset (FiniteTerm I e q), ↑R ⊆ S →
    ∀ (y : ℕ → SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ Prod.map Prod.fst id) A₀)
      (x : ℕ → ι → M), Tendsto (fun n => (y n).time.1) atTop (𝓝 0) → (∀ n, (y n).time.2 ∈ K) →
      (∀ n i, x n i ∈ tsupport (χ i)) → (∀ n, (y n).Meets (C.addPaths γ)
        (addWeights W u ρ ∘ Prod.map Prod.snd id) (addShifts φ χ ρ ∘ Prod.map Prod.snd id) (x n)) →
      ∃ (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ Prod.map Prod.fst id) A₀)
        (x' : ι → M) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
        ((C.addPaths γ).vary (addWeights W u ρ (Prod.map Prod.snd id z.time))
          (addShifts φ χ ρ (Prod.map Prod.snd id z.time))).value q z.form x' = 0 ∧ StrictMono ψ ∧
        Tendsto (fun n => (g n • y (ψ n), x (ψ n))) atTop (𝓝 (z, x')))

variable {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ S)
  (hreg' : ∀ (z : SolutionSpace he P A₀) x, z.time ∈ K → z.Meets C W φ x →
    Surjective ((z.withTerms (fun m : R => m.1.1) ρ).linearisation
      (hP.termFamily (fun m => m.1.2) (hρ.of_le one_le_two)) hN hA₀ ht.out hC₁ hd))

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] [NormedSpace ℝ T] in
include hR hχC hK hχ1 hcompact in
/-- Solutions for coefficients which tend to zero have a limit. -/
private theorem exists_limit
    (y : ℕ → SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ Prod.map Prod.fst id) A₀)
    (x : ℕ → ι → M) (hy : Tendsto (fun n => (y n).time.1) atTop (𝓝 0)) (hyK : ∀ n, (y n).time.2 ∈ K)
    (hyx : ∀ n, (y n).Meets (C.addPaths γ) (addWeights W u ρ ∘ Prod.map Prod.snd id)
      (addShifts φ χ ρ ∘ Prod.map Prod.snd id) (x n)) :
    ∃ (z : SolutionSpace he P A₀) (x' : ι → M) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      z.time ∈ K ∧ z.Meets C W φ x' ∧ StrictMono ψ ∧ Tendsto (fun n => x (ψ n)) atTop (𝓝 x') ∧
      Tendsto (fun n => g n • (y (ψ n)).reindex (Prod.map Prod.fst id)) atTop
        (𝓝 (z.withTerms (fun m : R => m.1.1) ρ)) := by
  have hx : ∀ n i, x n i ∈ tsupport (χ i) := fun n i =>
    mem_tsupport_of_addShifts_eq_zero (fun h => (hχ1 _ (hyK n) i _ ((hyx n).1 i) h).self_of_nhds)
      (congrArg Prod.snd (congrFun (hyx n).2 i))
  obtain ⟨z', x', ψ, g, h0, hψ, h1⟩ := hcompact R hR y x hy hyK hx hyx
  have h2 : Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z') := (continuous_fst.tendsto _).comp h1
  have h3 : Tendsto (fun n => x (ψ n)) atTop (𝓝 x') := (continuous_snd.tendsto _).comp h1
  have h4 := (SolutionSpace.continuous_time.tendsto z').comp h2
  have h5 : z'.time.1 = 0 := tendsto_nhds_unique ((continuous_fst.tendsto _).comp h4)
    (hy.comp hψ.tendsto_atTop)
  obtain ⟨z, hz⟩ := (z'.reindex (Prod.map Prod.fst id)).exists_withTerms_eq (congrArg Prod.fst h5)
  have hzt : z.time = z'.time.2 := congrArg (fun z => z.time.2) hz
  refine ⟨z, x', ψ, g, hzt ▸ hK.mem_of_tendsto ((continuous_snd.tendsto _).comp h4)
    (.of_forall fun n => hyK _), ⟨fun i => hχC i ((isClosed_tsupport (χ i)).mem_of_tendsto
      (tendsto_pi_nhds.1 h3 i) (.of_forall fun n => hx _ i)), ?_⟩, hψ, h3, ?_⟩
  · have h6 : Prod.map Prod.snd id z'.time = ((0 : (ι → ν → ℝ) × (ι → Φ)), z'.time.2) :=
      Prod.ext (congrArg Prod.snd h5) rfl
    rw [h6] at h0
    rw [hzt, show z.form = z'.form from congrArg SolutionSpace.form hz]
    exact (value_addPaths_of_eq_zero z'.form x' (.inr rfl)).symm.trans h0
  · have h6 := ((SolutionSpace.continuous_reindex (he := he) (A₀ := A₀)
      (P := termFamily P (fun m : R => m.1.1) ρ) (f := Prod.map Prod.fst id)
      (by fun_prop)).tendsto z').comp h2
    rw [hz]
    exact h6

variable [FiniteDimensional ℝ T]

include hF hζ hτ hχC hK hχ1 hreg hspan hcompact in
/-- Finitely many terms make the equations regular. -/
private theorem exists_finset_surjective : ∃ R : Finset (FiniteTerm I e q), ↑R ⊆ S ∧
    ∀ (z : SolutionSpace he P A₀) x, z.time ∈ K → z.Meets C W φ x →
      Surjective ((z.withTerms (fun m : R => m.1.1) ρ).linearisation
        (hP.termFamily (fun m => m.1.2) (hρ.of_le one_le_two)) hN hA₀ ht.out hC₁ hd) := by
  obtain ⟨R, hR, h⟩ := exists_finset_terms_of_seq hP hN hA₀ hC₁ hd (hρ.of_le one_le_two) hζ hτ hF
    (Z := {z | z.time ∈ K ∧ ∃ x, z.Meets C W φ x}) (by
      rintro z ⟨hzK, x, hz⟩ v hv hvS
      by_cases h0 : ρ z.time = 0
      · obtain ⟨s, rfl⟩ := (hreg z x hzK hz h0).surjective_linearisation v
        exact inner_self_eq_zero.1 (hv _)
      · exact hspan z x hzK hz h0 v hv fun R hR => (mul_eq_zero.1 (hvS R hR)).resolve_left h0)
    fun y hy => by
      choose hyK x hx using hy
      obtain ⟨z, x', ψ, g, hzK, hz, hψ, -, h1⟩ := exists_limit hχC hK hχ1 hcompact (R := ∅)
        (by simp) (fun n => ⟨(0, (y n).time), (y n).form, ((y n).withTerms _ ρ).isSolution,
          (y n).isNear⟩) x tendsto_const_nhds hyK fun n => ⟨(hx n).1,
            (value_addPaths_of_eq_zero (y n).form (x n) (.inr rfl)).trans (hx n).2⟩
      exact ⟨z, ⟨hzK, x', hz⟩, ψ, g, hψ,
        (SolutionSpace.isometry_withTerms _ ρ).isUniformInducing.isInducing.tendsto_nhds_iff.2 h1⟩
  exact ⟨R, hR, fun z x hz hx => h z ⟨hz, x, hx⟩⟩

include hF hζ hτ hC hu hγ hχ hχC hK hχ1 hreg hloops hcompact hR hreg' in
/-- For small coefficients the insertions are transverse if all parameters vary. -/
private theorem exists_forall_isTransverse
    {f : ((R → ℝ) × ((ι → ν → ℝ) × (ι → Φ))) × T → (R → ℝ) × T} (hf : f = Prod.map Prod.fst id)
    (hf' : ContDiff ℝ 1 f) :
    ∃ δ > 0, ∀ (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ f) A₀) x,
      ‖z.time.1‖ < δ → z.time.2 ∈ K →
      z.Meets (C.addPaths γ) (addWeights W u ρ ∘ Prod.map Prod.snd id)
        (addShifts φ χ ρ ∘ Prod.map Prod.snd id) x →
      z.IsTransverse ((hP.termFamily (fun m : R => m.1.2) (hρ.of_le one_le_two)).comp hf') hN hA₀
        hC₁ hd (C.addPaths γ) (addWeights W u ρ ∘ Prod.map Prod.snd id)
        (addShifts φ χ ρ ∘ Prod.map Prod.snd id) (.id ℝ _) x := by
  subst hf
  have hterm := hP.termFamily (fun m : R => m.1.2) (hρ.of_le one_le_two)
  by_contra! h'
  choose y x hy hyK hyx hyn using fun n : ℕ => h' (1 / (n + 1)) Nat.one_div_pos_of_nat
  have h1 : Tendsto (fun n => (y n).time.1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hy n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, x', ψ, g, hzK, hz, hψ, hx', hlim⟩ :=
    exists_limit hχC hK hχ1 hcompact hR y x h1 hyK hyx
  have h2 := hreg' z x' hzK hz
  obtain ⟨C₀, hC₀⟩ := (hF R hR).exists_hasGap (z.withTerms _ ρ)
  obtain ⟨r, hr, hsm⟩ := (hF R hR).exists_isSmoothJet (z.withTerms _ ρ)
  have h3 := hlim.eventually (SolutionSpace.eventually_surjective_linearisation hterm hN hA₀ hC₁
    hd (.id ℝ _) hζ hτ hC₀ hr hsm ((hF R hR).isFredholm _) h2)
  have h4 : ∀ᶠ n in atTop, ∀ i, χ i (x (ψ n) i) = 1 := eventually_all.2 fun i =>
    (tendsto_pi_nhds.1 hx' i).eventually
      (hχ1 _ hzK i _ (hz.1 i) (congrArg Prod.snd (congrFun hz.2 i)))
  have h5 := (((continuous_fst.tendsto _).comp h1).comp hψ.tendsto_atTop).eventually (hloops R hR)
  obtain ⟨n, hn, hnχ, hnl⟩ := (h3.and (h4.and h5)).exists
  have h6 := SolutionSpace.surjective_linearisation_smul hterm hN hA₀ hC₁ hd (.id ℝ _) (g n)⁻¹ hn
  rw [inv_smul_smul] at h6
  refine hyn (ψ n) ?_
  set w := y (ψ n)
  have hw := hyx (ψ n)
  by_cases h0 : ρ w.time.2 = 0
  · set w' : SolutionSpace he P A₀ := ⟨w.time.2, w.form, w.isSolution.congr (by
      simp [termFamily, Perturbation.addTerms_toFun, h0]), w.isNear⟩
    exact isTransverse_of_eq_zero (fun m => m.1.2) hP hN hA₀ hC₁ hd (hρ.of_le one_le_two) hf'
      (y := w') rfl rfl h0 rfl (hreg w' _ (hyK _)
        ⟨hw.1, (value_addPaths_of_eq_zero w.form _ (.inl h0)).symm.trans hw.2⟩ h0)
  · have h7 := ((ContinuousLinearMap.fst ℝ (R → ℝ) ((ι → ν → ℝ) × (ι → Φ))).prodMap
      (.id ℝ T)).fderiv (x := w.time)
    refine isTransverse_of_ne_zero (fun m => m.1.2) hP hN hA₀ hC₁ hd (hρ.of_le one_le_two) hf'
      ((hC.addPaths hu hγ hχ hρ).comp (contDiff_snd.prodMap contDiff_id)) (h7 ▸ ?_)
      (fun d => ⟨((0, d), 0), h7 ▸ rfl, fun r => Prod.ext rfl (by simp)⟩) h6
      (fun i => hnl (w.reindex _) rfl (hyK _) i _ (subset_tsupport _ ?_)) hnχ h0
    · exact fun s => ⟨((s.1, 0), s.2), rfl⟩
    · rw [mem_support, hnχ]
      exact one_ne_zero

variable [FiniteDimensional ℝ Φ]

include hF hm hc hζ hτ hC hCP hS hdom hu hγ hχ hχC hK hχ1 hreg hspan hloops hcompact in
/-- **Generic insertions.**  The insertions are transverse at all times in `K` for generic small
coefficients of any finite set of terms in `S` which contains a given one, of the given further
paths and of constants.  Nothing changes at the times at which `ρ` vanishes. -/
theorem exists_isGδ_isTransverse_terms : ∃ R₀ : Finset (FiniteTerm I e q), ↑R₀ ⊆ S ∧
    ∀ R : Finset (FiniteTerm I e q), R₀ ⊆ R → ↑R ⊆ S →
    ∃ U : Set ((R → ℝ) × ((ι → ν → ℝ) × (ι → Φ))), IsGδ U ∧ Dense U ∧ ∀ᶠ r in 𝓝 0, r ∈ U →
      ∀ (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ fun t => (r.1, t)) A₀) x,
        z.time ∈ K → z.Meets (C.addPaths γ) (addWeights W u ρ ∘ fun t => (r.2, t))
          (addShifts φ χ ρ ∘ fun t => (r.2, t)) x →
        z.IsTransverse ((hP.termFamily (fun m => m.1.2) (hρ.of_le one_le_two)).comp
          (contDiff_const.prodMk contDiff_id)) hN hA₀ hC₁ hd (C.addPaths γ)
          (addWeights W u ρ ∘ fun t => (r.2, t)) (addShifts φ χ ρ ∘ fun t => (r.2, t))
          (.id ℝ T) x := by
  obtain ⟨R₀, hR₀, hreg'⟩ :=
    exists_finset_surjective hP hN hA₀ hC₁ hd hρ hF hζ hτ hχC hK hχ1 hreg hspan hcompact
  refine ⟨R₀, hR₀, fun R hR' hR => ?_⟩
  have hf : ContDiff ℝ 2 (Prod.map Prod.fst id :
    ((R → ℝ) × ((ι → ν → ℝ) × (ι → Φ))) × T → (R → ℝ) × T) := contDiff_fst.prodMap contDiff_id
  obtain ⟨δ, hδ, hδ'⟩ := exists_forall_isTransverse hP hN hA₀ hC₁ hd hρ hF hζ hτ hC hu hγ hχ hχC
    hK hχ1 hreg hloops hcompact hR (fun z x hz hx => surjective_withTerms_mono hP hN hA₀ hC₁ hd
      (hρ.of_le one_le_two) hR' z (hreg' z x hz hx)) rfl (hf.of_le one_le_two)
  have hC' := (hC.addPaths hu hγ hχ hρ).comp
    (contDiff_snd.prodMap contDiff_id : ContDiff ℝ (2 : ℕ) (Prod.map Prod.snd id :
      ((R → ℝ) × ((ι → ν → ℝ) × (ι → Φ))) × T → _))
  obtain ⟨U, hU, hUd, hU'⟩ := ((hF R hR).comp (hf.of_le one_le_two)).exists_isGδ_isTransverse hN hA₀
    hC₁ hd hm (Sum.rec (fun k => (hc k).comp (contDiff_snd.comp hf)) fun k =>
      (hρ.comp (contDiff_snd.comp hf)).mul ((contDiff_apply ℝ ℝ k).comp (contDiff_fst.comp hf)))
    hζ hτ hC' fun i t => (disjoint_union_right.2 ⟨hCP i _, disjoint_iUnion_right.2 fun m : R =>
      hS m.1 (hR m.2) i⟩).mono_right Perturbation.support_addTerms_subset
  refine ⟨U, hU, hUd, ?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hδ] with r hr hrU z x hz hx
  have hj : ContDiff ℝ 1 fun t : T => (r, t) := contDiff_const.prodMk contDiff_id
  refine (hC'.isTransverse_comp_iff ((hP.termFamily (fun m : R => m.1.2)
    (hρ.of_le one_le_two)).comp (hf.of_le one_le_two)) hN hA₀ hC₁ hd two_ne_zero hj (z := z)
      (a := .id ℝ T) (x := x)).2 ?_
  rw [(hasFDerivAt_prodMk_right r z.time).fderiv, ContinuousLinearMap.comp_id]
  exact hU' _ x (fun i => hdom i (hx.1 i)) hx.2 hrU (hδ' _ x (mem_ball_zero_iff.1 hr) hz hx)

include hF hm hc hζ hτ hC hCP hS hdom hu hγ hχ hχC hK hχ1 hreg hspan hloops hcompact in
/-- **Transverse insertions.**  Finitely many terms in the set `S`, the given further paths and
constants have arbitrarily small coefficients, for which the insertions are transverse at all times
in `K`. -/
theorem exists_isTransverse_terms : ∃ R : Finset (FiniteTerm I e q), ↑R ⊆ S ∧ ∀ ε > 0,
    ∃ (w : R → ℝ) (p : (ι → ν → ℝ) × (ι → Φ)), ‖w‖ < ε ∧ ‖p‖ < ε ∧
      ∀ (z : SolutionSpace he (termFamily P (fun m : R => m.1.1) ρ ∘ fun t => (w, t)) A₀) x,
        z.time ∈ K → z.Meets (C.addPaths γ) (addWeights W u ρ ∘ fun t => (p, t))
          (addShifts φ χ ρ ∘ fun t => (p, t)) x →
        z.IsTransverse ((hP.termFamily (fun m => m.1.2) (hρ.of_le one_le_two)).comp
          (contDiff_const.prodMk contDiff_id)) hN hA₀ hC₁ hd (C.addPaths γ)
          (addWeights W u ρ ∘ fun t => (p, t)) (addShifts φ χ ρ ∘ fun t => (p, t)) (.id ℝ T) x := by
  obtain ⟨R, hR, h⟩ := exists_isGδ_isTransverse_terms hP hN hA₀ hC₁ hd hρ hF hm hc hζ hτ hC hCP hS
    hdom hu hγ hχ hχC hK hχ1 hreg hspan hloops hcompact
  obtain ⟨U, -, hU, h'⟩ := h R subset_rfl hR
  refine ⟨R, hR, fun ε hε => ?_⟩
  obtain ⟨r, hrU, hr, hrε⟩ := hU.inter_nhds_nonempty
    (h'.and (Metric.ball_mem_nhds (0 : (R → ℝ) × ((ι → ν → ℝ) × (ι → Φ))) hε))
  replace hrε : ‖r‖ < ε := mem_ball_zero_iff.1 hrε
  exact ⟨r.1, r.2, (norm_fst_le r).trans_lt hrε, (norm_snd_le r).trans_lt hrε, hr hrU⟩

end Generic

end FurtherProofs.PropertyP
