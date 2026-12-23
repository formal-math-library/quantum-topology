/-
Families of equations whose regions contain loops are adjustable.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.TorusSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Count.LoopFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Strata
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.EvenIndex

/-!
# Adjustable families on manifolds with torus ends

On a manifold with torus ends, the families which differ from a given one by terms on an end after a
late time are an adjustable class, if the regions of the insertions contain enough loops.

## Main definition

* `FurtherProofs.PropertyP.HasIndexFormula he q τ c`: the index is twice the charge, up to `c`.

## Main result

* `FurtherProofs.PropertyP.IsLoopFamily.isAdjustable`: adjustable classes.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Function Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E₄ ∞ e univ)
  {G : Type*} [Group G] [MulAction G M] (q : G → ℍ[ℝ]) (τ : M → ℝ)

/-- **The index formula** with the constant `c`: the index of the linearised equation at the bounded
solutions is twice the charge, up to `c`. -/
def HasIndexFormula (c : ℝ) : Prop :=
  ∀ ⦃P : Perturbation (I := I) e q⦄ ⦃A : Fin 4 → M → ℍ[ℝ]⦄
    ⦃D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)⦄ ⦃R : ℝ⦄,
    P.HasCompactDomain → P.support ⊆ {x | τ x ≤ R} → IsSolution he P A →
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsLinearization he P A D →
        IsFredholm D ∧ (D.toLinearMap.index : ℝ) = c + 2 * charge he A

variable {he q τ} [T2Space M] [SigmaCompactSpace M] [Fintype G] {σ : Type} {Ψ : σ → TorusEnd e G}
  (hτ : IsEndSystem τ Ψ) (k : σ) [ht : Fact (IsTwist e q)]
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {C₁ : ℝ≥0}
  {hC₁ : IsEmbedded he q C₁} {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)}
  {c₀ : ℝ}

section Index

variable {Q : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {R : ℝ} {a : ℝ≥0}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] ht in
/-- **The energy of a solution** is at most its charge and the norm of the perturbation. -/
theorem IsSolution.integral_energyDensity_le (hA : IsSolution he Q A) (hQ : Q.IsBoundedBy a) :
    ∫ x, energyDensity he A x ∂frameVolume e ≤ a ^ 2 + 4 * Real.pi ^ 2 * charge he A := by
  have h1 : ∀ x, ‖selfDualForm (selfDualCurvature he A) x‖ = ‖selfDualForm (Q.toFun A) x‖ :=
    fun x => by
      rw [← norm_neg]
      congr 1
      ext i : 1
      exact Fin.cases neg_zero
        (fun i => neg_eq_of_add_eq_zero_right (hA.selfDualCurvature_add i x)) i
  have h2 := integral_energyDensity_le_of_eLpNorm_le hA.isConnection hA.integrable (D := univ)
    a.coe_nonneg (by
      rw [Measure.restrict_univ, eLpNorm_congr_norm_ae (ae_of_all _ h1), ENNReal.ofReal_coe_nnreal]
      exact hQ hA.isConnection)
  rw [Measure.restrict_univ] at h2
  refine h2.trans_eq ?_
  rw [charge]
  field_simp
  ring

variable (hc₀ : HasIndexFormula he q τ c₀) (hQ : Q.HasCompactDomain)
  (hR : Q.support ⊆ {x | τ x ≤ R}) (hA : IsSolution he Q A) (hb : ∃ b, ∀ i x, ‖A i x‖ ≤ b)
include hN hC₁ hd hc₀ hQ hR hA hb

/-- The index at a bounded solution. -/
private theorem exists_isLinearization : ∃ D, IsLinearization he Q A D ∧ IsFredholm D ∧
    D.toLinearMap.index = ⌊c₀ + 2 * charge he A⌋ ∧
      (⌊c₀ + 2 * charge he A⌋ : ℝ) = c₀ + 2 * charge he A := by
  have hm : MemLp (deformationPotential he A) ∞ (frameVolume e) := memLp_top_deformationPotential
    (fun i => (hA.isConnection i).1.continuous) hN.choose_spec hb.choose_spec
  have hD := isLinearization_sliceDeriv (P := Q) ht.out hA.isConnection hm hC₁ hd
  obtain ⟨h1, h2⟩ := hc₀ hQ hR hA hb hD
  rw [← h2, Int.floor_intCast]
  exact ⟨_, hD, h1, rfl, rfl⟩

/-- The index at a bounded solution is even. -/
private theorem even_floor {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hτ : IsExhaustion e τ) :
    Even ⌊c₀ + 2 * charge he A⌋ := by
  have hm : MemLp (deformationPotential he A) ∞ (frameVolume e) := memLp_top_deformationPotential
    (fun i => (hA.isConnection i).1.continuous) hN.choose_spec hb.choose_spec
  obtain ⟨D, hD, hF, hi, -⟩ :=
    exists_isLinearization (hN := hN) (hC₁ := hC₁) (hd := hd) hc₀ hQ hR hA hb
  rw [hD.eq hd (isLinearization_sliceDeriv ht.out hA.isConnection hm hC₁ hd)] at hF hi
  rw [← hi]
  exact (isAlmostComplex_sliceDeriv hA.isConnection ht.out hC₁ hd hQ hτ hs hm 0).even_index
    (leftJets_comp_self ht.out hs) (leftLp_comp_self q hs) hF

end Index

variable [Finite σ] [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] {T : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {K : Set T} {P : T → Perturbation (I := I) e q} {b : ℝ≥0}
  (hq : HasNoInvariants q) {r T₀ : ℝ} {ρ : T → ℝ}

section Equation

variable {P' : T → Perturbation (I := I) e q}
  (hP' : IsTermChange ((Ψ k).terms q T₀) P ρ K b P')
include hτ hq hP'

/-- The equations are a Fredholm family. -/
private theorem isFredholmFamily (hT₀ : 0 < T₀) (hP : ∀ t, (P t).support ⊆ {x | τ x ≤ r})
    (hc₀ : HasIndexFormula he q τ c₀) (hρ : ContDiff ℝ 2 ρ) {m : ℕ}
    {Q : Fin m → Perturbation (I := I) e q} {c : Fin m → T → ℝ} (hPQ : IsPerturbationPath P' Q c)
    {A₀ : Fin 4 → M → ℍ[ℝ]} (hA₀ : ∃ b, ∀ i x, ‖A₀ i x‖ ≤ b) {t : T} (hA : IsSolution he (P' t) A₀)
    {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ (Ψ k).terms q T₀) :
    IsFredholmFamily (hPQ.termFamily (fun m : R => m.1.2) (hρ.of_le one_le_two)) hN hA₀ ht.out hC₁
      hd ⌊c₀ + 2 * charge he A₀⌋ := by
  have := Nonempty.intro k
  have hm : MemLp (deformationPotential he A₀) ∞ (frameVolume e) := memLp_top_deformationPotential
    (fun i => (hA.isConnection i).1.continuous) hN.choose_spec hA₀.choose_spec
  obtain ⟨B, hB⟩ := hP'.exists_support_termFamily_subset hτ.toIsTorusTime hT₀ hP hR
  have hF := hτ.isFredholmFamily (hPQ.termFamily (fun m : R => m.1.2) (hρ.of_le one_le_two))
    (fun x => (hB x).1) hN hA₀ ht.out hC₁ hd hA.isConnection hm (by simp) hq fun x => (hB x).2
  let z : SolutionSpace he (termFamily P' (fun m : R => m.1.1) ρ) A₀ :=
    (⟨t, A₀, hA, .refl A₀⟩ : SolutionSpace he P' A₀).withTerms _ ρ
  have h1 := (hc₀ (hB z.time).1 (hB z.time).2 z.isSolution (z.exists_norm_form_le hA₀)
    (z.isLinearization_linearisation (hPQ.termFamily (fun m : R => m.1.2)
      (hρ.of_le one_le_two)) hN hA₀ hC₁ hd ht.out)).2
  rw [hF.index_eq z] at h1
  have h2 : c₀ + 2 * charge he A₀ = c₀ + 2 * charge he z.form := rfl
  rwa [h2, ← h1, Int.floor_intCast]

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
/-- The terms detect the cokernel. -/
private theorem eq_zero_of_terms {S : Slicing G he τ r} (hS : ∀ t, (P t).IsSlicedBy S) (hr : 0 ≤ r)
    (hrT : r < T₀) (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hC₁ : IsEmbedded he q C₁) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {t : T}
    {A : Fin 4 → M → ℍ[ℝ]} {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {v : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hA : IsSolution he (P' t) A)
    (hb : ∃ b, ∀ i x, ‖A i x‖ ≤ b) (hD : IsLinearization he (P' t) A D) (hv : ∀ J, ⟪v, D J⟫ = 0)
    (hR : ∀ R ∈ (Ψ k).terms q T₀, ⟪v, perturbationForm hA.isConnection R.2⟫ = 0) : v = 0 := by
  have := Nonempty.intro k
  obtain ⟨w, hw, hfun⟩ := hP'.exists_toFun_eq
  obtain ⟨r', S', -, hS'⟩ := S.exists_isSlicedBy_addTerms (F := (ρ t • w).support)
    hτ.toIsTorusTime (k := k) hr hrT fun R hR => hw (Finsupp.support_smul hR)
  have hS'' : ((P t).addSum (ρ t • w)).IsSlicedBy S' := hS' (P t) (hS t) _
  have hA' := (isSolution_congr fun hA => (hfun t hA).symm).2 hA
  have hm : MemLp (deformationPotential he A) ∞ (frameVolume e) := memLp_top_deformationPotential
    (fun i => (hA.isConnection i).1.continuous) hN.choose_spec hb.choose_spec
  obtain ⟨C₂, hC₂⟩ := hτ.exists_hasGap_of_integrable ht.out hq hA.isConnection hA.integrable
    ⟨r', fun x hx i => by
      have h := hA'.selfDualCurvature_add i x
      rwa [((P t).addSum (ρ t • w)).eq_zero i fun hx' => hx.not_ge (hS''.le_of_mem x hx'),
        add_zero] at h⟩
  have hD' := (isLinearization_congr (fun hA => (hfun t hA).symm) ht.out hC₁ hd hA.isConnection
    hm).2 hD
  rw [hD'.eq hd (isLinearization_sliceDeriv ht.out hA.isConnection hm hC₁ hd)] at hv
  exact hτ.toIsTorusTime.eq_zero_of_terms hq k (hτ.isExhaustion he) hN.choose_spec hb.choose_spec
    hC₂ hA' hS'' hv hR

end Equation

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν] {C : Insertions e G ι κ ℂ}
  {F : ι → κ → Set M} {W : T → ι → κ → M → ℝ} {φ : T → ι → M → ℂ} {E₀ T₁ T₂ : ℝ} {O : ι → Set M}
  (h : IsLoopFamily he τ C F W φ K P b E₀ T₁ T₂ O)
include h hτ hq

/-- Sequences of solutions have limits. -/
private theorem exists_limit {P' : T → Perturbation (I := I) e q}
    (hP' : IsTermChange ((Ψ k).terms q T₀) P ρ K b P') (hT₀ : 0 < T₀)
    (hP : ∀ t, (P t).support ⊆ {x | τ x ≤ r})
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hC₁ : IsEmbedded he q C₁)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hc₀ : HasIndexFormula he q τ c₀) (hρ : ContDiff ℝ 2 ρ) (hK : IsCompact K) (L : Adjustment C ν)
    {R : Finset (FiniteTerm I e q)} (hR : ↑R ⊆ (Ψ k).terms q T₀)
    {w : ℕ → R → ℝ} {p : ℕ → (ι → ν → ℝ) × (ι → ℂ)} {p₀ : (ι → ν → ℝ) × (ι → ℂ)} {t : ℕ → T}
    {A : ℕ → Fin 4 → M → ℍ[ℝ]} {m : ℤ} {J : Finset ι} {x : ℕ → ι → M} (hw : Tendsto w atTop (𝓝 0))
    (hp : Tendsto p atTop (𝓝 p₀)) (htK : ∀ n, t n ∈ K)
    (hA : ∀ n, IsSolution he (termFamily P' (fun m : R => m.1.1) ρ (w n, t n)) (A n))
    (hb : ∀ n, ∃ b, ∀ i x, ‖A n i x‖ ≤ b) (hm : ∀ n, ⌊c₀ + 2 * charge he (A n)⌋ ≤ m)
    (hx : ∀ n, ∀ i ∈ J, x n i ∈ tsupport (L.cutoff i) ∧
      (L.insertions W φ ρ (p n, t n)).value q (A n) (x n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (t' : T) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧ t' ∈ K ∧
      Tendsto (t ∘ ψ) atTop (𝓝 t') ∧ (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i))) ∧
      IsSolution he (P' t') B ∧ (∃ b, ∀ i x, ‖B i x‖ ≤ b) ∧
      (((∀ i ∈ J, (L.insertions W φ ρ (p₀, t')).value q B x' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
      ∃ J' ⊆ J, (∀ i ∈ J', (L.insertions W φ ρ (p₀, t')).value q B x' i = 0) ∧
        ⌊c₀ + 2 * charge he B⌋ + 2 * J.card < m + 2 * J'.card) := by
  have := Nonempty.intro k
  obtain ⟨n, Q, c, hPQ, hc, B₁, hB₁⟩ :=
    h.exists_isPerturbationPath_of_isTermChange hτ.toIsTorusTime hT₀ hρ hP'
  obtain ⟨B₂, hB₂⟩ := hτ.toIsTorusTime.exists_forall_support_subset hT₀ hR
  obtain ⟨B, hB⟩ := hP'.exists_support_termFamily_subset hτ.toIsTorusTime hT₀ hP hR
  set f : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) × T → (R → ℝ) × T := fun z => (z.1, z.2.2)
  have hf : ContDiff ℝ 1 f := by fun_prop
  have hP₁ := (hPQ.termFamily (fun m : R => m.1.2) (hρ.of_le one_le_two)).comp hf
  have hC := (L.isFamily h.isFamily hρ).comp
    (g := fun z : (R → ℝ) × ((ι → ν → ℝ) × (ι → ℂ)) × T => z.2) contDiff_snd
  have hle : ∀ {B' : ℝ}, B' ≤ max B (max B₁ B₂) → {x | τ x ≤ B'} ⊆ {x | τ x ≤ max B (max B₁ B₂)} :=
    fun hB' x (hx : τ x ≤ _) => hx.trans hB'
  have hm' : ∀ n, charge he (A n) ≤ (m - c₀) / 2 := fun n => by
    obtain ⟨D, -, -, -, h2⟩ := exists_isLinearization (hN := hN) (hC₁ := hC₁) (hd := hd) hc₀
      (hB _).1 (hB _).2 (hA n) (hb n)
    have h3 : ((⌊c₀ + 2 * charge he (A n)⌋ : ℤ) : ℝ) ≤ m := Int.cast_le.2 (hm n)
    linarith
  obtain ⟨ψ, ⟨w', p', t'⟩, x', B', hψ, ⟨-, -, ht'⟩, hlim, hlim', hB', hBb, h1⟩ :=
    hτ.exists_isClose_or_charge_add_lt hq hP₁ (fun z => (hB (f z)).1) (R := max B (max B₁ B₂))
      (fun z => (hB (f z)).2.trans (hle (le_max_left _ _))) (fun i => i.rec
        (fun i => (hB₁ i).trans (hle ((le_max_left _ _).trans (le_max_right _ _))))
        fun m => (hB₂ _ m.2).trans (hle ((le_max_right _ _).trans (le_max_right _ _))))
      (hw.isCompact_insert_range.prod (hp.isCompact_insert_range.prod hK))
      hC (fun i => L.hasCompactSupport_cutoff i) (T := C.region)
      (fun i j x hx hxF s hs => hC.point_mem i j (h.domain_subset i (L.tsupport_cutoff_subset i hx))
        hxF s hs) h.ncard_lt
      (s := fun n => (w n, p n, t n)) (fun n => ⟨.inr ⟨n, rfl⟩, .inr ⟨n, rfl⟩, htK n⟩) hA
      (a := (m - c₀) / 2) hm' (J := J) (fun n i hi => (hx n i hi).1) fun n i hi => (hx n i hi).2
  obtain rfl : w' = 0 := tendsto_nhds_unique ((continuous_fst.tendsto _).comp hlim)
    (hw.comp hψ.tendsto_atTop)
  have hlim₂ := (continuous_snd.tendsto _).comp hlim
  obtain rfl : p' = p₀ := tendsto_nhds_unique ((continuous_fst.tendsto _).comp hlim₂)
    (hp.comp hψ.tendsto_atTop)
  refine ⟨ψ, t', x', B', hψ, ht', (continuous_snd.tendsto _).comp hlim₂, hlim', hB'.congr ?_, hBb,
    h1.imp id ?_⟩
  · simp [termFamily, f, Perturbation.addTerms_toFun]
  · rintro ⟨J', hJ', h2, h3⟩
    have h4 := Int.floor_le (c₀ + 2 * charge he B')
    refine ⟨J', hJ', h2, ?_⟩
    have h5 : ((⌊c₀ + 2 * charge he B'⌋ + 2 * J.card : ℤ) : ℝ) < (m + 2 * J'.card : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h5

/-- **Families whose regions contain loops** are adjustable by terms on an end after a late time. -/
theorem IsLoopFamily.isAdjustable {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (hc₀ : HasIndexFormula he q τ c₀)
    (hE : 2 * Real.pi ^ 2 * (2 * Fintype.card ι - c₀) + b ^ 2 ≤ E₀)
    {S : Slicing G he τ r} (hS : ∀ t, (P t).IsSlicedBy S) (hr : 0 ≤ r) (hrT : r < T₀) (hT : T₂ < T₀)
    (hρ : ContDiff ℝ 2 ρ) (hK : IsCompact K)
    (hgen : ∀ t ∈ K, ρ t = 0 → IsInGeneralPosition he (P t) (C.vary (W t) (φ t)))
    {L : Adjustment C ν} (hL : ∀ t ∈ K, ∀ i x, x ∈ C.domain i → φ t i x = 0 →
      ∀ᶠ y in 𝓝 x, L.cutoff i y = 1)
    (hL' : ∀ A, IsConnection I q A → Integrable (energyDensity he A) (frameVolume e) →
      ∫ x, energyDensity he A x ∂frameVolume e ≤ E₀ →
      (∀ x, τ x ∈ Icc T₁ T₂ → ∀ i, selfDualCurvature he A i x = 0) →
      ∀ i, ∀ x ∈ tsupport (L.cutoff i), Surjective fun v : ν → ℝ =>
        transportSum q (L.path i) (fun k => v k • L.weight i k) A x) :
    IsAdjustable hN hC₁ hd L F W φ ρ K ((Ψ k).terms q T₀) (fun A => ⌊c₀ + 2 * charge he A⌋)
      {P' | IsTermChange ((Ψ k).terms q T₀) P ρ K b P'} := by
  have hT₀ := hr.trans_lt hrT
  have hτ' := hτ.isExhaustion he
  have hP := fun t => (hS t).le_of_mem
  have key : ∀ {A}, A ∈ boundedSolutions he {P' | IsTermChange ((Ψ k).terms q T₀) P ρ K b P'} K →
      ∃ P' t, IsTermChange ((Ψ k).terms q T₀) P ρ K b P' ∧ t ∈ K ∧ IsSolution he (P' t) A ∧
        (∃ b, ∀ i x, ‖A i x‖ ≤ b) ∧ ∃ R, (P' t).support ⊆ {x | τ x ≤ R} := by
    rintro A ⟨hb, P', hP', t, ht', hA⟩
    obtain ⟨R, hR⟩ := hP'.exists_forall_support_le hτ.toIsTorusTime hT₀ hP
    exact ⟨P', t, hP', ht', hA, hb, R, hR t⟩
  exact
  { contDiff := hρ
    isCompact := hK
    isFamily := h.isFamily
    domain_subset := h.domain_subset
    cutoff_eq_one := fun i x ht hx h0 => hL _ ht i x hx h0
    disjoint_term := fun i hR => disjoint_left.2 fun x hx hxR => by
      obtain ⟨B, hB⟩ := hτ.toIsTorusTime.exists_support_subset hT₀ hR
      exact ((h.lt_of_mem_region i hx).trans hT).not_ge (hB hxR).1
    disjoint_support := fun i t hP' => disjoint_left.2 fun x hx =>
      hP'.notMem_support hτ.toIsTorusTime hT₀ ((h.lt_of_mem_region i hx).trans hT)
        (disjoint_left.1 (h.disjoint_support i t) hx)
    termFamily_mem := fun hP' hR => hP'.eventually_termFamily hK hρ.continuous (fun R hR => by
      obtain ⟨a, b, -, hR⟩ := hR
      exact hR.hasCompactDomain) hR
    exists_isFredholmFamily := fun hP' => by
      obtain ⟨m, Q, c, hPQ, hc, -⟩ :=
        h.exists_isPerturbationPath_of_isTermChange hτ.toIsTorusTime hT₀ hρ hP'
      exact ⟨m, Q, c, hPQ, hc, fun hA₀ t _ hA R hR =>
        isFredholmFamily hτ k hq hP' hT₀ hP hc₀ hρ hPQ hA₀ hA hR⟩
    dim_eq := fun {A B} hA hB hAB => by
      obtain ⟨_, _, -, -, hA, -⟩ := key hA
      obtain ⟨_, _, -, -, hB, -⟩ := key hB
      obtain ⟨u, hu, hn⟩ := hAB
      have hA' := hA.gaugeTransform hu ht.out
      have h1 := hn.charge_eq hτ' hA'.isConnection hB.isConnection hA'.integrable hB.integrable
      rw [charge_gaugeTransform hu hA.isConnection] at h1
      simp only [h1]
    even_dim := fun _ hA => by
      obtain ⟨P', t, hP', -, hA, hb, R, hR⟩ := key hA
      exact even_floor (hN := hN) (hC₁ := hC₁) (hd := hd) hc₀ (hP'.hasCompactDomain t) hR hA hb hs
        hτ'
    exists_le_dim := fun {P'} hP' => by
      obtain ⟨a, -, ha⟩ := hP'.exists_isBoundedBy
      refine ⟨⌊c₀ - a ^ 2 / (2 * Real.pi ^ 2)⌋, ?_⟩
      rintro A ⟨hb, P', rfl, t, ht', hA⟩
      have h1 := (integral_nonneg fun x => energyDensity_nonneg he A x).trans
        (hA.integral_energyDensity_le (ha t ht'))
      refine Int.floor_le_floor ?_
      have h2 : a ^ 2 / (2 * Real.pi ^ 2) * (2 * Real.pi ^ 2) = (a : ℝ) ^ 2 :=
        div_mul_cancel₀ _ (by positivity)
      have h3 : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
      nlinarith
    isInGeneralPosition := fun {P' t} hP' ht' h0 => by
      obtain ⟨w, hw, hfun⟩ := hP'.exists_toFun_eq
      refine (hgen t ht' h0).congr (fun hA => ?_) ht.out hC₁ hd hN.choose_spec
      rw [hfun t hA, h0]
      simp [Perturbation.addSum_toFun]
    eq_zero_of_terms := fun hA hP' _ hb hD hv hR =>
      eq_zero_of_terms hτ k hq hP' hS hr hrT hN hC₁ hd hA hb hD hv hR
    surjective_transportSum := fun {A i x} hA hdim hx => by
      obtain ⟨P', t, hP', ht', hA, hb, R, hR⟩ := key hA
      obtain ⟨a, hab, ha⟩ := hP'.exists_isBoundedBy
      refine hL' A hA.isConnection hA.integrable
        ((hA.integral_energyDensity_le (ha t ht')).trans ?_) (fun x hx i => ?_) i x hx
      · obtain ⟨D, -, -, -, h2⟩ := exists_isLinearization (hN := hN) (hC₁ := hC₁) (hd := hd) hc₀
          (hP'.hasCompactDomain t) hR hA hb
        have h3 : ((⌊c₀ + 2 * charge he A⌋ : ℤ) : ℝ) ≤ (2 * Fintype.card ι : ℤ) :=
          Int.cast_le.2 hdim
        rw [h2] at h3
        push_cast at h3
        have h4 : (a : ℝ) ^ 2 ≤ b ^ 2 := by gcongr
        have h5 : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
        nlinarith
      · have h2 := hA.selfDualCurvature_add i x
        rwa [(P' t).eq_zero i (hP'.notMem_support hτ.toIsTorusTime hT₀ (hx.2.trans_lt hT)
          (h.notMem_support t hx)), add_zero] at h2
    exists_limit := fun hP' hR hw hp htK hA hb hm hx =>
      exists_limit hτ k hq h hP' hT₀ hP hN hC₁ hd hc₀ hρ hK L hR hw hp htK hA hb hm hx }

end FurtherProofs.PropertyP
