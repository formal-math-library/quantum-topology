/-
The signed count of solutions with insertions along a regular path of equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BorderedCount
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.PathCount
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ConditionDeriv

/-!
# Signed counts with insertions along a path of equations

The numbers of solutions with insertions near a connection agree at the ends of a path of equations
and conditions, if these are transverse along the path and if the solutions with insertions are
compact modulo gauge transformations.

## Main results

* `FurtherProofs.PropertyP.InsertionSpace.exists_finset_representatives`: there are finitely many
  classes at a time.
* `FurtherProofs.PropertyP.InsertionSpace.insertionCount_eq`: the numbers agree.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ : Type*}
  [Fintype κ] {P : ℝ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q}
  {c : κ → ℝ → ℝ} (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] (hC₁ : IsEmbedded he q C₁)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {ι κ' Φ : Type*} [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ' Φ} {F : ι → κ' → Set M} {W : ℝ → ι → κ' → M → ℝ} {φ : ℝ → ι → M → Φ}

namespace SolutionSpace

variable {z : SolutionSpace he P A₀} {x : ι → M}
  {l : ℝ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}

/-- **Transverse conditions** are onto with a kernel of dimension one. -/
theorem IsConditionDeriv.isRegular [Fintype ι] [FiniteDimensional ℂ Φ]
    (hl : z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x l)
    (hfred : (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _).IsFredholm)
    (hind : (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _).toLinearMap.index =
      Fintype.card ι * Module.finrank ℝ Φ)
    (hreg : z.IsTransverse hP hN hA₀ hC₁ hd C W φ (.id ℝ ℝ) x) :
    Invariance.IsRegular (X := ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]))
      (pathBorder (z.linearisation hP hN hA₀ ht.out hC₁ hd) l
        ((C.vary (W z.time) (φ z.time)).derivPoints q z.form x)) := by
  have := FiniteDimensional.complexToReal Φ
  refine Invariance.isRegular_pathBorder hfred ?_ (.of_comp hreg.surjective_linearisation)
    fun v => ?_
  · rw [hind]
    simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four]
    ring
  · obtain ⟨t, J, w, ξ, h0, hw, hv⟩ := hreg.exists_eq v
    refine ⟨(t, J), ξ, h0, ?_⟩
    rw [hl (t, J) w h0 hw, ← hv]
    simp [Insertions.familyDeriv]

/-- For a fixed time, the conditions are the linearised ones. -/
theorem IsConditionDeriv.isInsertionLinearization
    (hl : z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x l) :
    IsInsertionLinearization (P z.time) (C.vary (W z.time) (φ z.time)) z.form x
      (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _) (l ∘L .inr ℝ ℝ _) := by
  refine ⟨?_, fun {J w} hJ hw => (hl (0, J) w hJ hw).trans ?_⟩
  · rw [linearisation_comp_inr]
    exact isLinearization_sliceDeriv ht.out z.isSolution.isConnection _ hC₁ hd
  · rw [Insertions.familyDeriv, map_zero, add_zero]
    refine add_eq_left.2 (funext fun i => Prod.ext ?_ ?_)
    · simp [Insertions.value, Insertions.vary, transportSum]
    · simp [Insertions.value, Insertions.vary]

/-- At a regular solution, the linearised equation and conditions for a fixed time are an
isomorphism. -/
theorem IsConditionDeriv.isInvertible_border [Fintype ι] [FiniteDimensional ℂ Φ]
    (hl : z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x l)
    (hadm : (C.vary (W z.time) (φ z.time)).IsAdmissible (P z.time))
    (hreg : IsRegularInsertion he (P z.time) (C.vary (W z.time) (φ z.time)) z.form x) :
    (border (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _) (l ∘L .inr ℝ ℝ _)
      ((C.vary (W z.time) (φ z.time)).derivPoints q z.form x)).IsInvertible := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  obtain ⟨⟨D, l'⟩, h2, h3⟩ := hreg
  obtain ⟨rfl, h4⟩ := h2.eq ht.out z.isSolution.isConnection
    (z.memLp_deformationPotential hN hA₀) hC₁ hd hadm hl.isInsertionLinearization
  exact isInvertible_border_congr h3 h4

/-- **The signs of the solutions at the ends** of a path. -/
theorem IsConditionDeriv.insertionSign_eq [Fintype ι] [FiniteDimensional ℂ Φ]
    (hl : z.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ x l) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hdom : (P z.time).HasCompactDomain)
    (hadm : (C.vary (W z.time) (φ z.time)).IsAdmissible (P z.time))
    (hreg : IsRegularInsertion he (P z.time) (C.vary (W z.time) (φ z.time)) z.form x) :
    insertionSign (P z.time) (C.vary (W z.time) (φ z.time)) z.form x ht.out hs =
      complexSign ((leftJets ht.out hs).prodMap (pointLeft ι))
        ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _) (l ∘L .inr ℝ ℝ _)
          ((C.vary (W z.time) (φ z.time)).derivPoints q z.form x)) := by
  have hA := z.isSolution.isConnection
  have hm := z.memLp_deformationPotential hN hA₀
  refine FurtherProofs.PropertyP.insertionSign_eq ht.out hA hm hC₁ hd hadm hs
    hl.isInsertionLinearization (hl.isInvertible_border hP hN hA₀ hC₁ hd hadm hreg) ?_
  rw [linearisation_comp_inr]
  exact isAlmostComplex_sliceDeriv hA ht.out hC₁ hd hdom hτ hs hm 0

end SolutionSpace

namespace InsertionSpace

variable [Fintype ι] [FiniteDimensional ℂ Φ] {hC : C.IsFamily 1 F W φ}

include hN hA₀ hC₁ hd in
/-- **The number of solutions with insertions at a time** in terms of representatives. -/
theorem insertionCount_eq_sum {τ : M → ℝ} (hτ : IsExhaustion e τ) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) {t : ℝ} (hdom : (P t).HasCompactDomain)
    (hadm : (C.vary (W t) (φ t)).IsAdmissible (P t)) {R : Finset (InsertionSpace he P A₀ hC)}
    (hR : ∀ r ∈ R, r.solution.time = t) (hR' : ∀ y : InsertionSpace he P A₀ hC,
      y.solution.time = t → ∃! r, r ∈ R ∧ ∃ g : nearGauge e q A₀, g • y = r) :
    insertionCount (P t) (C.vary (W t) (φ t)) A₀ ht.out hs = ∑ r ∈ R,
      insertionSign (P r.solution.time) (C.vary (W r.solution.time) (φ r.solution.time))
        r.solution.form r.point ht.out hs := by
  obtain ⟨N, hN'⟩ := hN
  rw [FurtherProofs.PropertyP.insertionCount_eq_sum ht.out hC₁ hd hadm hs hdom hτ hN' hA₀ (R := R)
    (f := fun r => (r.solution.form, r.point)) (fun r hr => ?_) fun z hz => ?_]
  · exact Finset.sum_congr rfl fun r hr => by rw [hR r hr]
  · refine ⟨⟨hR r hr ▸ r.solution.isSolution, r.solution.isNear⟩, r.mem_domain, ?_⟩
    rw [← hR r hr]
    exact r.value_eq_zero
  · obtain ⟨r, ⟨hr, h⟩, hu⟩ := hR' ⟨⟨t, z.1, hz.1.1, hz.1.2⟩, z.2, hz.2.1, hz.2.2⟩ rfl
    obtain ⟨h1, h2⟩ := exists_smul_eq_iff.1 h
    refine ⟨r, ⟨hr, (SolutionSpace.exists_smul_eq_iff.1 h1).2, h2⟩, fun r' h' => hu r' ⟨h'.1, ?_⟩⟩
    exact exists_smul_eq_iff.2
      ⟨SolutionSpace.exists_smul_eq_iff.2 ⟨(hR r' h'.1).symm, h'.2.1⟩, h'.2.2⟩

omit [FiniteDimensional ℂ Φ] in
include hP hN hA₀ hC₁ hd in
/-- To first order, the pairing with an element of the kernel is constant on orbits. -/
theorem eventually_abs_inner_difference_le {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) (z : InsertionSpace he P A₀ hC) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q z.solution.form C₀)
    {k : ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ])}
    (hk : z.solution.linearisation hP hN hA₀ ht.out hC₁ hd (k.1, k.2.1) = 0) {c : ℝ≥0}
    (hc : 0 < c) : ∀ᶠ p in 𝓝 (z, z), (∃ g : nearGauge e q A₀, g • p.1 = p.2) →
      ENNReal.ofReal |⟪insertionValue ι he q k.2, (z.difference p.1).2 - (z.difference p.2).2⟫| ≤
        c * (edist p.1.solution z.solution + edist p.2.solution z.solution) := by
  have h1 := z.solution.eventually_abs_inner_difference_le (k := formValue q he k.2.1) hχ hgap
    (fun f hf => (integral_congr_ae (by
      filter_upwards [coeFn_formValue k.2.1] with x hx
      rw [hx])).trans (z.solution.isCoclosed_of_linearisation_eq_zero ht.out hC₁ hd hP hN hA₀ hk f
        hf)) hc
  have h2 : Continuous fun z : InsertionSpace he P A₀ hC => z.solution := isInducing.continuous.fst
  filter_upwards [(h2.prodMap h2).continuousAt.eventually h1] with p hp hg
  obtain ⟨h3, h4⟩ := exists_smul_eq_iff.1 hg
  refine (congrArg (fun r => ENNReal.ofReal |r|) ?_).trans_le (hp h3)
  rw [insertionValue_apply, WithLp.prod_inner_apply]
  refine add_eq_left.2 ?_
  have h5 : ((z.difference p.1).2 - (z.difference p.2).2).ofLp.2 = 0 := by
    simp [difference, h4]
  rw [h5, inner_zero_right]

/-- The signed counts of the solutions with insertions at the ends of a path agree. -/
private theorem sum_complexSign_eq {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (hdom : ∀ t, (P t).HasCompactDomain) (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hgap : ∀ z : SolutionSpace he P A₀, ∃ C₀, HasGap (I := I) e q z.form C₀)
    {l : InsertionSpace he P A₀ hC → ℝ × TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      ι → ℍ[ℝ] × Φ}
    (hl : ∀ y : InsertionSpace he P A₀ hC,
      y.solution.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ y.point (l y))
    (hreg : ∀ z : InsertionSpace he P A₀ hC, Invariance.IsRegular
      (X := ℝ × TwistedJets (twistForm q) imaginaryForms he × (ι → ℍ[ℝ]))
      (pathBorder (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd) (l z) z.derivPoints))
    (hCd : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i)
    {U₀ : SolutionSpace he P A₀ → Set (ℝ × TwistedJets (twistForm q) imaginaryForms he)}
    {χ₀ : SolutionSpace he P A₀ → ℝ × TwistedJets (twistForm q) imaginaryForms he →
      SolutionSpace he P A₀}
    (hU₀ : ∀ z, Invariance.IsZeroChart (nearGauge e q A₀) edist (formValue q he)
      SolutionSpace.difference z (U₀ z) (z.equation hP hN hA₀ ht.out hC₁ hd) (χ₀ z))
    (hχ₀ : ∀ z, ∀ x ∈ U₀ z, z.equation hP hN hA₀ ht.out hC₁ hd x = 0 → z.IsTranslate x (χ₀ z x))
    (hsurj : ∀ z : InsertionSpace he P A₀ hC,
      Function.Surjective (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd))
    [∀ z : SolutionSpace he P A₀,
      FiniteDimensional ℝ (z.linearisation hP hN hA₀ ht.out hC₁ hd).ker]
    {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → InsertionSpace he P A₀ hC, (∀ n, (y n).solution.time ∈ Icc a b) →
      ∃ (z : InsertionSpace he P A₀ hC) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
        StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z))
    (hend : ∀ z : InsertionSpace he P A₀ hC, z.solution.time = a ∨ z.solution.time = b →
      (border (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _) (l z ∘L .inr ℝ ℝ _)
        z.derivPoints).IsInvertible) {Ra Rb : Finset (InsertionSpace he P A₀ hC)}
    (hRa : ∀ r ∈ Ra, r.solution.time = a) (hRb : ∀ r ∈ Rb, r.solution.time = b)
    (hRa' : ∀ y : InsertionSpace he P A₀ hC, y.solution.time = a →
      ∃! r, r ∈ Ra ∧ ∃ g : nearGauge e q A₀, g • y = r)
    (hRb' : ∀ y : InsertionSpace he P A₀ hC, y.solution.time = b →
      ∃! r, r ∈ Rb ∧ ∃ g : nearGauge e q A₀, g • y = r) :
    ∑ r ∈ Ra, complexSign ((leftJets ht.out hs).prodMap (pointLeft ι))
        ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (r.solution.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _)
          (l r ∘L .inr ℝ ℝ _) r.derivPoints) =
      ∑ r ∈ Rb, complexSign ((leftJets ht.out hs).prodMap (pointLeft ι))
        ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border (r.solution.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _)
          (l r ∘L .inr ℝ ℝ _) r.derivPoints) := by
  have := FiniteDimensional.complexToReal Φ
  choose C₀ hC₀ using hgap
  have hL : ∀ z : InsertionSpace he P A₀ hC, IsAlmostComplex (leftJets ht.out hs) (leftLp q hs)
      (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _) := fun z => by
    rw [SolutionSpace.linearisation_comp_inr]
    exact isAlmostComplex_sliceDeriv _ ht.out hC₁ hd (hdom _) hτ hs _ 0
  have hQ := (isPreconnected_unitQuaternions ι).image _
    (continuous_conditionTurn (Φ := Φ)).continuousOn
  have hQ1 : .id ℝ (ι → ℍ[ℝ] × Φ) ∈ (fun p => conditionTurn Φ p.1 p.2) ''
      {p : (ι → ℍ[ℝ]) × (ι → ℍ[ℝ]) | (∀ i, ‖p.1 i‖ = 1) ∧ ∀ i, ‖p.2 i‖ = 1} :=
    ⟨(1, 1), by simp, ContinuousLinearMap.ext fun v => funext fun i => by simp⟩
  have hQi : ∀ T ∈ (fun p => conditionTurn Φ p.1 p.2) ''
      {p : (ι → ℍ[ℝ]) × (ι → ℍ[ℝ]) | (∀ i, ‖p.1 i‖ = 1) ∧ ∀ i, ‖p.2 i‖ = 1}, T.IsInvertible := by
    rintro _ ⟨p, hp, rfl⟩
    exact isInvertible_conditionTurn (fun i => norm_ne_zero_iff.1 (by simp [hp.1 i]))
      fun i => norm_ne_zero_iff.1 (by simp [hp.2 i])
  have h1 := Invariance.sum_complexSign_border_eq (j := insertionValue ι he q)
    (σ := fun y w => edist y.solution w.solution) (leftJets_comp_self ht.out hs)
    (leftLp_comp_self q hs) (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ)
    injective_insertionValue hreg hL (fun (g : nearGauge e q A₀) y y' =>
      edist_smul_left g y.solution y'.solution) (fun z => exists_isZeroChart_isConditionDeriv hN hA₀
        hC₁ hd hP hCP hCd (hU₀ z.solution) (hχ₀ z.solution) (hsurj z) hl) hQ hQ1 hQi
    (exists_isComplexIso hN hA₀ hC₁ hd hP hCP hl hs) (fun z k hk c hc =>
      z.eventually_abs_inner_difference_le hP hN hA₀ hC₁ hd hχ (hC₀ z.solution) hk hc)
    (SolutionSpace.continuous_time.comp isInducing.continuous.fst) (fun _ _ => rfl) (fun _ _ => rfl)
    hab hcompact hend hRa hRb hRa' hRb'
  exact h1

section Path

variable {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {S : ℝ≥0}
  (hS : IsSobolevPiece I e univ S) (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
  (hCd : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i)
  (hgap : ∀ z : SolutionSpace he P A₀, ∃ C₀, HasGap (I := I) e q z.form C₀)
  (hsmooth : ∀ z : SolutionSpace he P A₀, ∃ r > 0, ∀ s J, |s| < r → ‖J‖ < r →
    z.equation hP hN hA₀ ht.out hC₁ hd (s, J) = 0 → ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
  (hker : ∀ z : SolutionSpace he P A₀,
    FiniteDimensional ℝ (z.linearisation hP hN hA₀ ht.out hC₁ hd).ker)
  (hsurj : ∀ z : InsertionSpace he P A₀ hC,
    Function.Surjective (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd))

include hτ hχ hS hCP hCd hgap hsmooth hker hsurj

/-- The linearised conditions at the solutions. -/
private theorem exists_isConditionDeriv (z : InsertionSpace he P A₀ hC) :
    ∃ l, z.solution.IsConditionDeriv hP hN hA₀ hC₁ hd C W φ z.point l := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨C₀, hC₀⟩ := hgap z.solution
  obtain ⟨r, hr, hrs⟩ := hsmooth z.solution
  obtain ⟨U₀, χ₀, hU₀, hχ₀⟩ :=
    z.solution.exists_isZeroChart_of_smooth hP hN hA₀ hC₁ hd hτ hχ hS hC₀ hr hrs
  refine z.solution.exists_isConditionDeriv hP hN hA₀ hC₁ hd hC hCP (hsurj z) ?_ fun i =>
    (hCd i).2 (z.mem_domain i)
  filter_upwards [hU₀.isOpen.mem_nhds hU₀.zero_mem] with x hx h0 using ⟨_, hχ₀ x hx h0⟩

/-- **The classes of solutions with insertions at a time** are finite in number, if the solutions
are regular and compact modulo gauge transformations. -/
theorem exists_finset_representatives {t : ℝ}
    (hcompact : ∀ y : ℕ → InsertionSpace he P A₀ hC, (∀ n, (y n).solution.time = t) →
      ∃ (z : InsertionSpace he P A₀ hC) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
        StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z))
    (hadm : (C.vary (W t) (φ t)).IsAdmissible (P t))
    (hreg : ∀ z : InsertionSpace he P A₀ hC, z.solution.time = t →
      IsRegularInsertion he (P z.solution.time)
        (C.vary (W z.solution.time) (φ z.solution.time)) z.solution.form z.point) :
    ∃ R : Finset (InsertionSpace he P A₀ hC), (∀ r ∈ R, r.solution.time = t) ∧
      ∀ y : InsertionSpace he P A₀ hC, y.solution.time = t →
        ∃! r, r ∈ R ∧ ∃ g : nearGauge e q A₀, g • y = r := by
  have := FiniteDimensional.complexToReal Φ
  choose l hl using
    exists_isConditionDeriv hP hN hA₀ hC₁ hd hτ hχ hS hCP hCd hgap hsmooth hker hsurj
  refine Invariance.exists_finset_representatives (fun g y => rfl)
    (SolutionSpace.continuous_time.comp isInducing.continuous.fst) hcompact
      fun z (hz : z.solution.time = t) => ?_
  obtain ⟨C₀, hC₀⟩ := hgap z.solution
  obtain ⟨r, hr, hrs⟩ := hsmooth z.solution
  obtain ⟨U₀, χ₀, hU₀, hχ₀⟩ :=
    z.solution.exists_isZeroChart_of_smooth hP hN hA₀ hC₁ hd hτ hχ hS hC₀ hr hrs
  obtain ⟨U, Ψ, χ, l₀, l', h, hΨ, hl₀, -⟩ := exists_isZeroChart_isConditionDeriv hN hA₀ hC₁
    hd hP hCP hCd hU₀ hχ₀ (hsurj z) hl
  refine h.eventually_exists_smul_eq (fun g y => rfl) (fun _ _ => rfl) ?_
  rw [hΨ, pathBorder_comp_inr]
  exact isInvertible_border_congr ((hl z).isInvertible_border hP hN hA₀ hC₁ hd (hz ▸ hadm)
    (hreg z hz)) fun v hv => hl₀ (0, v) hv

end Path

/-- **The number of solutions with insertions does not change along a regular path of equations and
conditions**, if the solutions with insertions are compact modulo gauge transformations. -/
theorem insertionCount_eq {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hdom : ∀ t, (P t).HasCompactDomain)
    (hCP : ∀ i t, Disjoint (C.region i) (P t).support)
    (hCd : ∀ i, IsOpen (C.domain i) ∧ C.domain i ⊆ C.region i)
    (hgap : ∀ z : SolutionSpace he P A₀, ∃ C₀, HasGap (I := I) e q z.form C₀)
    (hsmooth : ∀ z : SolutionSpace he P A₀, ∃ r > 0, ∀ s J, |s| < r → ‖J‖ < r →
      z.equation hP hN hA₀ ht.out hC₁ hd (s, J) = 0 → ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hfred : ∀ z : SolutionSpace he P A₀,
      (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _).IsFredholm ∧
      (z.linearisation hP hN hA₀ ht.out hC₁ hd ∘L .inr ℝ ℝ _).toLinearMap.index =
        Fintype.card ι * Module.finrank ℝ Φ)
    (hreg : ∀ z : InsertionSpace he P A₀ hC,
      z.solution.IsTransverse hP hN hA₀ hC₁ hd C W φ (.id ℝ ℝ) z.point)
    {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → InsertionSpace he P A₀ hC, (∀ n, (y n).solution.time ∈ Icc a b) →
      ∃ (z : InsertionSpace he P A₀ hC) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
        StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z))
    (hadm : ∀ t, t = a ∨ t = b → (C.vary (W t) (φ t)).IsAdmissible (P t))
    (hend : ∀ z : InsertionSpace he P A₀ hC, z.solution.time = a ∨ z.solution.time = b →
      IsRegularInsertion he (P z.solution.time)
        (C.vary (W z.solution.time) (φ z.solution.time)) z.solution.form z.point) :
    insertionCount (P a) (C.vary (W a) (φ a)) A₀ ht.out hs =
      insertionCount (P b) (C.vary (W b) (φ b)) A₀ ht.out hs := by
  have hsurj : ∀ z : InsertionSpace he P A₀ hC,
      Function.Surjective (z.solution.linearisation hP hN hA₀ ht.out hC₁ hd) := fun z =>
    .of_comp (hreg z).surjective_linearisation
  have hker : ∀ z : SolutionSpace he P A₀,
      FiniteDimensional ℝ (z.linearisation hP hN hA₀ ht.out hC₁ hd).ker := fun z =>
    (isFredholm_of_comp_inr (hfred z).1).1.finite_ker
  have hfin : ∀ t, t = a ∨ t = b → ∃ R : Finset (InsertionSpace he P A₀ hC),
      (∀ r ∈ R, r.solution.time = t) ∧ ∀ y : InsertionSpace he P A₀ hC, y.solution.time = t →
        ∃! r, r ∈ R ∧ ∃ g : nearGauge e q A₀, g • y = r := fun t ht' =>
    exists_finset_representatives hP hN hA₀ hC₁ hd hτ hχ hS hCP hCd hgap hsmooth hker hsurj
      (fun y hy => hcompact y fun n => by
        rw [hy n]
        rcases ht' with rfl | rfl
        exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le])
      (hadm t ht') fun z hz => hend z (hz ▸ ht')
  choose l hl using
    exists_isConditionDeriv hP hN hA₀ hC₁ hd hτ hχ hS hCP hCd hgap hsmooth hker hsurj
  obtain ⟨Ra, hRa, hRa'⟩ := hfin a (.inl rfl)
  obtain ⟨Rb, hRb, hRb'⟩ := hfin b (.inr rfl)
  have hsign := fun (z : InsertionSpace he P A₀ hC)
      (hz : z.solution.time = a ∨ z.solution.time = b) =>
    (hl z).insertionSign_eq hP hN hA₀ hC₁ hd hτ hs (hdom _) (hadm _ hz) (hend z hz)
  rw [insertionCount_eq_sum hN hA₀ hC₁ hd hτ hs (hdom a) (hadm a (.inl rfl)) hRa hRa',
    insertionCount_eq_sum hN hA₀ hC₁ hd hτ hs (hdom b) (hadm b (.inr rfl)) hRb hRb',
    Finset.sum_congr rfl fun r hr => hsign r (.inl (hRa r hr)),
    Finset.sum_congr rfl fun r hr => hsign r (.inr (hRb r hr))]
  choose C₀ hC₀ using hgap
  choose r hr hrs using hsmooth
  choose U₀ χ₀ hU₀ hχ₀ using fun z : SolutionSpace he P A₀ =>
    z.exists_isZeroChart_of_smooth hP hN hA₀ hC₁ hd hτ hχ hS (hC₀ z) (hr z) (hrs z)
  exact sum_complexSign_eq hP hN hA₀ hC₁ hd hτ hχ hs hdom hCP (fun z => ⟨C₀ z, hC₀ z⟩) hl
    (fun z => (hl z).isRegular hP hN hA₀ hC₁ hd (hfred _).1 (hfred _).2 (hreg z)) hCd hU₀ hχ₀ hsurj
    hab hcompact (fun z hz => (hl z).isInvertible_border hP hN hA₀ hC₁ hd (hadm _ hz) (hend z hz))
    hRa hRb hRa' hRb'

end InsertionSpace

end FurtherProofs.PropertyP
