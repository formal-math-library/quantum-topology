/-
The signed count of solutions along a regular path of equations on a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.ComplexCount
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Isolated
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceChart
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SlicePart

/-!
# Signed counts along a path of equations

The numbers of solutions near a connection agree at the ends of a regular path of equations, if the
solutions are compact modulo gauge transformations and if small zeros of the equation with gauge
fixing are smooth.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.exists_isZeroChart_of_smooth`: charts.
* `FurtherProofs.PropertyP.SolutionSpace.solutionCount_eq`: the numbers agree.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]

namespace SolutionSpace

variable {κ : Type*} [Fintype κ] {P : ℝ → Perturbation (I := I) e q}
  {Q : κ → Perturbation (I := I) e q} {c : κ → ℝ → ℝ} (hP : IsPerturbationPath P Q c)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) {A₀ : Fin 4 → M → ℍ[ℝ]}
  (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K) {C : ℝ≥0} [ht : Fact (IsTwist e q)] (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

theorem linearisation_comp_inr (z : SolutionSpace he P A₀) :
    z.linearisation hP hN hA₀ ht.out hC hd ∘L .inr ℝ ℝ _ =
      sliceDeriv (P z.time) ht.out z.isSolution.isConnection
        (z.memLp_deformationPotential hN hA₀) hC hd 0 := by
  ext x
  simp [linearisation, pathDeriv]

/-- **Charts of the space of solutions** exist if small zeros of the equation are smooth. -/
theorem exists_isZeroChart_of_smooth {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {C₀ S : ℝ≥0} (hS : IsSobolevPiece I e univ S)
    (z : SolutionSpace he P A₀) (hgap : HasGap (I := I) e q z.form C₀) {r : ℝ} (hr : 0 < r)
    (hreg : ∀ s J, |s| < r → ‖J‖ < r → z.equation hP hN hA₀ ht.out hC hd (s, J) = 0 →
      ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K) :
    ∃ (U : Set (ℝ × TwistedJets (twistForm q) imaginaryForms he))
      (χ : ℝ × TwistedJets (twistForm q) imaginaryForms he → SolutionSpace he P A₀),
      Invariance.IsZeroChart (nearGauge e q A₀) edist (formValue q he) difference z U
        (z.equation hP hN hA₀ ht.out hC hd) χ ∧
      ∀ x ∈ U, z.equation hP hN hA₀ ht.out hC hd x = 0 → z.IsTranslate x (χ x) := by
  obtain ⟨δ, hδ, hinj⟩ := z.exists_eq_of_isGaugeEquivalent hP hN hA₀ ht.out hC hd hχ hgap hS
  have hball : ∀ {x : ℝ × TwistedJets (twistForm q) imaginaryForms he} {ε : ℝ},
      x ∈ Metric.ball 0 ε ↔ |x.1| < ε ∧ ‖x.2‖ < ε := fun {x ε} => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
  have hform : ∀ {y : SolutionSpace he P A₀} {w : M → FormSpace}, y.form = z.form + components w →
      toForm (y.form - z.form) = w := fun {y w} h => by
    rw [h, add_sub_cancel_left]
    rfl
  refine z.exists_isZeroChart hN hA₀ hC hd hP (lt_min hδ hr) (fun x hx h => ?_) (fun ε hε => ?_)
    fun x hx x' hx' h h' y y' hy hy' hg => ?_
  · obtain ⟨h1, h2⟩ := hball.1 hx
    obtain ⟨w, hw, hwb⟩ := hreg _ _ (h1.trans_le (min_le_right _ _))
      (h2.trans_le (min_le_right _ _)) h
    obtain ⟨y, hyt, hy⟩ := z.exists_of_equation_eq_zero hP hN hA₀ ht.out hC hd hw hwb h
    exact ⟨y, hyt, by rwa [hform hy]⟩
  · have h1 : ∀ᶠ y : SolutionSpace he P A₀ in 𝓝 z, |y.time - z.time| < ε :=
      (continuous_time.sub continuous_const).abs.continuousAt.eventually_lt_const (by simpa)
    filter_upwards [z.eventually_exists_smul hP hN hA₀ ht.out hC hd hχ hτ hgap hr hreg hε, h1]
      with y ⟨g, w, J, hw, hJ, hy, h⟩ hyt
    exact ⟨(y.time - z.time, J), hball.2 ⟨hyt, hJ⟩, h, g • y,
      ⟨(add_sub_cancel z.time y.time).symm, by rwa [hform hy]⟩, g⁻¹, inv_smul_smul g y⟩
  · obtain ⟨h1, h2⟩ := exists_smul_eq_iff.1 hg
    rw [hy.time_eq, hy'.time_eq, add_right_inj] at h1
    refine Prod.ext h1 (hinj x.1 x.2 x'.2 _ _ ((hball.1 hx).2.trans_le (min_le_left _ _))
      ((hball.1 hx').2.trans_le (min_le_left _ _)) hy.isSmoothJet hy'.isSmoothJet h
      (by rw [h1]; exact h') ?_)
    have h3 : ∀ y : SolutionSpace he P A₀,
        z.form + components (toForm (y.form - z.form)) = y.form := fun y => add_sub_cancel _ _
    rwa [h3, h3]

/-- **The number of solutions does not change along a regular path of equations**, if the solutions
are compact modulo gauge transformations. -/
theorem solutionCount_eq {τ : M → ℝ} (hτ : IsExhaustion e τ) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hdom : ∀ t, (P t).HasCompactDomain)
    (hgap : ∀ z : SolutionSpace he P A₀, ∃ C₀, HasGap (I := I) e q z.form C₀)
    (hsmooth : ∀ z : SolutionSpace he P A₀, ∃ r > 0, ∀ s J, |s| < r → ‖J‖ < r →
      z.equation hP hN hA₀ ht.out hC hd (s, J) = 0 → ∃ w, IsSmoothJet J w ∧ ∃ K, ∀ x, ‖w x‖ ≤ K)
    (hreg : ∀ z : SolutionSpace he P A₀,
      Invariance.IsRegular (z.linearisation hP hN hA₀ ht.out hC hd))
    {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → SolutionSpace he P A₀, (∀ n, (y n).time ∈ Icc a b) →
      ∃ (z : SolutionSpace he P A₀) (φ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
        StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z : SolutionSpace he P A₀, z.time = a ∨ z.time = b →
      IsRegularSolution he (P z.time) z.form) :
    solutionCount (P a) A₀ ht.out hs = solutionCount (P b) A₀ ht.out hs := by
  choose C₀ hC₀ using hgap
  choose r hr hrs using hsmooth
  have hchart := fun z : SolutionSpace he P A₀ =>
    z.exists_isZeroChart_of_smooth hP hN hA₀ hC hd hτ hχ hS (hC₀ z) (hr z) (hrs z)
  set L : SolutionSpace he P A₀ → _ := (linearisation hP hN hA₀ · ht.out hC hd)
  have hinv : ∀ z : SolutionSpace he P A₀, z.time = a ∨ z.time = b →
      (L z ∘L .inr ℝ ℝ _).IsInvertible := fun z hz => by
    rw [linearisation_comp_inr hP hN hA₀ hC hd]
    exact (isRegularSolution_iff _ _ _ hC hd).1 (hend z hz)
  have hfin : ∀ t, t = a ∨ t = b → ∃ R : Finset (SolutionSpace he P A₀), (∀ r ∈ R, r.time = t) ∧
      ∀ y : SolutionSpace he P A₀, y.time = t →
        ∃! r, r ∈ R ∧ ∃ g : nearGauge e q A₀, g • y = r := fun t ht' => by
    refine Invariance.exists_finset_representatives time_smul continuous_time
      (fun y hy => hcompact y fun n => ?_) fun z hz => ?_
    · rw [hy n]
      rcases ht' with rfl | rfl
      · exact left_mem_Icc.2 hab.le
      · exact right_mem_Icc.2 hab.le
    · obtain ⟨U, χ, h, -⟩ := hchart z
      exact h.eventually_exists_smul_eq time_smul (fun _ _ => rfl)
        ((z.hasFDerivAt_equation hP hN hA₀ hC hd).fderiv ▸ hinv z (hz ▸ ht'))
  have hcount : ∀ t, t = a ∨ t = b → ∀ R : Finset (SolutionSpace he P A₀), (∀ r ∈ R, r.time = t) →
      (∀ y : SolutionSpace he P A₀, y.time = t →
        ∃! r, r ∈ R ∧ ∃ g : nearGauge e q A₀, g • y = r) →
      solutionCount (P t) A₀ ht.out hs =
        ∑ r ∈ R, complexSign (leftJets ht.out hs) (leftLp q hs) (L r ∘L .inr ℝ ℝ _) := by
    obtain ⟨N, hN'⟩ := hN
    rintro t ht' R hR hR'
    rw [solutionCount_eq_sum ht.out hs hC hd (hdom t) hN' hτ hA₀ (R := R) (f := SolutionSpace.form)
      (fun r hr => ⟨hR r hr ▸ r.isSolution, r.isNear⟩) fun A hA => ?_]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [linearisation_comp_inr hP _ hA₀ hC hd, ← hR r hr]
      exact solutionSign_eq _ _ _ _ _ _ (hend r (hR r hr ▸ ht'))
    · obtain ⟨r, ⟨hr, h⟩, hu⟩ := hR' ⟨t, A, hA.1, hA.2⟩ rfl
      exact ⟨r, ⟨hr, (exists_smul_eq_iff.1 h).2⟩, fun r' h' =>
        hu r' ⟨h'.1, exists_smul_eq_iff.2 ⟨(hR r' h'.1).symm, h'.2⟩⟩⟩
  obtain ⟨Ra, hRa, hRa'⟩ := hfin a (.inl rfl)
  obtain ⟨Rb, hRb, hRb'⟩ := hfin b (.inr rfl)
  rw [hcount a (.inl rfl) Ra hRa hRa', hcount b (.inr rfl) Rb hRb hRb']
  refine Invariance.sum_complexSign_eq (G := nearGauge e q A₀) (j := formValue q he)
    (D := difference) (τ := SolutionSpace.time) (leftJets_comp_self ht.out hs)
    (leftLp_comp_self q hs) injective_formValue hreg (fun z => ?_) edist_smul_left (fun z => ?_)
    (fun g y => ?_) (fun z k hk c hc => ?_) continuous_time time_smul (fun _ _ => rfl) hab hcompact
    hinv hRa hRb hRa' hRb'
  · rw [linearisation_comp_inr]
    exact isAlmostComplex_sliceDeriv _ ht.out hC hd (hdom _) hτ hs _ 0
  · obtain ⟨U, χ, h, hχ⟩ := hchart z
    refine ⟨U, _, χ, h, (z.hasFDerivAt_equation hP hN hA₀ hC hd).fderiv, ?_⟩
    refine z.tendsto_linearisation hP hN hA₀ hC hd (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h.isOpen.mem_nhds h.zero_mem)] with x h0 hx using hχ x hx h0
  · obtain ⟨A, B, R, hA, hB, hAB, hR, hD, -⟩ := exists_isComplexIso hP hC hd hN hA₀ hs g y
    exact ⟨A, B, R, hA, hB, hAB, hR, hD⟩
  · refine z.eventually_abs_inner_difference_le hχ (hC₀ z) (fun f hf => ?_) hc
    refine (integral_congr_ae ?_).trans
      (z.isCoclosed_of_linearisation_eq_zero ht.out hC hd hP hN hA₀ hk f hf)
    filter_upwards [coeFn_formValue k.2] with x hx
    rw [hx]

end SolutionSpace

end FurtherProofs.PropertyP
