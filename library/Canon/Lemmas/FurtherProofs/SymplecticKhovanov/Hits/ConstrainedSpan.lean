/-
Velocities that complete the linearised equation together with conditions on a part of the strip.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.FibredSpan
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.VerticalCokernel

/-!
# Spanning directions under conditions

Let finitely many linear conditions on the sections along a disc see only the complement of a
connected open part `Ω` of the strip, and let them take all values at vertical sections that solve
the linearised equation almost everywhere off `Ω`.  Then vertical velocities over `Ω` complete the
range of the linearised equation together with the conditions.

## Main results

* `SeidelSmith.isClosed_map_ker`: the image of a subspace of finite codimension.
* `SeidelSmith.IsStraightPair.exists_constrained_directions`: the spanning directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath lead)
open FloerAnalysis.GLUB (flatPath flatDeriv fibreDeriv)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

/-- A Fredholm operator maps the kernel of finitely many conditions to a closed subspace of finite
codimension. -/
theorem isClosed_map_ker {W L F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {D : W →L[ℝ] L} (hD : D.IsFredholm) (Λ : W →L[ℝ] F) :
    IsClosed (Λ.ker.map D.toLinearMap : Set L) ∧ (Λ.ker.map D.toLinearMap).CoFG := by
  constructor
  · have h1 : IsClosed ((↑) ⁻¹' (Λ.ker.map D.toLinearMap : Set L) : Set (range D)) := by
      rw [← hD.isStrictMap.isClosed_preimage]
      have h2 : rangeFactorization D ⁻¹' ((↑) ⁻¹' (Λ.ker.map D.toLinearMap : Set L)) =
          Λ ⁻¹' (D.ker.map Λ.toLinearMap : Set F) := by
        ext w
        constructor
        · rintro ⟨k, hk, hkw⟩
          refine ⟨w - k, ?_, ?_⟩
          · exact LinearMap.mem_ker.2 ((map_sub D w k).trans (sub_eq_zero.2 hkw.symm))
          · exact (map_sub Λ w k).trans ((congrArg (Λ w - ·) hk).trans (sub_zero _))
        · rintro ⟨k, hk, hkw⟩
          refine ⟨w - k, LinearMap.mem_ker.2 ((map_sub Λ w k).trans (sub_eq_zero.2 hkw.symm)), ?_⟩
          exact (map_sub D w k).trans ((congrArg (D w - ·) hk).trans (sub_zero _))
      rw [h2]
      exact (Submodule.closed_of_finiteDimensional _).preimage Λ.continuous
    have h3 := (show IsClosed (range D) from
      hD.isClosed_range).isClosedEmbedding_subtypeVal.isClosedMap _ h1
    rwa [Subtype.image_preimage_coe, inter_eq_right.2] at h3
    rintro _ ⟨w, -, rfl⟩
    exact mem_range_self w
  · set R := Λ.ker.map D.toLinearMap
    have hΛ : Module.Finite ℝ (W ⧸ Λ.ker) := Submodule.CoFG.ker Λ.toLinearMap
    have h1 : Module.Finite ℝ (D.range.map R.mkQ) := by
      let f : W →ₗ[ℝ] D.range.map R.mkQ := (R.mkQ.comp D.toLinearMap).codRestrict _ fun w =>
        ⟨D w, ⟨w, rfl⟩, rfl⟩
      refine Module.Finite.of_surjective (Λ.ker.liftQ f fun w hw => Subtype.ext
        ((Submodule.Quotient.mk_eq_zero R).2 ⟨w, hw, rfl⟩)) ?_
      rintro ⟨_, _, ⟨w, rfl⟩, rfl⟩
      exact ⟨Λ.ker.mkQ w, rfl⟩
    have h2 : Module.Finite ℝ ((L ⧸ R) ⧸ D.range.map R.mkQ) := by
      have := hD.finite_coker
      exact Module.Finite.of_surjective (D.range.mapQ (D.range.map R.mkQ) R.mkQ
        (Submodule.le_comap_map _ _)) (by
          rintro ⟨⟨z⟩⟩
          exact ⟨D.range.mkQ z, rfl⟩)
    exact Module.Finite.of_submodule_quotient (D.range.map R.mkQ)

/-- Vectors that complete the image of the kernel of the conditions `Λ` complete the operator and
the conditions together, if the conditions take all values. -/
theorem exists_add_sum_smul_eq {W L F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : W →L[ℝ] L} {Λ : W →L[ℝ] F} {n : ℕ} {z : Fin n → L}
    (h : ∀ η, ∃ w ∈ Λ.ker.map D.toLinearMap, ∃ a : Fin n → ℝ, w + ∑ i, a i • z i = η)
    (hΛ : Function.Surjective Λ) (η : L) (c : F) :
    ∃ (ξ : W) (a : Fin n → ℝ), D ξ + ∑ i, a i • z i = η ∧ Λ ξ = c := by
  obtain ⟨w₀, rfl⟩ := hΛ c
  obtain ⟨_, ⟨w, hw, rfl⟩, a, h⟩ := h (η - D w₀)
  refine ⟨w + w₀, a, ?_, ?_⟩
  · rw [map_add, add_right_comm]
    exact eq_sub_iff_add_eq.1 h
  · rw [map_add, show Λ w = 0 from hw, zero_add]

/-- A functional that annihilates the cut-offs of a field in an open set annihilates the field, if
the field vanishes almost everywhere off this set. -/
theorem toLp_eq_zero_of_cutOffs {α E F : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) {Ω : Set α} (hΩ : IsOpen Ω)
    (hΩ' : Ωᶜ.Nonempty) {g : α → E} (hgΩ : ∀ᵐ q ∂μ, q ∉ Ω → g q = 0)
    {l : Lp E p μ →L[ℝ] F} (hl : ∀ ρ : α → ℝ, Continuous ρ → tsupport ρ ⊆ Ω →
      ∀ hm : MemLp (fun q => ρ q • g q) p μ, l (hm.toLp _) = 0) (hg : MemLp g p μ) :
    l (hg.toLp g) = 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp1 := ENNReal.toReal_pos hp0 hp'
  -- cut-offs that grow to the open set
  let ρ (n : ℕ) (q : α) : ℝ := min 1 (max 0 (n * infDist q Ωᶜ - 1))
  have hρ (n : ℕ) : Continuous (ρ n) := by fun_prop
  have hρb (n : ℕ) (q : α) : 0 ≤ ρ n q ∧ ρ n q ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hρs (n : ℕ) : tsupport (ρ n) ⊆ Ω := by
    have h1 : tsupport (ρ n) ⊆ {q | 1 ≤ n * infDist q Ωᶜ} := by
      refine closure_minimal (fun q hq => ?_) (isClosed_le continuous_const (by fun_prop))
      by_contra h
      refine hq ?_
      have h2 : n * infDist q Ωᶜ < 1 := not_le.1 h
      simp [ρ, max_eq_left (sub_neg_of_lt h2).le]
    intro q hq
    by_contra h
    have h2 : (1 : ℝ) ≤ n * infDist q Ωᶜ := h1 hq
    rw [infDist_zero_of_mem h, mul_zero] at h2
    linarith
  have hρ1 (q : α) (hq : q ∈ Ω) : ∀ᶠ n in atTop, ρ n q = 1 := by
    have h1 : 0 < infDist q Ωᶜ := (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩ').1 fun h => h hq
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
      h1).eventually_ge_atTop 2] with n hn
    exact min_eq_left (le_max_of_le_right (by linarith))
  have hm (n : ℕ) : MemLp (fun q => ρ n q • g q) p μ :=
    hg.mono ((hρ n).aestronglyMeasurable.smul hg.1) (.of_forall fun q => by
      rw [norm_smul, Real.norm_of_nonneg (hρb n q).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hρb n q).2)
  have hlim : Tendsto (fun n => (hm n).toLp _) atTop (𝓝 (hg.toLp g)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp']
    have h1 := tendsto_lintegral_of_dominated_convergence' (μ := μ) (f := fun _ => (0 : ℝ≥0∞))
      (F := fun n q => ‖((fun q => ρ n q • g q) - g) q‖ₑ ^ p.toReal) (fun q => ‖g q‖ₑ ^ p.toReal)
      (fun n => ((hm n).1.sub hg.1).enorm.pow_const _)
      (fun n => .of_forall fun q => ENNReal.rpow_le_rpow ?_ hp1.le)
      ((eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp').1 hg.2).ne
      (hgΩ.mono fun q hq => ?_)
    · rw [lintegral_zero] at h1
      simpa [one_div, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hp1)] using
        ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp h1
    · rw [Pi.sub_apply, show ρ n q • g q - g q = (ρ n q - 1) • g q by rw [sub_smul, one_smul],
        ← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ?_))
      constructor <;> linarith [(hρb n q).1, (hρb n q).2]
    · by_cases h : q ∈ Ω
      · refine tendsto_nhds_of_eventually_eq ((hρ1 q h).mono fun n hn => ?_)
        simp [hn, hp1]
      · simp [hq h, hp1]
  exact tendsto_nhds_unique ((l.continuous.tendsto _).comp hlim)
    (tendsto_const_nhds.congr fun n => (hl _ (hρ n) (hρs n) (hm n)).symm)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] in
/-- The linearised operator does not enlarge the support of a section. -/
theorem tsupport_chartRep_operator_subset (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (w ζ : ℝ × ℝ → Fin d → ℂ) :
    tsupport ((Transverse.chartRep Φ J w).operator J ζ) ⊆ tsupport ζ := by
  refine fun q hq => by_contra fun h => notMem_tsupport_iff_eventuallyEq.2 ?_ hq
  filter_upwards [eventually_eventually_nhds.2 (notMem_tsupport_iff_eventuallyEq.1 h)] with y hy
  have hy : ζ =ᶠ[𝓝 y] 0 := hy
  by_cases hys : y ∈ strip
  · have h' : fderivWithin ℝ ζ strip y = 0 :=
      (Filter.EventuallyEq.fderivWithin_eq (hy.filter_mono nhdsWithin_le_nhds)
        hy.self_of_nhds).trans (fderivWithin_const_apply 0)
    rw [Transverse.operator_chartRep _ _ _ _ hys, h', show ζ y = 0 from hy.self_of_nhds]
    simp
  · simp only [StripRep.operator, if_neg hys, Pi.zero_apply]

/-- A map with compact support in the open strip is a section, and a linear operator of first order
with bounded coefficients takes this section to its value at the map. -/
theorem exists_section_linOperator_eq (hp' : p ≠ ⊤) {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
    (hA : ContinuousOn A strip) (hB : ContinuousOn B strip)
    (hb : ∃ C, ∀ q ∈ strip, ‖A q‖ ≤ C ∧ ‖B q‖ ≤ C) {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (hts : tsupport f ⊆ openStrip)
    (hm : MemLp (fun q => fderiv ℝ f q (1, 0) + A q (fderiv ℝ f q (0, 1)) + B q (f q)) p
      (volume.restrict strip)) :
    ∃ η : StripSections d p, CR.rep η = f ∧ TR.linOperator A B η = hm.toLp _ := by
  obtain ⟨η, hη⟩ := TR.exists_testSection (p := p) hp' hf hc hts
  refine ⟨η, funext fun q => ?_, Lp.ext ?_⟩
  · by_cases hq : q ∈ strip
    · exact CR.rep_eqOn _ hf.continuous.continuousOn (hη.mono fun y hy => congrArg Prod.fst hy) hq
    · rw [CR.rep_of_notMem _ hq]
      exact (image_eq_zero_of_notMem_tsupport fun h => hq (TR.openStrip_subset_strip (hts h))).symm
  · filter_upwards [TR.linOperator_ae_eq hA hB hb η, hη, hm.coeFn_toLp] with q h1 h2 h3
    exact (h1.trans (by rw [h2])).trans h3.symm

/-- **Vertical velocities under conditions.**  Let the linearised equation at a disc cover an
equation with dense range, with the vectors in `V` as kernels.  Velocities with values in `V` that
take every such value at the injective points of an open part of `Ω` complete the range of the
linearised equation together with the conditions `Λ`, which see only the complement of `Ω`. -/
theorem IsStraightPair.exists_constrained_directions (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ J x y u) (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V' W ρ R)
    {ξ : StripSections d p} (hsec : IsSectionOf Φ ρ ξ u) {m : ℕ} {V : X → Set (Fin d → ℂ)}
    {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)} {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hQE : IsFibred p ((Transverse.chartRep Φ J (CR.rep ξ)).operator J) Q E)
    (hQV : ∀ q ∈ strip, ∀ v, Q q v = 0 ↔ fibreDeriv Φ (q, CR.rep ξ q) v ∈ V (stripForm u q))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : StripSections d p →L[ℝ] F} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hΩs : Ω ⊆ openStrip)
    (hΛ : ∀ η : StripSections d p, (∀ q ∉ Ω, CR.rep η q = 0) → Λ η = 0)
    (hloc : ∀ c, ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ openStrip ∧
      (∀ q ∈ strip, fibreDeriv Φ (q, CR.rep ξ q) (ζ q) ∈ V (stripForm u q)) ∧
      (∀ᵐ q ∂volume.restrict strip, q ∉ Ω →
        (Transverse.chartRep Φ J (CR.rep ξ)).operator J ζ q = 0) ∧
      ∀ η : StripSections d p, CR.rep η = ζ → Λ η = c)
    {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (hinj : ∀ z ∈ U, stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
      ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w ∈ V (stripForm u z), ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        ContinuousAt (coefficients Z₀ (stripForm u z)) q) ∧ (∀ s q v, flatPath Z₀ s q v ∈ V q) ∧
      flatPath Z₀ z.1 (stripForm u z) (flatDeriv (stripForm u) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm u z) f Z₀ (vel y J)) :
    ∃ (n : ℕ) (Y' : Fin n → Y) (hm : ∀ i, MemLp
        (velocityTerm Φ (vel (Y' i) J) (stripForm u) (CR.rep ξ)) p (volume.restrict strip)),
      ∀ η c, ∃ (ξ' : StripSections d p) (a : Fin n → ℝ),
        linearisation Φ J ξ ξ' + ∑ i, a i • (hm i).toLp _ = η ∧ Λ ξ' = c := by
  have hs : IsOpenStripSolution J (stripForm u) x y :=
    IsOpenStripSolution.of_isHolomorphicDisk hJ.1 hu.isWhitneyDisk hu.isHolomorphicDisk
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := TR.contDiffOn_rep hΦ hsec hs.smooth
  have hV' : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V' := fun q hq =>
    hΦ.rep_mem_source hsec (TR.openStrip_subset_strip hq)
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (TR.openStrip_subset_strip hq)).symm
  have hinv : ∀ q ∈ openStrip, (fibreDeriv Φ (q, CR.rep ξ q)).IsInvertible := fun q hq =>
    hΦ.isInvertible _ (hV' q hq)
  have hfr := hfred x y u hu Φ Ψ V' W ρ R hΦ ξ hsec
  obtain ⟨hr, hlin⟩ := hT.linearisation_eq hJ hp hp' hu hΦ hsec
  set r := Transverse.chartRep Φ J (CR.rep ξ)
  obtain ⟨hA, hB⟩ := Orientation.hasUniformDerivBounds_coefficients hr hJ.1
  have hsub := TR.openStrip_subset_strip
  have hAc := (hA.1 ()).continuousOn
  have hBc := (hB.1 ()).continuousOn
  have hb : ∃ C, ∀ q ∈ strip, ‖lead r J q‖ ≤ C ∧ ‖r.potential q‖ ≤ C := by
    obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
    obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
    exact ⟨max CA CB, fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _),
      (hCB () q hq).trans (le_max_right _ _)⟩⟩
  have hD : ∀ ζ ∈ stripSections d, ∀ q ∈ openStrip, r.operator J ζ q =
      fderiv ℝ ζ q (1, 0) + lead r J q (fderiv ℝ ζ q (0, 1)) + r.potential q (ζ q) :=
    fun ζ _ q hq => by
      rw [Orientation.operator_eq_fieldOperator,
        Orientation.fieldOperator_apply _ _ _ (hsub hq),
        fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq) hsub)]
  have ha := ((hA.1 ()).mono hsub).of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have ha2 : ∀ q ∈ openStrip, ∀ v, lead r J q (lead r J q v) = -v := fun q hq v =>
    Orientation.lead_lead hr hJ.1 (hsub hq) v
  -- the operator at decaying sections
  have hemb : ∀ ζ (hζ : ζ ∈ stripSections d),
      ∃ hm : MemLp (r.operator J ζ) p (volume.restrict strip),
        linearisation Φ J ξ (Orientation.sectionEmb hp' ⟨ζ, hζ⟩) = hm.toLp _ := fun ζ hζ => by
    have hmem := Orientation.fieldOperator_mem_targets hA hB ⟨ζ, hζ⟩
    rw [← Orientation.operator_eq_fieldOperator] at hmem
    refine ⟨Orientation.memLp_of_mem_stripTargets hp' hmem, ?_⟩
    rw [hlin]
    exact Orientation.linOperator_sectionEmb hp' hAc hBc hb ⟨ζ, hζ⟩ ⟨_, hmem⟩
      fun q hq => (hD ζ hζ q hq).symm
  obtain ⟨hR, hfin⟩ := isClosed_map_ker hfr Λ
  obtain ⟨n, Y', hm, hspan⟩ := exists_spanning_velocities hs
    (fun q hq => hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV' q hq))) hinv huq
    hξ.continuousOn (hUΩ.trans hΩs) hinj (fun y => vel y J) (P := fun q => {v | Q q v = 0})
    (fun z hz v hv => by
      have hzs := hΩs (hUΩ hz)
      obtain ⟨Z₀, hc, hver, hw, hcut⟩ := hvel z hz _ ((hQV z (hsub hzs) v).1 hv)
      refine ⟨Z₀, hc, ?_, fun q hq => (hQV q (hsub hq) _).2 ?_, hcut⟩
      · rw [velocityTerm, hw]
        exact (hinv z hzs).inverse_apply_self v
      · exact ((hinv q hq).self_apply_inverse _).symm ▸ hver _ _ _)
    hR hfin fun l hl hpert => by
      have hl : ∀ η : StripSections d p, Λ η = 0 → l (linearisation Φ J ξ η) = 0 :=
        fun η hη => hl _ ⟨η, hη, rfl⟩
      have htest : ∀ f : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
          tsupport f ⊆ openStrip → ∀ hm : MemLp (fun q => fderiv ℝ f q (1, 0) +
            lead r J q (fderiv ℝ f q (0, 1)) + r.potential q (f q)) p (volume.restrict strip),
          ∃ η : StripSections d p, CR.rep η = f ∧ linearisation Φ J ξ η = hm.toLp _ :=
        fun f hf hc hts hm => hlin ▸ exists_section_linOperator_eq hp' hAc hBc hb hf hc hts hm
      have hzero : ∀ η, l (linearisation Φ J ξ η) = 0 := fun η => by
        obtain ⟨ζ, hζs, hζc, hζt, hζV, hζ0, hζΛ⟩ := hloc (Λ η)
        have hζ := mem_stripSections_of_tsupport hζs hζc hζt
        have h1 := hζΛ _ (Orientation.rep_sectionEmb hp' ⟨ζ, hζ⟩)
        have h2 := hl (η - Orientation.sectionEmb hp' ⟨ζ, hζ⟩) (by rw [map_sub, h1, sub_self])
        rw [map_sub, map_sub, sub_eq_zero] at h2
        rw [h2]
        obtain ⟨hm, h3⟩ := hemb ζ hζ
        rw [h3]
        have hts := tsupport_chartRep_operator_subset Φ J (CR.rep ξ) ζ
        have hmem := Orientation.fieldOperator_mem_targets hA hB ⟨ζ, hζ⟩
        rw [← Orientation.operator_eq_fieldOperator] at hmem
        have hgc : Continuous (r.operator J ζ) := continuous_iff_continuousAt.2 fun q => by
          by_cases hq : q ∈ tsupport ζ
          · exact hmem.2.1.continuousOn.continuousAt
              (mem_of_superset (isOpen_openStrip.mem_nhds (hζt hq)) hsub)
          · exact continuousAt_const.congr
              (notMem_tsupport_iff_eventuallyEq.1 fun h => hq (hts h)).symm
        have hver := hQE.proj_operator ζ hζ fun q hq => (hQV q hq _).2 (hζV q hq)
        refine toLp_eq_zero_of_cutOffs hp' hΩ ⟨0, fun h => lt_irrefl _ (hΩs h).1.1⟩ hζ0
          (fun χ hχ hχs hm => ?_) hm
        refine hQE.eq_zero_on_vertical hp.le hp' hΩ hconn hΩs ha ha2 (hBc.mono hsub) hD
          (fun f hf hc hts hm => ?_) ⟨U, hU, hUne, hUΩ, hpert⟩ (hχ.smul hgc)
          (hζc.mono' (subset_closure.trans hts)).smul_left
          ((tsupport_smul_subset_left _ _).trans hχs)
          (fun q hq => by rw [Pi.smul_apply', map_smul, hver q hq, smul_zero]) hm
        obtain ⟨η, h4, h5⟩ := htest f hf hc (hts.trans hΩs) hm
        rw [← h5]
        exact hl η (hΛ η fun q hq => h4 ▸ image_eq_zero_of_notMem_tsupport fun h => hq (hts h))
      refine hQE.eq_zero_of_cokernel hp.le hp' ha ha2 (hBc.mono hsub) hD
        (fun f hf hc hts hm => ?_) (fun ζ hζ => ?_) ⟨U, hU, hUne, hUΩ.trans hΩs, hpert⟩
      · obtain ⟨η, -, hη⟩ := htest f hf hc hts hm
        exact hη ▸ hzero η
      · obtain ⟨hm, h⟩ := hemb ζ hζ
        exact ⟨hm, h ▸ hzero _⟩
  refine ⟨n, Y', hm, exists_add_sum_smul_eq hspan fun c => ?_⟩
  obtain ⟨ζ, hζs, hζc, hζt, -, -, hζΛ⟩ := hloc c
  exact ⟨_, hζΛ _ (Orientation.rep_sectionEmb hp' ⟨ζ, mem_stripSections_of_tsupport hζs hζc hζt⟩)⟩

end SeidelSmith
