/-
Discs with a pole of small residue come from solutions of the equation with a parameter.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.NearHit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleSequences
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleSign

/-!
# Discs with a pole as solutions

Holomorphic discs with one pole that converge off a point, to a regular disc that crosses the
exceptional set of a blow-down there, come from solutions of the equation with a parameter that
converge to the section of this disc.

## Main results

* `SeidelSmith.BlowDown.IsHitChart.stripMap_eq_zero`: the equation with a parameter.
* `SeidelSmith.BlowDown.IsHitChart.tendsto_solutions`: convergence in norm.
* `SeidelSmith.BlowDown.IsHitChart.exists_solutions`: the solutions.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

/-- The coefficients of an equation of the strip at one parameter. -/
theorem isStripCoeff_frozen {d : ℕ} {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P}
    {b : TR.ZeroCoeff d P} (h : TR.IsStripCoeff U ρ R a b) {c : P} (hc : c ∈ U) :
    TR.IsStripCoeff (univ : Set P') ρ R (fun q z => a q (c, z.2)) fun q z => b q (c, z.2) where
  isOpen := isOpen_univ
  radius_pos := h.radius_pos
  contDiffOn_lead := h.contDiffOn_lead.comp (contDiff_fst.prodMk
    (contDiff_const.prodMk contDiff_snd.snd)).contDiffOn fun _ hq => ⟨hq.1, hc, hq.2.2⟩
  contDiffOn_zero := h.contDiffOn_zero.comp (contDiff_fst.prodMk
    (contDiff_const.prodMk contDiff_snd.snd)).contDiffOn fun _ hq => ⟨hq.1, hc, hq.2.2⟩
  static_pos s hs t ht z hz := h.static_pos s hs t ht (c, z.2) ⟨hc, hz.2⟩
  static_neg s hs t ht z hz := h.static_neg s hs t ht (c, z.2) ⟨hc, hz.2⟩
  end_zero q hq ht _ _ := h.end_zero q hq ht c hc
  sq_lead q hq z hz := h.sq_lead q hq (c, z.2) ⟨hc, hz.2⟩
  totallyReal q hq hs z hz := h.totallyReal q hq hs (c, z.2) ⟨hc, hz.2⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A change in a disc in the interior of the strip keeps the behaviour at the boundary. -/
theorem smooth_of_change {u w : C(closedBall (0 : ℂ) 1, X)} {x y : X}
    (hu : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hout : ∀ q ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c q →
      stripForm w q = stripForm u q)
    (hin : ∀ q, StripRep.distFrom c q < 3 * r →
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm w) q) :
    IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y := by
  refine ⟨StripDisc.isSmoothUpToBoundary_of_stripForm fun q hq => ?_,
    convergesExponentially_congr hu.2.1 (T := |c.2| + 2 * r) fun q hq => ?_,
    convergesExponentially_congr hu.2.2 (T := |c.2| + 2 * r) fun q hq => ?_⟩
  · rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h | h
    · exact (hin q h).contMDiffWithinAt
    · refine (TR.contMDiffOn_stripForm_of_smooth hu.1 q hq).congr_of_eventuallyEq ?_
        (hout q hq (by linarith))
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt (continuous_distFrom c).continuousAt
          (show 2 * r < StripRep.distFrom c q by linarith))] with q' h1 h2 using hout q' h1 h2.le
  · refine hout _ ⟨hq.1, mem_univ _⟩ ?_
    have h1 := abs_sub_le_distFrom c (q.1, -q.2)
    have h2 := abs_sub_abs_le_abs_sub (-q.2) c.2
    have h3 : |c.2| + 2 * r ≤ q.2 := hq.2
    rw [abs_neg] at h2
    linarith [le_abs_self q.2]
  · refine hout _ ⟨hq.1, mem_univ _⟩ ?_
    have h1 := abs_sub_le_distFrom c q
    have h2 := abs_sub_abs_le_abs_sub q.2 c.2
    have h3 : |c.2| + 2 * r ≤ q.2 := hq.2
    linarith [le_abs_self q.2]

namespace BlowDown.IsHitChart

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F} {Θ : OpenPartialHomeomorph X F}
  {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The equation with a parameter** holds for the section of a disc whose change by a pole is
holomorphic. -/
theorem stripMap_eq_zero (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    {u w : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hw : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w) {s : ℂ}
    (hs : B.IsPoleChange Θ c r (poleCut c r) s (stripForm w) (stripForm u)) {a : ℝ × ℝ}
    (ha : ∀ q, StripRep.distFrom c q ≤ 3 * r → B.fst (B.toFun (stripForm u q)) = 0 → q = a)
    {ζ : StripSections d p} (hζ : IsSectionOf Φ ρ ζ w) :
    TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (s, ζ) = 0 := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  have hsv := TR.contMDiffOn_stripForm_of_smooth hw
  have hball : ∀ q, CR.rep ζ q ∈ ball (0 : Fin d → ℂ) ρ := hζ.mem_ball
  -- the section is smooth
  have hsm : ContDiffOn ℝ ∞ (CR.rep ζ) openStrip := by
    have h1 : ContDiffOn ℝ ∞ (fun q => Ψ (q, stripForm w q)) HeegaardFloer.strip :=
      contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsv)
        fun q hq => (hζ.eq_inverse h.toIsDiscChart hq).1)
    exact (h1.mono TR.openStrip_subset_strip).congr fun q hq =>
      (hζ.eq_inverse h.toIsDiscChart (TR.openStrip_subset_strip hq)).2.symm
  have hd : ∀ q ∈ openStrip, ContDiffAt ℝ ∞ (CR.rep ζ) q := fun q hq =>
    hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)
  have hval : ∀ q ∈ HeegaardFloer.strip, stripForm w q = Φ (q, CR.rep ζ q) := hζ.2
  set G : ℝ × ℝ → Fin d → ℂ := fun q => fderiv ℝ (CR.rep ζ) q (1, 0) +
    TR.chartLead Φ (fun _ : ℂ => J) q (s, CR.rep ζ q) (fderiv ℝ (CR.rep ζ) q (0, 1)) +
      B.poleZero Φ c r q (s, CR.rep ζ q) with hG
  have hGc : ∀ q ∈ openStrip, ContinuousAt G q := fun q hq => by
    have h1 : ∀ v, ContinuousAt (fun q => fderiv ℝ (CR.rep ζ) q v) q := fun v =>
      ((hd q hq).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    have h2 : ContinuousAt (fun q : ℝ × ℝ => (q, (s, CR.rep ζ q))) q :=
      continuousAt_id.prodMk (continuousAt_const.prodMk (hd q hq).continuousAt)
    have h3 : HeegaardFloer.strip ×ˢ (univ : Set ℂ) ×ˢ ball (0 : Fin d → ℂ) ρ ∈
        𝓝 (q, (s, CR.rep ζ q)) := prod_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq)
      TR.openStrip_subset_strip) (prod_mem_nhds univ_mem (isOpen_ball.mem_nhds (hball q)))
    exact ((h1 _).add ((ContinuousAt.comp (f := fun q : ℝ × ℝ => (q, (s, CR.rep ζ q)))
      (hab.contDiffOn_lead.continuousOn.continuousAt h3) h2).clm_apply (h1 _))).add
        (ContinuousAt.comp (f := fun q : ℝ × ℝ => (q, (s, CR.rep ζ q)))
          (hab.contDiffOn_zero.continuousOn.continuousAt h3) h2)
  -- off the pole
  have hoff : ∀ q ∈ openStrip, q ≠ a → G q = 0 := fun q hq hqa => by
    rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with hqr | hqr
    · have hus := hs.mem_source q hqr.le
      have hfst : B.fst (B.toFun (stripForm u q)) ≠ 0 := fun h0 => hqa (ha q hqr.le h0)
      have h1 := (B.toFun_equation ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
        (isOpen_openStrip.mem_nhds hq) |>.mdifferentiableAt (by simp)) (h.mem_times q hqr.le)
          hus).2
      have h2 : (fun q => B.toFun (stripForm u q)) =ᶠ[𝓝 q]
          fun q => B.toFun (Φ (q, CR.rep ζ q)) + (poleCut c r q * s) • B.vector := by
        filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const hqr,
          isOpen_openStrip.mem_nhds hq] with q' h3 h4
        rw [hs.toFun_eq q' h3.le, hval q' (TR.openStrip_subset_strip h4)]
      rw [h2.fderiv_eq, (h.toFun_equation ((hd q hq).differentiableAt (by simp)) hqr.le
        (hball q) s).2, GLUB.flat_equation_of_isHolomorphicDisk hJ.1.1 hu hq.1, map_zero] at h1
      have h3 : B.fst (B.toFun (Φ (q, CR.rep ζ q))) ≠ 0 := by
        rw [hs.toFun_eq q hqr.le, map_add, map_smul, B.fst_vector, smul_zero, add_zero,
          hval q (TR.openStrip_subset_strip hq)] at hfst
        exact hfst
      rw [h.fibreForm_eq hqr.le (hball q)] at h1
      have h4 := h.mem_source hqr.le (hball q)
      have h5 := (B.bijective_derivAt h4.2 (.inl h3)).1.comp (h.isInvertible _ h4.1).bijective.1
      exact (injective_iff_map_eq_zero ((B.form _).comp (GLUB.fibreDeriv Φ _))).1 h5 _ h1
    · have hV := h.subset_source (show (q, CR.rep ζ q) ∈ HeegaardFloer.strip ×ˢ ball 0 ρ from
        ⟨TR.openStrip_subset_strip hq, hball q⟩)
      have h2r : 2 * r < StripRep.distFrom c q := by linarith [h.pos]
      have h1 : stripForm u =ᶠ[𝓝 q] fun q => Φ (q, CR.rep ζ q) := by
        filter_upwards [isOpen_openStrip.mem_nhds hq, continuousAt_const.eventually_lt
          (continuous_distFrom c).continuousAt h2r] with q' h3 h4
        exact (hs.eq_outside q' (TR.openStrip_subset_strip h3) h4.le).trans
          (hval q' (TR.openStrip_subset_strip h3))
      have h2 := GLUB.flat_equation_of_isHolomorphicDisk hJ.1.1 hu hq.1
      simp only [GLUB.flatDeriv] at h2
      rw [h1.mfderiv_eq, h1.eq_of_nhds] at h2
      have h3 := (GLUB.equation_iff_chart_equation (J := J)
        ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp))
        ((hd q hq).differentiableAt (by simp)) (h.isInvertible _ hV)).1 h2
      rw [hG]
      simp only [poleZero, poleField_eq_zero h.pos (.inr h2r), add_zero]
      exact h3
  refine TR.stripMap_eq_zero_of_equation (hsm.of_le (by simp)) fun q hq => ?_
  have hqo : q ∈ openStrip := ⟨hq, mem_univ _⟩
  by_cases hqa : q = a
  · have h1 : Tendsto G (𝓝[≠] q) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isOpen_openStrip.mem_nhds hqo)] with q' h2 h3
      exact (hoff q' h3 fun h4 => h2 (h4.trans hqa.symm)).symm)
    exact tendsto_nhds_unique ((hGc q hqo).tendsto.mono_left nhdsWithin_le_nhds) h1
  · exact hoff q hqo hqa

/-- **Convergence in norm.**  Solutions for small parameters that converge uniformly to a regular
solution converge in the norm. -/
theorem tendsto_solutions (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) {ξ : StripSections d p}
    (hξ : ∃ r' < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r') (hs : Function.Surjective (linearisation Φ J ξ))
    [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
    (h0 : Continuation.equation (p := p) Φ (fun _ => J) ξ = 0) {ι : Type*} {l : Filter ι}
    {t : ι → ℂ} (ht : Tendsto t l (𝓝 0)) {η : ι → StripSections d p}
    (hsup : ∀ m > 0, ∀ᶠ i in l, ∀ q ∈ HeegaardFloer.strip, ‖CR.rep (η i) q - CR.rep ξ q‖ ≤ m)
    (hη : ∀ᶠ i in l, TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (t i, η i) = 0) :
    Tendsto η l (𝓝 ξ) := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  obtain ⟨r', hr', hle⟩ := hξ
  have hr0 : 0 ≤ r' := (norm_nonneg _).trans (hle 0)
  have hzero : (fun (q : ℝ × ℝ) (z : EuclideanSpace ℝ (Fin 0) × (Fin d → ℂ)) =>
      B.poleZero Φ c r q (0, z.2)) = TR.chartZero Φ fun _ => J := by
    funext q z
    simp [poleZero, poleField, TR.chartZero]
  have h1 : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R'
      (TR.chartLead Φ fun _ => J) (TR.chartZero Φ fun _ => J) :=
    hzero ▸ isStripCoeff_frozen hab (mem_univ 0)
  have hd := (GLUA.hasFDerivAt_stripMap_slice hp hp' h1 (ξ := ξ) ⟨mem_univ _, r', hr', hle⟩).fderiv
  have hfin : FiniteDimensional ℝ (fderiv ℝ (fun η : StripSections d p =>
      TR.stripMap (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, η)) ξ).ker := by
    rwa [hd]
  have hsmall : ∀ ε > 0, ∀ᶠ i in l, ∀ q, ‖B.poleField Φ c r (t i) q‖ ≤ ε := fun ε hε => by
    have h2 := (isCompact_distFrom_le c (2 * r)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℂ)) (P := fun t q => ‖B.poleField Φ c r t q‖ < ε) fun q _ => by
        refine h.contDiff_poleField.continuous.norm.continuousAt.eventually_lt
          continuousAt_const ?_
        simpa [poleField] using hε
    filter_upwards [ht.eventually h2] with i hi q
    rcases le_or_gt (StripRep.distFrom c q) (2 * r) with hq | hq
    · exact (hi q hq).le
    · rw [poleField_eq_zero h.pos (.inr hq), norm_zero]
      exact hε.le
  refine TR.tendsto_section_of_stripMap_eq_zero (c := (0 : EuclideanSpace ℝ (Fin 0))) hp hp' h1
    (an := fun _ => TR.chartLead Φ fun _ => J) (bn := fun i q z => B.poleZero Φ c r q (t i, z.2))
    (fun i => isStripCoeff_frozen hab (mem_univ (t i))) (mem_univ _) (r := (r' + ρ) / 2)
    (by linarith) (r₀ := (ρ - r') / 2) (by linarith) (fun q _ => by linarith [hle q]) h0 ?_
    (fun ε hε => ?_) hsup hη
  · rw [hd, hs.range_eq]
    exact isClosed_univ
  · filter_upwards [hsmall ε hε] with i hi q _ v _
    refine ⟨by simp [hε.le], ?_, ?_⟩
    · simpa [poleZero, TR.chartZero] using hi q
    · have h3 : (fun v => B.poleZero Φ c r q (t i, v)) = fun v => TR.chartZero Φ
          (fun _ : EuclideanSpace ℝ (Fin 0) => J) q (0, v) + B.poleField Φ c r (t i) q := rfl
      rw [h3, fderiv_add_const, sub_self, norm_zero]
      exact hε.le

/-- **The solutions of discs with small poles.**  Discs with a pole that converge off the crossing
of a regular disc come from solutions of the equation with a parameter that converge to its
section. -/
theorem exists_solutions (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : IsDiscBetween Tα Tβ J x y v) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v)
    (hs : Function.Surjective (linearisation Φ J ξ)) [FiniteDimensional ℝ (linearisation Φ J ξ).ker]
    (hzero : ∀ q, StripRep.distFrom c q ≤ 3 * r → (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c))
    (hd : deriv (B.fst ∘ planeForm B.toFun (stripForm v)) (Complex.equivRealProdCLM.symm c) ≠ 0)
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hu : ∀ n, IsDiscBetween Tα Tβ J x y (u n)) {t : ℝ × I}
    (hlim : TendstoOff u v (StripPath.stripPoint t)) (hc : ((t.2 : ℝ), t.1) = c)
    (hO : IsOpen O) (hus : ∀ᶠ n in atTop,
      (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm (u n) q ∈ B.source) ∧
      ∃ q, StripRep.distFrom c q ≤ 3 * r ∧ stripForm (u n) q ∈ O ∧
        ContinuousAt f (stripForm (u n) q) ∧ f (stripForm (u n) q) = 0) :
    ∃ a : ℕ → ℂ × StripSections d p, Tendsto a atTop (𝓝 (0, ξ)) ∧ ∀ᶠ n in atTop,
      TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (a n) = 0 ∧
      B.IsPoleChange Θ c r (poleCut c r) (a n).1 (fun q => Φ (q, CR.rep (a n).2 q))
        (stripForm (u n)) := by
  have hsec : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q = Φ (q, CR.rep ξ q) := fun q hq =>
    hξ.2 q (TR.openStrip_subset_strip (h.mem_openStrip hq))
  obtain ⟨s, w, hs0, hwv, hw⟩ := h.isChart.exists_removal_of_tendstoOff hJ.1 hv hu hlim hc h.pos
    h.interior h.mem_times (fun q hq => hsec q hq ▸ h.mem_chart q hq _ (hξ.mem_ball q)) hzero hd hO
      hus
  have hsmooth : ∀ᶠ n in atTop, IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) (w n) ∧
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) (w n) x y := by
    filter_upwards [hw] with n hn
    exact smooth_of_change (hT.smooth_of_isDiscBetween hJ (hu n)) h.pos
      (fun q hq hq' => (hn.2.2.1.eq_outside q hq hq').symm) hn.2.1
  have hex : ∀ᶠ n in atTop, ∃ ζ : StripSections d p, IsSectionOf Φ ρ ζ (w n) := by
    filter_upwards [hw, hsmooth, hwv.eventually (TR.eventually_exists_section h.toIsDiscChart hp hp'
      hv.isWhitneyDisk hξ)] with n h1 h2 h3
    exact (h3 h1.1 h2.1 h2.2).imp fun _ h => h.1
  obtain ⟨ζ, hζ⟩ := hex.choice
  have heq : ∀ᶠ n in atTop,
      TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (s n, ζ n) = 0 := by
    filter_upwards [hw, hsmooth, hζ] with n h1 h2 h3
    obtain ⟨a, ha⟩ := h1.2.2.2
    exact h.stripMap_eq_zero hT hJ (hu n).isHolomorphicDisk h2.1 h1.2.2.1 ha h3
  refine ⟨fun n => (s n, ζ n), hs0.prodMk_nhds (h.tendsto_solutions hp hp' hT hJ hξ.1 hs ?_ hs0
    (fun m hm => ?_) heq), ?_⟩
  · exact TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
      h.toIsDiscChart hJ.1.1 hv.isHolomorphicDisk hξ
  · filter_upwards [hζ, hwv.eventually (TR.eventually_norm_repBounded_sub_le h.toIsDiscChart hp hp'
      hv.isWhitneyDisk hξ hm)] with n h1 h2 q hq
    refine le_trans ?_ (h2 _ h1)
    simpa only [BoundedContinuousFunction.sub_apply, TR.repBounded_apply] using
      (TR.repBounded hp hp' (ζ n) - TR.repBounded hp hp' ξ).norm_coe_le_norm ⟨q, hq⟩
  · filter_upwards [hw, hζ, heq] with n h1 h2 h3
    exact ⟨h3, h1.2.2.1.congr (fun q hq => (h2.2 q hq).symm) fun _ _ => rfl⟩

end BlowDown.IsHitChart

end SeidelSmith
