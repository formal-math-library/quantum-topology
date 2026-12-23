/-
Discs with a pole from solutions of the equation with a parameter.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleEquation

/-!
# Discs with a pole from solutions

A section of a chart family at a hit that solves the equation with a small parameter `t ≠ 0` becomes
a holomorphic disc with a pole when `t` is added to the second coordinate of the blow-down near the
hit.

## Main results

* `SeidelSmith.exists_whitneyDisk_of_change`: a Whitney disk can be changed in a disc of the strip.
* `SeidelSmith.BlowDown.IsHitChart.exists_isPoleChange`: the disc with a pole.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)

noncomputable section

namespace SeidelSmith

/-- **Change in a disc.**  A Whitney disk can be changed in a disc in the interior of the strip. -/
theorem exists_whitneyDisk_of_change {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsWhitneyDisk Tα Tβ x y w) {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hint : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1) {g : ℝ × ℝ → X}
    (hg : ∀ q, StripRep.distFrom c q < 3 * r → ContinuousAt g q)
    (heq : ∀ q, 2 * r ≤ StripRep.distFrom c q → StripRep.distFrom c q < 3 * r →
      g q = stripForm w q) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u ∧
      (∀ q ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c q → stripForm u q = stripForm w q) ∧
      ∀ q, StripRep.distFrom c q < 3 * r → stripForm u q = g q := by
  classical
  set f : ℝ × ℝ → X := fun q => if StripRep.distFrom c q < 3 * r then g q else stripForm w q with hf
  have hout : ∀ q, 2 * r ≤ StripRep.distFrom c q → f q = stripForm w q := fun q hq => by
    by_cases h : StripRep.distFrom c q < 3 * r
    · rw [hf]
      simp only [if_pos h, heq q hq h]
    · rw [hf]
      simp only [if_neg h]
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq => by
    rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h | h
    · refine ((hg q h).congr ?_).continuousWithinAt
      filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const h]
        with q' hq'
      rw [hf]
      simp only [if_pos hq']
    · refine (StripDisc.continuousOn_stripForm w q hq).congr_of_eventuallyEq ?_
        (hout q (by linarith))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_const.eventually_lt
        (continuous_distFrom c).continuousAt (show 2 * r < StripRep.distFrom c q by linarith))]
        with q' hq' using hout q' hq'.le
  have hfar : ∀ q : ℝ × ℝ, |c.2| + 2 * r ≤ |q.2| → f q = stripForm w q := fun q hq => by
    refine hout q ?_
    linarith [abs_sub_abs_le_abs_sub q.2 c.2, abs_sub_le_distFrom c q]
  have hedge : ∀ s t : ℝ, s = 0 ∨ s = 1 → f (s, t) = stripForm w (s, t) := fun s t hs => by
    refine hout _ ?_
    by_contra h
    have h1 := hint (s, t) (by push Not at h; linarith)
    rcases hs with rfl | rfl
    · exact lt_irrefl _ h1.1
    · exact lt_irrefl _ h1.2
  obtain ⟨u, hu, hform⟩ := GLUB.exists_whitneyDisk_of_strip hcont
    ((GLUB.tendsto_stripForm_atBot hw).congr' (by
      filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (-(|c.2| + 2 * r))))]
        with q hq using (hfar q ((le_neg_of_le_neg hq).trans (neg_le_abs _))).symm))
    ((GLUB.tendsto_stripForm_atTop hw).congr' (by
      filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop (|c.2| + 2 * r)))]
        with q hq using (hfar q (le_trans hq (le_abs_self _))).symm))
    (fun t => by
      rw [hedge 0 t (.inl rfl)]
      exact StripDisc.stripForm_mem_of_zero hw t)
    (fun t => by
      rw [hedge 1 t (.inr rfl)]
      exact StripDisc.stripForm_mem_of_one hw t) hx hy
  refine ⟨u, hu, fun q hq hq' => (hform q hq).trans (hout q hq'), fun q hq => ?_⟩
  rw [hform q ⟨Ioo_subset_Icc_self (hint q hq.le), mem_univ _⟩, hf]
  simp only [if_pos hq]

namespace BlowDown.IsHitChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- With a small number added to the second coordinate the values near the hit stay in the range of
the blow-down. -/
theorem eventually_mem_target (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) {ρ' : ℝ}
    (hρ : ρ' < ρ) : ∀ᶠ t : ℂ in 𝓝 0, ∀ q, StripRep.distFrom c q ≤ 3 * r →
      ∀ w : Fin d → ℂ, ‖w‖ ≤ ρ' →
        B.toFun (Φ (q, w)) + (poleCut c r q * t) • B.vector ∈ B.target := by
  have h1 := ((isCompact_distFrom_le c (3 * r)).prod
    (isCompact_closedBall (0 : Fin d → ℂ) ρ')).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℂ)) (P := fun t a => B.toFun (Φ a) + (poleCut c r a.1 * t) • B.vector ∈ B.target)
    fun a ha => by
      have ha' : a.2 ∈ ball (0 : Fin d → ℂ) ρ := closedBall_subset_ball hρ ha.2
      have hc : ContinuousAt (fun b : ℂ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
          B.toFun (Φ b.2) + (poleCut c r b.2.1 * b.1) • B.vector) (0, a) :=
        ((h.contDiffAt_toFun ha.1 ha').continuousAt.comp_of_eq continuousAt_snd rfl).add
          ((((Complex.continuous_ofReal.comp ((contDiff_poleCut c r).continuous.comp
            (continuous_fst.comp continuous_snd))).mul continuous_fst).smul
              continuous_const).continuousAt)
      refine hc.eventually_mem (B.isOpen_target.mem_nhds ?_)
      simpa using B.mapsTo (h.mem_source ha.1 ha').2
  filter_upwards [h1] with t ht q hq w hw using ht (q, w) ⟨hq, mem_closedBall_zero_iff.2 hw⟩

/-- With a number other than zero added the value is not in the centre of the blow-down. -/
theorem ne_zero_or (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) {q : ℝ × ℝ}
    (hq : StripRep.distFrom c q ≤ 3 * r) {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ) {t : ℂ}
    (ht : t ≠ 0) : B.fst (B.toFun (Φ (q, w)) + (poleCut c r q * t) • B.vector) ≠ 0 ∨
      B.snd (B.toFun (Φ (q, w)) + (poleCut c r q * t) • B.vector) ≠ 0 := by
  by_cases h0 : B.fst (B.toFun (Φ (q, w))) = 0
  · refine .inr ?_
    have hqr : StripRep.distFrom c q ≤ r := by
      by_contra hn
      exact h.fst_ne_zero q (not_le.1 hn).le hq w hw h0
    rw [map_add, map_smul, B.snd_vector, poleCut_eq_one h.pos hqr,
      B.snd_eq _ (h.isChart.subset (h.mem_chart q hq w hw)), h0]
    simpa using ht
  · refine .inl ?_
    rwa [map_add, map_smul, B.fst_vector, smul_zero, add_zero]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The disc with a pole** of a solution of the equation with a small parameter. -/
theorem exists_isPoleChange (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hp : 2 < p) (hp' : p ≠ ⊤) {t : ℂ} (ht : t ≠ 0) {ρ' : ℝ} (hρ : ρ' < ρ)
    (htarget : ∀ q, StripRep.distFrom c q ≤ 3 * r → ∀ w : Fin d → ℂ, ‖w‖ ≤ ρ' →
      B.toFun (Φ (q, w)) + (poleCut c r q * t) • B.vector ∈ B.target) {ξ : StripSections d p}
    (hξ : ∀ q, ‖CR.rep ξ q‖ ≤ ρ')
    (h0 : TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (t, ξ) = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsDiscBetween Tα Tβ J x y u ∧
      B.IsPoleChange Θ c r (poleCut c r) t (fun q => Φ (q, CR.rep ξ q)) (stripForm u) := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  obtain ⟨hsm, heq⟩ := TR.contDiffOn_rep_of_stripMap_eq_zero hp hp' hab (c := t) (ξ := ξ)
    ⟨mem_univ _, ρ', hρ, hξ⟩ h0
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hξ q).trans_lt hρ)
  obtain ⟨w, hw, hform⟩ := GLUB.exists_whitneyDisk_of_isBallSection h.toIsDiscChart hx hy
    (TR.isBallSection_rep hp hp' ⟨ρ', hρ, hξ⟩)
  set θ : ℝ × ℝ → F := fun q => B.toFun (Φ (q, CR.rep ξ q)) + (poleCut c r q * t) • B.vector with hθ
  have hdiff : ∀ q, StripRep.distFrom c q ≤ 3 * r → ContDiffAt ℝ ∞ (CR.rep ξ) q := fun q hq =>
    hsm.contDiffAt (isOpen_openStrip.mem_nhds (h.mem_openStrip hq))
  have hθs : ∀ q, StripRep.distFrom c q ≤ 3 * r → ContDiffAt ℝ ∞ θ q := fun q hq =>
    ((h.contDiffAt_toFun hq (hball q)).comp q (contDiffAt_id.prodMk (hdiff q hq))).add
      (((Complex.ofRealCLM.contDiff.comp (contDiff_poleCut c r)).contDiffAt.mul
        contDiffAt_const).smul contDiffAt_const)
  have hθt : ∀ q, StripRep.distFrom c q ≤ 3 * r → θ q ∈ B.target ∧
      (B.fst (θ q) ≠ 0 ∨ B.snd (θ q) ≠ 0) := fun q hq =>
    ⟨htarget q hq _ (hξ q), h.ne_zero_or hq (hball q) ht⟩
  have hinv : ∀ q, StripRep.distFrom c q ≤ 3 * r → ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => B.inverse (θ q)) q := fun q hq => by
    have hN : IsOpen {y ∈ B.target | B.fst y ≠ 0 ∨ B.snd y ≠ 0} := B.isOpen_target.inter
      ((isOpen_ne_fun B.fst.continuous continuous_const).union
        (isOpen_ne_fun B.snd.continuous continuous_const))
    exact (B.contMDiffOn_inverse.contMDiffAt (hN.mem_nhds (hθt q hq))).comp q (hθs q hq).contMDiffAt
  obtain ⟨u, hu, hout, hin⟩ := exists_whitneyDisk_of_change hx hy hw h.pos h.interior
    (g := fun q => B.inverse (θ q)) (fun q hq => (hinv q hq.le).continuousAt) fun q hq hq' => by
      have h1 : θ q = B.toFun (Φ (q, CR.rep ξ q)) := by
        simp only [hθ, poleCut_eq_zero h.pos hq, Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
      rw [h1, B.inverse_toFun _ (h.mem_source hq'.le (hball q)).2 (.inl (h.fst_ne_zero q
        (by linarith [h.pos]) hq'.le _ (hball q))),
        hform q (TR.openStrip_subset_strip (h.mem_openStrip hq'.le))]
  have hnear : ∀ q, StripRep.distFrom c q < 3 * r →
      stripForm u =ᶠ[𝓝 q] fun q => B.inverse (θ q) := fun q hq => by
    filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const hq]
      with q' hq' using hin q' hq'
  have hfar : ∀ q ∈ openStrip, 3 * r ≤ StripRep.distFrom c q →
      stripForm u =ᶠ[𝓝 q] fun q => Φ (q, CR.rep ξ q) := fun q hq hqr => by
    filter_upwards [isOpen_openStrip.mem_nhds hq, continuousAt_const.eventually_lt
      (continuous_distFrom c).continuousAt (show 2 * r < StripRep.distFrom c q by linarith [h.pos])]
      with q' hq' hqr' using (hout q' (TR.openStrip_subset_strip hq') hqr'.le).trans
        (hform q' (TR.openStrip_subset_strip hq'))
  have hsmooth : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) q :=
    fun q hq => by
      rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with hqr | hqr
      · exact (hinv q hqr.le).congr_of_eventuallyEq (hnear q hqr)
      · exact ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp q (g := Φ)
          (f := fun q => (q, CR.rep ξ q)) (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds
            (h.subset_source ⟨TR.openStrip_subset_strip hq, hball q⟩))) (contDiffAt_id.prodMk
              (hsm.contDiffAt (isOpen_openStrip.mem_nhds hq))).contMDiffAt) (hfar q hq hqr)
  have htoFun : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm u q ∈ B.source ∧
      B.toFun (stripForm u q) = θ q := fun q hq => by
    rcases hq.lt_or_eq with hq' | hq'
    · rw [hin q hq']
      exact B.inverse_mem _ (hθt q hq).1 (hθt q hq).2
    · have h2r : 2 * r ≤ StripRep.distFrom c q := by linarith [h.pos]
      have hqs := TR.openStrip_subset_strip (h.mem_openStrip hq)
      rw [(hout q hqs h2r).trans (hform q hqs)]
      refine ⟨(h.mem_source hq (hball q)).2, ?_⟩
      simp only [hθ, poleCut_eq_zero h.pos h2r, Complex.ofReal_zero, zero_mul, zero_smul, add_zero]
  have hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u :=
    GLUB.isHolomorphicDisk_of_flat_equation hJ.1.1
      (fun q hq => (hsmooth q hq).contMDiffWithinAt) fun q hq => by
        have hqo : q ∈ openStrip := ⟨hq, mem_univ _⟩
        rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with hqr | hqr
        · have h1 := (B.toFun_equation ((hsmooth q hqo).mdifferentiableAt (by simp))
            (h.mem_times q hqr.le) (htoFun q hqr.le).1).2
          have h2 : (fun q => B.toFun (stripForm u q)) =ᶠ[𝓝 q] θ := by
            filter_upwards [(continuous_distFrom c).continuousAt.eventually_lt continuousAt_const
              hqr] with q' hq' using (htoFun q' hq'.le).2
          rw [h2.fderiv_eq, (h.toFun_equation ((hdiff q hqr.le).differentiableAt (by simp)) hqr.le
            (hball q) t).2] at h1
          have hne := (hθt q hqr.le).2
          rw [← (htoFun q hqr.le).2] at hne
          exact (B.bijective_derivAt (htoFun q hqr.le).1 hne).1 ((h1.symm.trans
            ((congrArg _ (heq q hq)).trans (map_zero _))).trans (map_zero _).symm)
        · have hV := h.subset_source (show (q, CR.rep ξ q) ∈ HeegaardFloer.strip ×ˢ ball 0 ρ from
            ⟨TR.openStrip_subset_strip hqo, hball q⟩)
          have h1 := heq q hq
          rw [poleZero, poleField_eq_zero h.pos (.inr (by linarith [h.pos])), add_zero] at h1
          have h2 := (GLUB.equation_iff_chart_equation (J := J)
            ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV)).mdifferentiableAt (by simp))
            ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt (by simp))
            (h.isInvertible _ hV)).2 h1
          simp only [GLUB.flatDeriv] at h2 ⊢
          rw [(hfar q hqo hqr).mfderiv_eq, (hfar q hqo hqr).eq_of_nhds]
          exact h2
  exact ⟨u, ⟨hx, hy, hu, hhol⟩, {
    isChart := h.isChart
    radius_pos := h.pos
    interior := h.interior
    mem_times := h.mem_times
    contDiff := contDiff_poleCut c r
    eq_one := fun q => poleCut_eq_one h.pos
    eq_zero := fun q => poleCut_eq_zero h.pos
    eq_outside := fun q hq hq' => (hout q hq hq').trans (hform q hq)
    mem_chart := fun q hq => h.mem_chart q hq _ (hball q)
    mem_source := fun q hq => (htoFun q hq).1
    toFun_eq := fun q hq => (htoFun q hq).2
    fst_ne_zero := fun q hq hq' => h.fst_ne_zero q hq hq' _ (hball q)
    ne_zero := ht }⟩

end BlowDown.IsHitChart

end SeidelSmith
