/-
A functional that annihilates the range of the linearised equation and all maps supported near one
point of the strip vanishes.
-/
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.BlockFunctional

/-!
# Functionals that kill all maps near one point

Every map of the strip is in the range of the linearised equation up to maps supported near one
given point, as far as continuous functionals can see.

## Main results

* `FurtherProofs.FloerNaturality.eq_zero_of_killsBlock`: such a functional is zero.
-/

open MeasureTheory Set Filter Metric Topology HeegaardFloer
open FloerAnalysis FloerAnalysis.TR
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- A functional that kills all maps near each point of the open strip vanishes. -/
theorem eq_zero_of_forall_killsBlock {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {l : Lp E p (volume.restrict strip) →L[ℝ] ℝ}
    (h : ∀ q ∈ openStrip, KillsBlock l (fun _ => ContinuousLinearMap.id ℝ E) q) : l = 0 := by
  obtain ⟨p', rfl⟩ : ∃ p' : ℝ≥0, (p' : ℝ≥0∞) = p := ⟨_, ENNReal.coe_toNNReal hp'⟩
  obtain ⟨l₁, -, h₁⟩ := exists_blockFunctional (l := l) (F := fun _ => ContinuousLinearMap.id ℝ E)
    (C := 1) isOpen_openStrip continuousOn_const fun _ _ => ContinuousLinearMap.norm_id_le
  have h0 : l₁ = 0 := eq_zero_of_forall_vanishesNear fun z hz =>
    (vanishesNear_iff_killsBlock isOpen_openStrip h₁ hz).2 (h _ hz)
  refine eq_zero_of_openStrip_tests hp' fun f hf hc hs hm => ?_
  obtain ⟨hm', he⟩ := h₁ ⟨fun z => f (xy z), hf.comp xy.continuous,
    hc.comp_homeomorph xy.toHomeomorph, tsupport_comp_xy hs⟩
  rw [h0] at he
  rw [MemLp.toLp_congr hm hm' (.of_forall fun q => by simp)]
  exact he.symm

variable {D : PointedDiagram} {A : AnalyticData D} {J : A.PathsOf} {x y : D.Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R : ℝ} {ξ : StripSections D.d p} {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}

/-- **A functional that annihilates the range of the linearised equation** at a disc and all maps
supported near one point vanishes. -/
theorem eq_zero_of_killsBlock (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDisc A J x y u)
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) (hl : ∀ ξ', l (linearisation Φ J.1 ξ ξ') = 0) {q : ℝ × ℝ}
    (hq : q ∈ openStrip)
    (h : KillsBlock l (fun _ => ContinuousLinearMap.id ℝ (Fin D.d → ℂ)) q) : l = 0 := by
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip :=
    contDiffOn_rep hΦ hsec (IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2).smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := isStripCoeff_const hΦ P₀ J
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := D.d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  obtain ⟨B, hB, hker⟩ := exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => fderiv_stripMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1
      (fun q => chartLead Φ (fun _ : P₀ => J.1) q (0, CR.rep ξ q)) openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨openStrip_subset_strip hq, mem_univ _, hρ q hq⟩).of_le (by simp)
  refine eq_zero_of_forall_killsBlock hp' fun q' hq' => killsBlock_of_isPreconnected (C := 1) hp.le
    hp' isOpen_openStrip isPreconnected_openStrip continuousOn_const
    (fun _ _ => ContinuousLinearMap.norm_id_le) hlead
    (fun q hq v => hab.sq_lead q (openStrip_subset_strip hq) ((0 : P₀), CR.rep ξ q)
      ⟨mem_univ _, hρ q hq⟩ v) hB (fun f hf hc hs hm => ?_) hq h hq'
  obtain ⟨ξ', hξ'⟩ := hker f hf hc hs hm
  exact (congrArg l hξ').symm.trans (hl ξ')

end FurtherProofs.FloerNaturality

end
