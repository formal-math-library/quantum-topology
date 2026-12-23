/-
Solutions of the equation of a disc with a pole near a hit.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleEquation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SimpleZeros

/-!
# Solutions near a hit

A solution of the equation of a disc with a pole decays exponentially with all derivatives if the
disc does so.  Near a disc with one hit, a simple one, each solution has one hit, a simple one.

## Main results

* `SeidelSmith.isDecayingSection_of_eq_outside`: the decay.
* `SeidelSmith.BlowDown.IsHitChart.eventually_exists_hit`: the hit.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart)

noncomputable section

namespace SeidelSmith

section Decay

/-- Exponential convergence depends only on the late values. -/
theorem convergesExponentially_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {f g : ℝ × ℝ → X}
    {x : X} (hf : ConvergesExponentially 𝓘(ℝ, E) f x) {T : ℝ} (h : ∀ q ∈ halfStrip T, g q = f q) :
    ConvergesExponentially 𝓘(ℝ, E) g x := by
  obtain ⟨δ, hδ, R, hm, hs, hd⟩ := hf
  have hR : halfStrip (max R T) ⊆ halfStrip R :=
    prod_mono Subset.rfl (Ici_subset_Ici.2 (le_max_left _ _))
  have hgf : EqOn g f (halfStrip (max R T)) := fun q hq =>
    h q (prod_mono Subset.rfl (Ici_subset_Ici.2 (le_max_right _ _)) hq)
  refine ⟨δ, hδ, max R T, fun q hq => ?_, (hs.mono hR).congr fun q hq => ?_, fun n =>
    (hd n).imp fun C hC q hq => ?_⟩
  · rw [hgf hq]
    exact hm (hR hq)
  · rw [hgf hq]
  · rw [iteratedFDerivWithin_congr (f := fun q => extChartAt 𝓘(ℝ, E) x (f q) -
        extChartAt 𝓘(ℝ, E) x x) (fun q hq => by simp only [hgf hq]) hq,
      iteratedFDerivWithin_subset hR (uniqueDiffOn_halfStrip _) (uniqueDiffOn_halfStrip _)
        ((hs.sub contDiffOn_const).of_le (by exact_mod_cast le_top)) hq]
    exact hC q (hR hq)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A section decays if off a disc in the interior of the strip it is that of a disc with
exponential ends. -/
theorem isDecayingSection_of_eq_outside (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y)
    {η : StripSections d p} (hη : ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r')
    (hs : ContDiffOn ℝ ∞ (CR.rep η) openStrip) {c : ℝ × ℝ} {r : ℝ}
    (hint : ∀ q, StripRep.distFrom c q ≤ r → q ∈ openStrip)
    (heq : ∀ q ∈ HeegaardFloer.strip, r ≤ StripRep.distFrom c q →
      stripForm u q = Φ (q, CR.rep η q)) : Continuation.IsDecayingSection ρ (CR.rep η) := by
  obtain ⟨w, hw, hform⟩ := GLUB.exists_whitneyDisk_of_isBallSection hc hx hy
    (TR.isBallSection_rep hp hp' hη)
  have hfar : ∀ q ∈ HeegaardFloer.strip, |c.2| + r ≤ |q.2| → stripForm w q = stripForm u q :=
    fun q hq hqr => (hform q hq).trans (heq q hq (by
      linarith [abs_sub_abs_le_abs_sub q.2 c.2, abs_sub_le_distFrom c q])).symm
  refine Continuation.isDecayingSection_rep hc
    (StripDisc.isSmoothUpToBoundary_of_stripForm fun q hq => ?_)
    ⟨convergesExponentially_congr hu.2.1 (T := |c.2| + r) fun q hq =>
      hfar (q.1, -q.2) ⟨hq.1, mem_univ _⟩ ((hq.2 : |c.2| + r ≤ q.2).trans ?_),
      convergesExponentially_congr hu.2.2 (T := |c.2| + r) fun q hq =>
        hfar q ⟨hq.1, mem_univ _⟩ ((hq.2 : |c.2| + r ≤ q.2).trans (le_abs_self _))⟩ ⟨hη, hform⟩
  · rcases le_or_gt (StripRep.distFrom c q) r with hqr | hqr
    · have hqo := hint q hqr
      obtain ⟨r', hr', hle⟩ := hη
      refine (ContMDiffAt.congr_of_eventuallyEq (ContMDiffAt.comp q (g := Φ)
        (f := fun q => (q, CR.rep η q)) (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds
          (hc.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hr')⟩)))
        (contDiffAt_id.prodMk (hs.contDiffAt (isOpen_openStrip.mem_nhds hqo))).contMDiffAt)
        ?_).contMDiffWithinAt
      filter_upwards [isOpen_openStrip.mem_nhds hqo] with q' hq' using
        hform q' (TR.openStrip_subset_strip hq')
    · refine (TR.contMDiffOn_stripForm_of_smooth hu.1 q hq).congr_of_eventuallyEq ?_
        ((hform q hq).trans (heq q hq hqr.le).symm)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt (continuous_distFrom c).continuousAt hqr)]
        with q' hq' hqr' using (hform q' hq').trans (heq q' hq' hqr'.le).symm
  · rw [abs_neg]
    exact le_abs_self _

end Decay

/-- The values of sections on a compact part of the strip are continuous. -/
theorem eventually_forall_rep {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKs : K ⊆ HeegaardFloer.strip) {ξ : StripSections d p}
    {P : (ℝ × ℝ) × (Fin d → ℂ) → Prop} (hP : ∀ q ∈ K, ∀ᶠ a in 𝓝 (q, CR.rep ξ q), P a) :
    ∀ᶠ η in 𝓝 ξ, ∀ q ∈ K, P (q, CR.rep η q) := by
  have hc : Continuous fun a : StripSections d p × (ℝ × ℝ) =>
      (a.2, TR.stripEval hp hp' a.1 a.2) := continuous_snd.prodMk
    (((TR.stripEval hp hp').continuous.comp continuous_fst).eval continuous_snd)
  have hrep : ∀ η : StripSections d p, ∀ q ∈ K, TR.stripEval hp hp' η q = CR.rep η q :=
    fun η q hq => by rw [TR.stripEval_apply, TR.stripClamp_of_mem (hKs hq)]
  filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η q => P (q, TR.stripEval hp hp' η q)) fun q hq =>
      hc.continuousAt.eventually (by simpa only [hrep ξ q hq] using hP q hq)] with η hη q hq
  rw [← hrep η q hq]
  exact hη q hq

namespace BlowDown.IsHitChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {c : ℝ × ℝ} {r : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- Along a solution of the equation of a disc with a pole the first coordinate of the blow-down is
holomorphic. -/
theorem differentiableAt_fst (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R) {t : ℂ}
    {η : ℝ × ℝ → Fin d → ℂ} {z : ℂ} (hz : StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r)
    (hη : η (Complex.equivRealProdCLM z) ∈ ball (0 : Fin d → ℂ) ρ)
    (hηs : DifferentiableAt ℝ η (Complex.equivRealProdCLM z))
    (heq : fderiv ℝ η (Complex.equivRealProdCLM z) (1, 0) +
      GLUB.chartA Φ J (Complex.equivRealProdCLM z, η (Complex.equivRealProdCLM z))
        (fderiv ℝ η (Complex.equivRealProdCLM z) (0, 1)) +
      B.poleZero Φ c r (Complex.equivRealProdCLM z) (t, η (Complex.equivRealProdCLM z)) = 0) :
    DifferentiableAt ℂ (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, η q)) z := by
  set q := Complex.equivRealProdCLM z with hq
  obtain ⟨h1, h2⟩ := h.toFun_equation hηs hz hη t
  rw [heq, map_zero] at h2
  set D := fderiv ℝ (fun q => B.toFun (Φ (q, η q)) + (poleCut c r q * t) • B.vector) q with hD
  have h3 : HasFDerivAt (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, η q))
      (((B.fst.restrictScalars ℝ).comp D).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z := by
    refine (((B.fst.restrictScalars ℝ).hasFDerivAt.comp q h1.hasFDerivAt).comp z
      Complex.equivRealProdCLM.hasFDerivAt).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [planeForm, B.fst_vector]
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  have h4 : D (1, 0) = -(Complex.I • D (0, 1)) := eq_neg_of_add_eq_zero_left h2
  simp [h4, ← mul_assoc]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The hit of a nearby solution.**  Near a section with one hit, a simple one, the solutions of
the equation of a disc with a pole have one hit, which is simple. -/
theorem eventually_exists_hit (h : B.IsHitChart Θ Tα Tβ x y c r Φ Ψ V W ρ R)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤)
    {ξ : StripSections d p} (hξ : ∃ r' < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r')
    (h0 : TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (0, ξ) = 0)
    (hc : ∀ q, StripRep.distFrom c q ≤ r → (B.fst (B.toFun (Φ (q, CR.rep ξ q))) = 0 ↔ q = c))
    {m : ℂ} (hm : m ≠ 0)
    (hder : HasDerivAt (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, CR.rep ξ q)) m
      (Complex.equivRealProdCLM.symm c)) :
    ∀ᶠ η in 𝓝 ξ, ∀ t,
      TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (t, η) = 0 →
      ∃ a m', StripRep.distFrom c a < r ∧
        (∀ q, StripRep.distFrom c q ≤ r → (B.fst (B.toFun (Φ (q, CR.rep η q))) = 0 ↔ q = a)) ∧
        m' ≠ 0 ∧ HasDerivAt (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, CR.rep η q)) m'
          (Complex.equivRealProdCLM.symm a) := by
  obtain ⟨R', hab⟩ := h.exists_isStripCoeff hT hJ
  set z₀ := Complex.equivRealProdCLM.symm c with hz₀
  have hdist : ∀ z, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z z₀ := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hdiff : ∀ (t : ℂ) (η : StripSections d p), (∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r') →
      TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (t, η) = 0 →
      ∀ z ∈ closedBall z₀ r, DifferentiableAt ℂ
        (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, CR.rep η q)) z := fun t η hη h0 z hz => by
    obtain ⟨hs, heq⟩ := TR.contDiffOn_rep_of_stripMap_eq_zero hp hp' hab (c := t) (ξ := η)
      ⟨mem_univ _, hη⟩ h0
    obtain ⟨r', hr', hle⟩ := hη
    have hz3 : StripRep.distFrom c (Complex.equivRealProdCLM z) ≤ 3 * r := by
      rw [hdist]
      linarith [mem_closedBall.1 hz, h.pos]
    exact h.differentiableAt_fst hz3 (mem_ball_zero_iff.2 ((hle _).trans_lt hr'))
      ((hs.contDiffAt (isOpen_openStrip.mem_nhds (h.mem_openStrip hz3))).differentiableAt (by simp))
      (heq _ (h.interior _ hz3))
  have hcl : closure (ball z₀ r) = closedBall z₀ r := closure_ball z₀ h.pos.ne'
  have hD : ∀ (t : ℂ) (η : StripSections d p), (∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r') →
      TR.stripMap (TR.chartLead Φ fun _ => J) (B.poleZero Φ c r) (t, η) = 0 →
      DiffContOnCl ℂ (planeForm (B.fst ∘ B.toFun) fun q => Φ (q, CR.rep η q)) (ball z₀ r) :=
    fun t η hη h0 => DifferentiableOn.diffContOnCl (by
      rw [hcl]
      exact fun z hz => (hdiff t η hη h0 z hz).differentiableWithinAt)
  obtain ⟨δ, hδ, hnear⟩ := exists_simple_zero_near h.pos (hD 0 ξ hξ h0) hder hm (fun z hz => by
    rw [show planeForm (B.fst ∘ B.toFun) (fun q => Φ (q, CR.rep ξ q)) z = 0 ↔ _ from
      hc (Complex.equivRealProdCLM z) (by rwa [hdist]), hz₀]
    exact (Complex.equivRealProdCLM.eq_symm_apply).symm) one_pos
  have hopen : ∀ᶠ η in 𝓝 ξ, ∃ r' < ρ, ∀ q, ‖CR.rep η q‖ ≤ r' :=
    mem_of_superset (((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).preimage
      (Continuous.prodMk_right (0 : ℂ))).mem_nhds (show ((0 : ℂ), ξ) ∈ TR.stripDomain univ ρ from
        ⟨mem_univ _, hξ⟩)) fun η hη => hη.2
  obtain ⟨r', hr', hle⟩ := id hξ
  filter_upwards [hopen, eventually_forall_rep hp hp' (isCompact_distFrom_le c r)
    (fun q hq => TR.openStrip_subset_strip (h.mem_openStrip (hq.trans (by linarith [h.pos]))))
    (ξ := ξ) (P := fun a => ‖B.fst (B.toFun (Φ a)) - B.fst (B.toFun (Φ (a.1, CR.rep ξ a.1)))‖ < δ)
    fun q hq => by
      have hq3 : StripRep.distFrom c q ≤ 3 * r := hq.trans (by linarith [h.pos])
      have h1 := (h.contDiffAt_toFun hq3 (mem_ball_zero_iff.2 ((hle q).trans_lt hr'))).continuousAt
      have h2 : ContinuousAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, CR.rep ξ a.1))
          (q, CR.rep ξ q) := continuousAt_fst.prodMk (ContinuousAt.comp (g := CR.rep ξ)
        ((CR.continuousOn_rep ξ).continuousAt (mem_of_superset (isOpen_openStrip.mem_nhds
          (h.mem_openStrip hq3)) TR.openStrip_subset_strip)) continuousAt_fst)
      exact ((B.fst.continuous.continuousAt.comp h1).sub (B.fst.continuous.continuousAt.comp
        (h1.comp_of_eq h2 rfl))).norm.eventually_lt continuousAt_const (by simpa using hδ)]
    with η hη hclose t ht
  obtain ⟨b, -, hb, hzero, hne, -⟩ := hnear _ (hD t η hη ht) fun z hz =>
    hclose (Complex.equivRealProdCLM z) ((hdist z).trans_le hz)
  refine ⟨Complex.equivRealProdCLM b, _, by rwa [hdist], fun q hq => ?_, hne, by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (hdiff t η hη ht b (ball_subset_closedBall hb)).hasDerivAt⟩
  have h1 := hzero (Complex.equivRealProdCLM.symm q) (by
    rwa [mem_closedBall, ← hdist, ContinuousLinearEquiv.apply_symm_apply])
  rw [Complex.equivRealProdCLM.symm_apply_eq] at h1
  simpa [planeForm] using h1

end BlowDown.IsHitChart

end SeidelSmith
