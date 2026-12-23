/-
The heights of the poles of discs of low index.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PolePlaces
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections

/-!
# Heights of poles

A pole has a residue, with a phase, and a place in the strip, with a height over the edge and a
time.  So regular discs of index two have no pole with a given phase at a given height, for almost
every phase and height: these and the time are three conditions.

## Main results

* `SeidelSmith.IsPoleFunction.ae_forall_re_ne`: there is no such disc.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis MeasureTheory
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {O : Set X} {f : X → ℂ} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Discs of index two** have no pole with a generic phase at a generic height. -/
theorem IsPoleFunction.ae_forall_re_ne [T2Space X] [SecondCountableTopology X]
    (hf : IsPoleFunction J O f) (hp : 2 < p) (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hfred : HasFredholmDiscs p Tα Tβ J) (hx : ¬(x ∈ O ∧ f x = 0))
    (hy : ¬(y ∈ O ∧ f y = 0)) (hreg : ∀ w a r, IsDiscBetween Tα Tβ J x y w →
      HasResidue O f (stripForm w) a r → IsRegularDisc p J Tα Tβ x y w ∧
        ∃ n ≤ 2, IsRegularOfIndex p Tα Tβ J x y w n) {Q : Set (ℂ × ℝ)} (hQ : IsOpen Q)
    {θ : ℂ × ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ Q) :
    ∀ᵐ c : ℝ × ℝ, ∀ w a r, IsDiscBetween Tα Tβ J x y w → HasResidue O f (stripForm w) a r →
      (r, a.re) ∈ Q → θ (r, a.re) = c.1 → a.re ≠ c.2 := by
  classical
  let L : (ℂ × ℂ) ≃L[ℝ] (Fin 4 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let M : Set C(closedBall (0 : ℂ) 1, X) :=
    {w | IsDiscBetween Tα Tβ J x y w ∧ ∃ q : ℂ × ℂ, HasResidue O f (stripForm w) q.1 q.2}
  let G : C(closedBall (0 : ℂ) 1, X) → Fin 4 → ℝ := fun w =>
    if h : ∃ q : ℂ × ℂ, HasResidue O f (stripForm w) q.1 q.2 then
      L (h.choose.2, h.choose.2 * h.choose.1) else 0
  have hG : ∀ {w a r}, HasResidue O f (stripForm w) a r → G w = L (r, r * a) := fun {w a r} h => by
    have h' : ∃ q : ℂ × ℂ, HasResidue O f (stripForm w) q.1 q.2 := ⟨(a, r), h⟩
    obtain ⟨h1, h2⟩ := h'.choose_spec.unique h
    rw [show G w = L (h'.choose.2, h'.choose.2 * h'.choose.1) from dif_pos h', h1, h2]
  let Θ : (Fin 4 → ℝ) → Fin 3 → ℝ := fun z =>
    ![((L.symm z).2 / (L.symm z).1).im, θ ((L.symm z).1, ((L.symm z).2 / (L.symm z).1).re),
      ((L.symm z).2 / (L.symm z).1).re]
  let Q' : Set (Fin 4 → ℝ) :=
    {z | (L.symm z).1 ≠ 0 ∧ ((L.symm z).1, ((L.symm z).2 / (L.symm z).1).re) ∈ Q}
  have hr : IsOpen {z | (L.symm z).1 ≠ 0} :=
    isOpen_ne_fun (continuous_fst.comp L.symm.continuous) continuous_const
  have hdiv : ContDiffOn ℝ ∞ (fun z => (L.symm z).2 / (L.symm z).1) {z | (L.symm z).1 ≠ 0} := by
    simp only [div_eq_mul_inv]
    exact (contDiff_snd.comp L.symm.contDiff).contDiffOn.mul
      ((contDiff_fst.comp L.symm.contDiff).contDiffOn.inv fun z hz => hz)
  have hre : ContDiffOn ℝ ∞ (fun z => ((L.symm z).2 / (L.symm z).1).re) {z | (L.symm z).1 ≠ 0} :=
    Complex.reCLM.contDiff.comp_contDiffOn hdiv
  have hpair : ContDiffOn ℝ ∞ (fun z => ((L.symm z).1, ((L.symm z).2 / (L.symm z).1).re))
      {z | (L.symm z).1 ≠ 0} :=
    (contDiff_fst.comp L.symm.contDiff).contDiffOn.prodMk hre
  have hQ' : IsOpen Q' := hpair.continuousOn.isOpen_inter_preimage hr hQ
  have hΘ : ContDiffOn ℝ ∞ Θ Q' := contDiffOn_pi.2 fun i => by
    fin_cases i
    · exact Complex.imCLM.contDiff.comp_contDiffOn (hdiv.mono fun z hz => hz.1)
    · exact hθ.comp (hpair.mono fun z hz => hz.1) fun z hz => hz.2
    · exact hre.mono fun z hz => hz.1
  have hends : ∀ w ∈ M, w StripPath.bottomPoint = x ∧ w StripPath.topPoint = y := fun w hw =>
    ⟨hw.1.isWhitneyDisk.1 _ rfl, hw.1.isWhitneyDisk.2.1 _ rfl⟩
  have hae := MeanCondition.ae_exists_isRegularAt (M := M) (G := G) hp hp' hT hJ hfred
    (fun w hw => ⟨hw.1, hw.2.elim fun q hq => (hreg w q.1 q.2 hw.1 hq).1⟩) (fun w hw _ => by
      obtain ⟨hw', q, hq⟩ := id hw
      obtain ⟨g, hg, hg'⟩ := hf.exists_placeMean (L := (L : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ))) hJ.1
        hw'.isHolomorphicDisk ((hends w hw).1 ▸ hx) ((hends w hw).2 ▸ hy) hq
      refine ⟨g, hg, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hg'] with u hu hu'
      obtain ⟨-, b, s, hb, hv⟩ := hu' hu.1.isHolomorphicDisk
      rw [hG hb, hv]
      rfl) hQ' hΘ
  have hP : ∀ᵐ c : Fin 3 → ℝ, ∀ w ∈ M, G w ∈ Q' → Θ (G w) ≠ c := by
    refine hae.mono fun c hc w hw hwQ hwc => ?_
    obtain ⟨h, hh, hr⟩ := hc w hw hwQ hwc
    obtain ⟨q, hq⟩ := hw.2
    obtain ⟨n, hn, hn'⟩ := (hreg w q.1 q.2 hw.1 hq).2
    have := hr.le_index hp hp' hT hJ hw.1 hh.1 hn'
    omega
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  obtain ⟨T, hT'⟩ := (Measure.ae_ae_of_ae_prod (h1.quasiMeasurePreserving.ae hP)).exists
  have h2 := (volume_preserving_finTwoArrow ℝ).symm.quasiMeasurePreserving.ae hT'
  refine h2.mono fun c hc w a r hw hr hrQ hθc hac => ?_
  have h3 := hr.translate (a.im - T)
  have h4 : IsDiscBetween Tα Tβ J x y (translate (a.im - T) w) := by
    have h5 := translate_mem_moduliSpace ((mem_moduliSpace_iff hJ.1 hw.1 hw.2).2 ⟨hw, rfl⟩)
      (a.im - T)
    exact ((mem_moduliSpace_iff hJ.1 hw.1 hw.2).1 h5).1
  have h5 : L.symm (G (translate (a.im - T) w)) = (r, r * (a - (a.im - T : ℝ) * Complex.I)) := by
    rw [hG h3, L.symm_apply_apply]
  have h6 : r * (a - (a.im - T : ℝ) * Complex.I) / r = a.re + T * Complex.I := by
    rw [mul_div_cancel_left₀ _ hr.ne_zero]
    exact Complex.ext (by simp) (by simp)
  refine hc _ ⟨h4, (_, r), h3⟩ ⟨by rw [h5]; exact hr.ne_zero, ?_⟩ ?_
  · rw [h5, h6]
    simpa using hrQ
  · funext i
    simp only [Θ, h5, h6]
    fin_cases i
    · simp
    · simpa using hθc
    · simpa using hac

end SeidelSmith
