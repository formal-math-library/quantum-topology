/-
Discs cut out by as many conditions as their index are isolated and have a sign.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Counts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SameSlope
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SectionInverse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SignRules

/-!
# Isolated discs

At a disc of a set cut out by conditions, let these be transverse and as many as the index of the
disc.  Then the disc is isolated in the set, and it has a sign, one or minus one.

## Main results

* `SeidelSmith.IsCutOut.eventually_eq`: the disc is isolated.
* `SeidelSmith.exists_hasCutSign`, `SeidelSmith.HasCutSign.cutSign_eq`: its sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open FloerAnalysis.Continuation (equation)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) a'} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {w : C(closedBall (0 : ℂ) 1, X)} {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ}
  {S : Set C(closedBall (0 : ℂ) 1, X)}

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] hα hβ hF in
/-- Transverse conditions, as many as the index, complete the linearised equation to a bijection. -/
theorem MeanCondition.IsRegularAt.exists_bijective [T2Space X] {h : MeanCondition d X k}
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w) (hd : h.IsDefinedAt (stripForm w))
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w k) :
    ∃ Φ Ψ V W ρ R, IsDiscChart Tα Tβ (a : X) a' Φ Ψ V W ρ R ∧ ∃ ξ : StripSections d p,
      IsSectionOf Φ ρ ξ w ∧ ∃ L : StripSections d p →L[ℝ] Fin k → ℝ,
        HasStrictFDerivAt (fun η : StripSections d p => h.value fun q => Φ (q, CR.rep η q)) L ξ ∧
        (∀ v, L v = h.slope (stripForm w) fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) ∧
        Function.Bijective ((linearisation Φ J ξ).prod L) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw.2.1 hw.2.2.2
  obtain ⟨L, hL, hL'⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hd
  refine ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, L, hL, hL', ?_⟩
  obtain ⟨-, hfin, hn⟩ := hreg Φ Ψ V W ρ R hc ξ hξ
  have hs : Function.Surjective ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap) :=
    fun z => (hr Φ Ψ V W ρ R hc ξ hξ z).imp fun v hv =>
      (congrArg (Prod.mk (linearisation Φ J ξ v)) (hL' v)).trans hv
  obtain ⟨hfin', hk⟩ := finrank_ker_prod_add (linearisation Φ J ξ).toLinearMap L.toLinearMap hs
  rw [Module.finrank_fin_fun] at hk
  have h0 : ((linearisation Φ J ξ).toLinearMap.prod L.toLinearMap).ker = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  exact ⟨LinearMap.ker_eq_bot.1 h0, hs⟩

/-- **The disc has a sign**, one or minus one. -/
theorem exists_hasCutSign [T2Space X] (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w k) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ HasCutSign o J φ G w ε := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, L, -, hL, hb⟩ :=
    hr.exists_bijective hp hp' hT hJ hh.1 hw hreg
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  obtain ⟨ε, hε, hsign⟩ := exists_eventually_hasFieldSign (o := o) h𝒥 hJ hS hc hw hξ
    (E := fun _ => L) continuousAt_const (by rwa [hT.fderiv_equation hJ hp hp' hc hξ])
  exact ⟨ε, hε, h, hh, hsign.self_of_nhds w hw hξ _ fun ζ => (hL ζ).symm⟩

/-- A disc has at most one sign. -/
theorem HasCutSign.unique [T2Space X] (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w k) {ε ε' : ℤ} (h : HasCutSign o J φ G w ε)
    (h' : HasCutSign o J φ G w ε') : ε = ε' := by
  obtain ⟨h, hh, hs⟩ := h
  obtain ⟨h', hh', hs'⟩ := h'
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw.2.1 hw.2.2.2
  exact (HasFieldSign.congr hT hJ hS hc hw hξ hs fun v hv =>
    (hh.slope_eq hT hJ hS hc hw hξ hreg hh' hv).symm).unique hJ.1 hs'

/-- A disc with a sign is counted with this sign. -/
theorem HasCutSign.cutSign_eq [T2Space X]
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w k) {ε : ℤ} (h : HasCutSign o J φ G w ε) :
    cutSign o J φ G w = ε := by
  have key : ∀ ε', ε ≠ ε' → ¬HasCutSign o J φ G w ε' := fun ε' he h' =>
    he (h.unique hp hp' hα hβ hT hJ hF hw hreg h')
  obtain rfl | rfl | rfl := h.choose_spec.2.eq_one_or
  · simp [cutSign, h]
  · simp [cutSign, h, key 1 (by decide)]
  · simp [cutSign, key 1 (by decide), key (-1) (by decide)]

/-- **The disc is isolated** in the set. -/
theorem IsCutOut.eventually_eq [T2Space X] (hG : IsCutOut J φ G S) (hw : w ∈ S)
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w k) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (hr : h.IsRegularAt p Tα Tβ J (a : X) a' w) : ∀ᶠ u in 𝓝[S] w, u = w := by
  have hwM := hG.subset hw
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, L, hL, -, hb⟩ :=
    hr.exists_bijective hp hp' hT hJ hh.1 hwM hreg
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  obtain ⟨hU, heq⟩ := Continuation.isOpen_and_contDiffOn_equation (p := p) hp hp'
    (hS.straight.isStripCoeff hc)
  have hd := ((heq.contDiffAt (hU.mem_nhds hξ.1)).hasStrictFDerivAt (by simp)).prodMk hL
  rw [hT.fderiv_equation hJ hp hp' hc hξ] at hd
  let e : StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) ×
      (Fin k → ℝ) := ContinuousLinearEquiv.ofBijective ((linearisation Φ J ξ).prod L)
        (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  have hd' : HasStrictFDerivAt (fun ζ : StripSections d p => (equation (p := p) Φ (fun _ => J) ζ,
      h.value fun q => Φ (q, CR.rep ζ q))) (e : StripSections d p →L[ℝ] _) ξ := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  have hval {u : C(closedBall (0 : ℂ) 1, X)} {ζ : StripSections d p} (hζ : IsSectionOf Φ ρ ζ u) :
      h.value (fun q => Φ (q, CR.rep ζ q)) = h.value (stripForm u) :=
    h.value_congr fun q hq => (hζ.2 q (h.support_subset_strip hq)).symm
  have h0 := exists_zero_section hp hp' hα hβ hT hJ hF hwM hc hξ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono w hG.subset (h0.2 _
    hd'.eventually_left_inverse), nhdsWithin_mono w hG.subset (hG.eventually_mem_iff w hw),
      nhdsWithin_mono w hG.subset hh.2] with u hu ⟨ζ, hζ, hsec, hz⟩ h1 h2
  have h3 : ζ = ξ := by
    refine (show _ = ζ from hζ).symm.trans ((congrArg _ (Prod.ext (hz.trans h0.1.symm) ?_)).trans
      hd'.localInverse_apply_image)
    rw [hval hsec, hval hξ, ← h2, h1.1 hu, hh.2.self_of_nhdsWithin hwM]
  exact (h3 ▸ hsec).disc_unique (hG.subset hu).2.1 hwM.2.1 hξ

end SeidelSmith
