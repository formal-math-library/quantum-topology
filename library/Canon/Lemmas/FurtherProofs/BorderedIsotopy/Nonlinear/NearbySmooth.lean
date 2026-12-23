/-
The ends of a twisted curve moved to a source over a deformed projection.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbySmooth
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.EndCharts

/-!
# Twisted curves on deformed sources

Near the punctures at the ends nothing is deformed and a twisted curve decays exponentially.  So the
curve moved by a lift of the deformed projection decays there as well.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.exists_transport_bounds`: the decay at the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover EuclideanHalfSpace
open BorderedFloer.Strips

noncomputable section

namespace BorderedFloer.Isotopy

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X] {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 2) X'] [CompactSpace X'] [BorderedRiemannSurface X']
  {v : X → ℂ} {P Q : Set X} {v' : X' → ℂ} {P' Q' : Set X'} {ι κ : Type} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ) {b : D.Parameter} {Φ : X → X'}
  {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J' : H.StructureFamily} {x' y' : H.Generator}
  {ρ' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {E' : Set X'} {u' : X' → H.Surface}
  {V : Set H.Surface}

omit [CompactSpace X] [CompactSpace X'] in
/-- **The ends of the moved curve.**  In a chart of the source at a puncture at an end a map that
is the moved curve near it reads with exponential decay, with its differential. -/
theorem IsSimpleCurve.exists_transport_bounds
    (h' : IsSimpleCurve H J' x' y' ρ' P' Q' E' u' v')
    (hJ' : (J' : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hv : IsStripMap v P Q) {O : Set X} (hO : IsOpen O) (hΦ : ContinuousOn Φ O)
    (hinj : InjOn Φ O) (hends : ∀ r ∈ O, (Φ r ∈ P' ↔ r ∈ P) ∧ (Φ r ∈ Q' ↔ r ∈ Q))
    (hvΦ : ∀ r ∈ O, r ∉ P ∪ Q → v' (Φ r) = D.deform b r) {f : X → H.Surface}
    (hf : ∀ r ∈ O, f r = u' (Φ r)) {q : X} (hqO : q ∈ O) (hq : q ∈ P ∪ Q) (c : StripChart v)
    (hc : Disjoint c.source (P ∪ Q)) (hcv : EqOn c.toFun v c.source) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hhigh : ∀ N ∈ 𝓝 q, ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
      w ∈ c.target ∧ c.invFun w ∈ N) (hside : (ε = 1 → q ∈ Q) ∧ (ε = -1 → q ∈ P))
    {b' : OpenPartialHomeomorph H.Surface ℂ} (hb' : IsFlatChart H.toAnalyticBorderedDiagram b')
    (hqb : f q ∈ b'.source) :
    let g := fun a : ℝ × ℝ => b' (f (c.invFun (Complex.equivRealProdCLM.symm a)))
    b' (f q) = 0 ∧ ∃ R : ℝ, ∃ δ > 0, ∃ K : ℝ, ∀ a ∈ HeegaardFloer.strip, R < ε * a.2 →
      Complex.equivRealProdCLM.symm a ∈ c.target ∧
        f (c.invFun (Complex.equivRealProdCLM.symm a)) ∈ b'.source ∧
        ContDiffWithinAt ℝ ∞ g HeegaardFloer.strip a ∧
        ‖g a‖ ≤ K * Real.exp (-δ * |a.2|) ∧
        ‖fderivWithin ℝ g HeegaardFloer.strip a‖ ≤ K * Real.exp (-δ * |a.2|) := by
  intro g
  rw [hf q hqO] at hqb ⊢
  have hv' := h'.isStripMap
  have hq' : Φ q ∈ P' ∪ Q' := hq.imp (hends q hqO).1.2 (hends q hqO).2.2
  obtain ⟨c', hcd', hcv', hnb', hhigh'⟩ : ∃ c' : StripChart v', Disjoint c'.source (P' ∪ Q') ∧
      EqOn c'.toFun v' c'.source ∧ insert (Φ q) c'.source ∈ 𝓝 (Φ q) ∧
      ∀ N ∈ 𝓝 (Φ q), ∃ R : ℝ, ∀ w ∈ closedStrip, R < ε * w.im →
        w ∈ c'.target ∧ c'.invFun w ∈ N := by
    rcases hε with rfl | rfl
    · have hq'' : Φ q ∈ Q' := (hends q hqO).2.2 (hside.1 rfl)
      obtain ⟨c', R, ho, -, hd, hcv', -⟩ := hv'.exists_chart_top hq'' univ_mem
      have hnb := ho.mem_nhds (mem_insert _ _)
      refine ⟨c', hd, hcv', hnb, fun N hN => ?_⟩
      obtain ⟨R', hR'⟩ := exists_high_top hv' hq'' c' hnb hcv' hN
      exact ⟨R', fun w hw hlt => hR' w hw (by linarith)⟩
    · have hq'' : Φ q ∈ P' := (hends q hqO).1.2 (hside.2 rfl)
      obtain ⟨c', R, ho, -, hd, hcv', -⟩ := hv'.exists_chart_bot hq'' univ_mem
      have hnb := ho.mem_nhds (mem_insert _ _)
      refine ⟨c', hd, hcv', hnb, fun N hN => ?_⟩
      obtain ⟨R', hR'⟩ := exists_high_bot hv' hq'' c' hnb hcv' hN
      exact ⟨-R', fun w hw hlt => hR' w hw (by linarith)⟩
  obtain ⟨hb0, ⟨R₁, δ, hδ, K, hK⟩, -⟩ :=
    h'.exists_reading_bounds hJ' hq' c' hcd' hcv' hε hhigh' hb' hqb
  obtain ⟨N, hN, hNsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (D.eventually_deform_eq_self hv b hq)
  obtain ⟨R₂, hR₂⟩ := hhigh _ (inter_mem (inter_mem hN (hO.mem_nhds hqO))
    ((hΦ.continuousAt (hO.mem_nhds hqO)).preimage_mem_nhds hnb'))
  -- high up the lift is the chart composed with the inverse chart
  have hsame : ∀ a ∈ HeegaardFloer.strip, R₂ < ε * a.2 →
      Complex.equivRealProdCLM.symm a ∈ c.target ∧
      f (c.invFun (Complex.equivRealProdCLM.symm a)) =
        u' (c'.invFun (Complex.equivRealProdCLM.symm a)) := fun a ha haR => by
    obtain ⟨hT, ⟨hrN, hrO⟩, hr'⟩ := hR₂ (Complex.equivRealProdCLM.symm a)
      (by simpa [closedStrip, Complex.equivRealProdCLM_symm_apply] using ha.1)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using haR)
    set r := c.invFun (Complex.equivRealProdCLM.symm a)
    have hrs : r ∈ c.source := c.map_target' hT
    have hrq : r ≠ q := fun e => disjoint_left.1 hc hrs (e ▸ hq)
    have hr's : Φ r ∈ c'.source :=
      (mem_insert_iff.1 hr').resolve_left fun e => hrq (hinj hrO hqO e)
    have hvr : c'.toFun (Φ r) = Complex.equivRealProdCLM.symm a := by
      rw [hcv' hr's, hvΦ r hrO (disjoint_left.1 hc hrs), show D.deform b r = v r from
        hNsub ⟨hrN, hrq⟩, ← hcv hrs, c.right_inv' hT]
    refine ⟨hT, ?_⟩
    rw [hf r hrO, ← hvr, c'.left_inv' hr's]
  refine ⟨hb0, max R₁ R₂, δ, hδ, K, fun a ha haR => ?_⟩
  obtain ⟨hT, hΦa⟩ := hsame a ha ((le_max_right _ _).trans_lt haR)
  obtain ⟨hT', hs', hg1, hg2⟩ := hK a ha ((le_max_left _ _).trans_lt haR)
  have hev : g =ᶠ[𝓝[HeegaardFloer.strip] a]
      fun a => b' (u' (c'.invFun (Complex.equivRealProdCLM.symm a))) := by
    filter_upwards [inter_mem_nhdsWithin HeegaardFloer.strip
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
        {z : ℝ × ℝ | max R₁ R₂ < ε * z.2} ∈ 𝓝 a)] with z hz
    exact congrArg b' (hsame z hz.1 ((le_max_right _ _).trans_lt hz.2)).2
  refine ⟨hT, hΦa ▸ hs', ?_, ?_, ?_⟩
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
    obtain ⟨hs, -⟩ := h'.reading_equation hJ' c' hcd'
      (b'.mem_maximalAtlas_of_contMDiffOn hb'.smooth hb'.smooth_symm)
    have hmem : ∀ z ∈ HeegaardFloer.strip, max R₁ R₂ < ε * z.2 →
        Complex.equivRealProdCLM.symm z ∈ c'.target ∧
          c'.invFun (Complex.equivRealProdCLM.symm z) ∉ E' ∧
          u' (c'.invFun (Complex.equivRealProdCLM.symm z)) ∈ b'.source := fun z hz hzR => by
      obtain ⟨h1, h2, -⟩ := hK z hz ((le_max_left _ _).trans_lt hzR)
      exact ⟨h1, fun hE => hb'.puncture_notMem ((h'.eq_puncture_iff _).2 hE ▸ h2), h2⟩
    refine (((hs a (hmem a ha haR))).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq hev
      (congrArg b' hΦa)
    exact mem_of_superset (inter_mem_nhdsWithin _
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds haR :
        {z : ℝ × ℝ | max R₁ R₂ < ε * z.2} ∈ 𝓝 a)) fun z hz => hmem z hz.1 hz.2
  · show ‖b' (f _)‖ ≤ _
    rw [hΦa]
    exact hg1
  · rw [hev.fderivWithin_eq_of_mem ha]
    exact hg2

end BorderedFloer.Isotopy
