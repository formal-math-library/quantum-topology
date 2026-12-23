/-
Strips with one pole do not come from a common point of lowest degree.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCompact
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleHeights
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PolePhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PuncturedStrips

/-!
# Poles and the lowest degree

Let a strip with one pole run from a common point of lowest degree, in a manifold that the strip
leaves only at the pole, or not at all.  In the extension it is a disc, of index at most two with
the pole and at most zero without it.  So for a generic phase and place of the pole there is none.

## Main results

* `SeidelSmith.ae_forall_eq_of_tendsto`: strips without a point from a point of lowest degree.
* `SeidelSmith.ae_forall_ne_of_isPoleStrip`: **no pole comes from there**.
-/

open Set Filter Function HeegaardFloer FloerAnalysis Metric MeasureTheory SymplecticKhovanov
open FloerAnalysis.GLUB (stripBot stripTop)
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold.IsChartExtension (restrictPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [T2Space X] [SecondCountableTopology X] {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] {j : Z → X}
  (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {Tα Tβ : Set Z}
  (hT : IsStraightPair (d := d) Tα Tβ) (hfin : (Tα ∩ Tβ).Finite)
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hK : IsTamedPath (j '' Tα) (j '' Tβ) K)
  (hreg : ∀ x y u, IsDiscBetween (j '' Tα) (j '' Tβ) K x y u → (∃ z z', u z ≠ u z') →
    IsRegularDisc p K (j '' Tα) (j '' Tβ) x y u)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  {ν : Z → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : Z → ℝ}
  (hν : StripIndex.IsPhasedPair ν Tα Tβ gα gβ) {deg : Z → ℤ}
  (hdeg : ∀ z ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
    StripIndex.IsEndBasis Tα Tβ z B θ ∧ StripIndex.degree gα gβ θ z = deg z)
  {O : Set X} {f : X → ℂ} (hf : IsPoleFunction K O f) (hfj : ∀ x, x ∈ O ∧ f x = 0 ↔ x ∉ range j)
  (hpoles : ∀ (u : ℝ × ℝ → X) (a r : ℂ), ContinuousAt u (Complex.equivRealProdCLM a) →
    HasResidue O f u a r → StripIndex.HasPoles (range j)ᶜ (extend j ν 0) u
      {Complex.equivRealProdCLM a})
  {q₀ : Z} (hq₀ : q₀ ∈ Tα ∩ Tβ) (hmin : ∀ q ∈ Tα ∩ Tβ, deg q₀ ≤ deg q)

include hj hT hfin hK hreg hI hν hdeg hf hfj hpoles hq₀ hmin in
/-- **Strips from a point of lowest degree.** -/
theorem ae_forall_eq_of_tendsto (hp : 2 < p) (hp' : p ≠ ⊤) {Q : Set (ℂ × ℝ)} (hQ : IsOpen Q)
    {θ : ℂ × ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ Q) :
    ∀ᵐ c : ℝ × ℝ, c.2 ∈ Ioo (0 : ℝ) 1 → ∀ (v : ℝ × ℝ → Z) (x : X) (q : Z),
      IsStripSolution Tβ Tα (fun z => restrictPath j K z.1) (univ \ {(c.2, 0)}) v →
      q ∈ Tα ∩ Tβ → Tendsto v stripBot (𝓝 q₀) → Tendsto v stripTop (𝓝 q) →
      Tendsto (j ∘ v) (𝓝[≠] (c.2, 0)) (𝓝 x) →
      (x ∈ range j → x = j q₀) ∧ ∀ r, r ≠ 0 → x ∉ range j →
        HasDerivAt (fun z => f (update (j ∘ v) (c.2, 0) x (Complex.equivRealProdCLM z))) r⁻¹ c.2 →
          (r, c.2) ∈ Q → θ (r, c.2) ≠ c.1 := by
  have hT' := hj.isStraightPair_image hT
  have hfred : HasFredholmDiscs p (j '' Tα) (j '' Tβ) K := hT'.hasFredholmDiscs hK hp hp' hI
    fun z hz => hT'.exists_isEndBasis hK hz
  have hmem : ∀ q ∈ Tα ∩ Tβ, j q ∈ j '' Tα ∩ j '' Tβ := fun q hq =>
    ⟨mem_image_of_mem j hq.1, mem_image_of_mem j hq.2⟩
  have hne : ∀ x y u, IsDiscBetween (j '' Tα) (j '' Tβ) K x y u → ∀ z, stripForm u z ≠ x →
      ∃ z z', u z ≠ u z' := fun x y u hu z hz =>
    by
      by_contra! h
      refine hz ?_
      rw [stripForm, diskExtension]
      split_ifs with h'
      · exact (h _ ⟨-Complex.I, by simp⟩).trans (hu.isWhitneyDisk.1 _ rfl)
      · exact (h _ ⟨-Complex.I, by simp⟩).trans (hu.isWhitneyDisk.1 _ rfl)
  have h1 : ∀ q ∈ Tα ∩ Tβ, ∀ᵐ c : ℝ × ℝ, ∀ w a r,
      IsDiscBetween (j '' Tα) (j '' Tβ) K (j q₀) (j q) w → HasResidue O f (stripForm w) a r →
        (r, a.re) ∈ Q → θ (r, a.re) = c.1 → a.re ≠ c.2 := fun q hq => by
    refine hf.ae_forall_re_ne hp hp' hT' hK hfred (fun h => (hfj _).1 h (mem_range_self _))
      (fun h => (hfj _).1 h (mem_range_self _)) (fun w a r hw hr => ?_) hQ hθ
    have ha := ((hr.eq_zero_iff a (Ioo_subset_Icc_self hr.re_mem)).2 rfl)
    have hcont : ContinuousAt (stripForm w) (Complex.equivRealProdCLM a) :=
      (StripDisc.continuousOn_stripForm w).continuousAt (Icc_prod_univ_mem_nhds
        ⟨hr.re_mem, mem_univ _⟩)
    have hreg' := hreg _ _ w hw (hne _ _ w hw _ fun h => (hfj _).1 ha (h ▸ mem_range_self q₀))
    obtain ⟨n, hn, hn'⟩ := exists_isRegularOfIndex_image hj hT hK hI hν hdeg hq₀ hq
      (hpoles _ _ _ hcont hr) hp hp' hw hreg'
    refine ⟨hreg', n, ?_, hn'⟩
    have := hmin q hq
    rw [Multiset.card_singleton] at hn
    omega
  filter_upwards [(ae_ball_iff hfin.countable).2 h1] with c hc hc2 v x q hv hq hbot htop hx
  obtain ⟨u, hu, huv⟩ := hT'.exists_isDiscBetween hK (z₀ := (c.2, 0)) ⟨hc2, mem_univ _⟩
    (hj.isStripSolution hv) hx (hmem q₀ hq₀) (hmem q hq)
    ((hj.isOpenEmbedding.continuous.tendsto _).comp hbot)
    ((hj.isOpenEmbedding.continuous.tendsto _).comp htop)
  have hux : stripForm u (c.2, 0) = x := by
    rw [huv _ ⟨Ioo_subset_Icc_self hc2, mem_univ _⟩, update_self]
  refine ⟨fun hxj => ?_, fun r hr hxj hfx hrQ hθr => ?_⟩
  · by_contra hxq
    have hne' := hne _ _ u hu (c.2, 0) fun h => hxq (hux.symm.trans h)
    have hP : StripIndex.HasPoles (range j)ᶜ (extend j ν 0) (stripForm u) ∅ := by
      refine ⟨by simp, fun z hz hzj => absurd ?_ hzj, by simp⟩
      rw [huv z ⟨hz.1, mem_univ _⟩, update_apply]
      split_ifs
      · exact hxj
      · exact mem_range_self _
    obtain ⟨n, hn, hn'⟩ := exists_isRegularOfIndex_image hj hT hK hI hν hdeg hq₀ hq hP hp hp' hu
      (hreg _ _ u hu hne')
    have h2 := hT'.pos_of_isRegularOfIndex hK hp hp' hfred hu hn' hne'
    have h3 := hmin q hq
    rw [Multiset.empty_eq_zero, Multiset.card_zero] at hn
    omega
  · refine hc q hq u c.2 r hu ⟨by simpa using hc2, fun z hz => ?_, hr, ?_⟩ (by simpa using hrQ)
      (by simpa using hθr) (by simp)
    · refine (hfj _).trans ?_
      rw [huv _ ⟨hz, mem_univ _⟩]
      by_cases h : z = c.2
      · rw [h, show Complex.equivRealProdCLM (c.2 : ℂ) = (c.2, 0) from rfl, update_self]
        exact iff_of_true hxj rfl
      · have h1 : Complex.equivRealProdCLM z ≠ (c.2, 0) := fun h' =>
          h (Complex.equivRealProdCLM.injective h')
        rw [update_of_ne h1]
        exact iff_of_false (not_not.2 (mem_range_self _)) h
    · refine hfx.congr_of_eventuallyEq ?_
      filter_upwards [(Complex.continuous_re.tendsto (c.2 : ℂ)).eventually
        (Ioo_mem_nhds hc2.1 hc2.2)] with z hz
      exact congrArg f (huv _ ⟨Ioo_subset_Icc_self hz, mem_univ _⟩)

/-- A map of the strip with a limit at one end. -/
theorem tendsto_stripBot {W : Type*} [NormedAddCommGroup W] {e : Z → W}
    (he : Topology.IsEmbedding e) {v : ℝ × ℝ → Z} {q : Z}
    (h : ∀ ε > 0, ∃ T : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-T), dist (e (v z)) (e q) < ε) :
    Tendsto v stripBot (𝓝 q) := by
  refine he.tendsto_nhds_iff.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨T, hT⟩ := h ε hε
  rw [stripBot, eventually_inf_principal]
  filter_upwards [preimage_mem_comap (Iic_mem_atBot (-T))] with z hz hz'
  exact hT z ⟨hz'.1, hz⟩

/-- The same at the other end. -/
theorem tendsto_stripTop {W : Type*} [NormedAddCommGroup W] {e : Z → W}
    (he : Topology.IsEmbedding e) {v : ℝ × ℝ → Z} {q : Z}
    (h : ∀ ε > 0, ∃ T : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici T, dist (e (v z)) (e q) < ε) :
    Tendsto v stripTop (𝓝 q) := by
  refine he.tendsto_nhds_iff.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨T, hT⟩ := h ε hε
  rw [stripTop, eventually_inf_principal]
  filter_upwards [preimage_mem_comap (Ici_mem_atTop T)] with z hz hz'
  exact hT z ⟨hz'.1, hz⟩

include hj hT hfin hK hreg hI hν hdeg hf hfj hpoles hq₀ hmin in
/-- **No pole comes from a point of lowest degree**, for a generic phase and place. -/
theorem ae_forall_ne_of_isPoleStrip (hp : 2 < p) (hp' : p ≠ ⊤) {W F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℝ W] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {e : Z → W} {ϑ : W → W →L[ℝ] ℝ} {kα kβ : W → ℝ} {B : Set Z}
    (hL : IsConfinedPair Tα Tβ (restrictPath j K) e ϑ kα kβ B)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : Z) (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x), a ≠ 0 →
      0 < taming e ϑ (restrictPath j K s x) a) {ℓ : W →L[ℂ] F} {D : ℂ → W → F → Prop}
    (hD : ∀ (v : ℂ → Z) (a : ℂ) (r : W) (b : F) (ρ : ℝ) (s : ℂ), 0 < ρ →
      DifferentiableOn ℂ (e ∘ v) (ball a ρ \ {a}) → HasSimplePole ℓ (e ∘ v) a r b → D s r b →
        (s = 0 → ∃ x ≠ q₀, Tendsto v (𝓝[≠] a) (𝓝 x)) ∧ (s ≠ 0 → ∃ x ∉ range j,
          Tendsto (j ∘ v) (𝓝[≠] a) (𝓝 x) ∧ HasDerivAt (fun z => f (update (j ∘ v) a x z)) s⁻¹ a))
    {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t ∈ Ioo (0 : ℝ) 1, w t ≠ 0) :
    ∀ᵐ c : ℝ × ℝ, c.2 ∈ Ioo (0 : ℝ) 1 → ∀ (ρ R A : ℝ) (r : W) (b : F) (v : ℝ × ℝ → Z) (s : ℂ)
      (x : ℝ), 0 < ρ → IsPoleStrip Tα Tβ (restrictPath j K) e ℓ ρ R A univ c.2 r b v → D s r b →
      0 ≤ x → s * w c.2 = x * (1 + c.1 * Complex.I) → ∀ q : Z, (∀ ε > 0, ∃ T : ℝ,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-T), dist (e (v z)) (e q) < ε) → q ≠ q₀ := by
  set Q : Set (ℂ × ℝ) := {q | 0 < (q.1 * w q.2).re} with hQ
  have hQo : IsOpen Q := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_fst.mul (hw.continuous.comp continuous_snd)))
  have hθ : ContDiffOn ℝ ∞ (fun q : ℂ × ℝ => (q.1 * w q.2).im / (q.1 * w q.2).re) Q := by
    have h1 : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * w q.2 :=
      contDiff_fst.mul (hw.comp contDiff_snd)
    exact (Complex.imCLM.contDiff.comp h1).contDiffOn.div
      (Complex.reCLM.contDiff.comp h1).contDiffOn fun q hq => ne_of_gt hq
  filter_upwards [ae_forall_eq_of_tendsto hj hT hfin hK hreg hI hν hdeg hf hfj hpoles hq₀ hmin hp
    hp' hQo hθ] with c hc hc2 ρ R A r b v s x hρ hv hs hx hsw q hq hqq
  subst hqq
  obtain ⟨q', hq', htop⟩ := hv.exists_end hL htame (σ := 1) (Or.inl rfl)
  have hemb := hL.isClosedEmbedding.isEmbedding
  have hsym : Tendsto Complex.equivRealProdCLM.symm (𝓝[≠] ((c.2, 0) : ℝ × ℝ))
      (𝓝[≠] (c.2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((Complex.equivRealProdCLM.symm.continuous.tendsto' _ _
      ?_).mono_left nhdsWithin_le_nhds), ?_⟩
    · exact Complex.equivRealProdCLM.symm_apply_eq.2 rfl
    · filter_upwards [self_mem_nhdsWithin] with z hz h
      exact hz (Complex.equivRealProdCLM.symm_apply_eq.1 h)
  have hsub : ball (c.2 : ℂ) (min ρ (min c.2 (1 - c.2))) ⊆
      ball (c.2 : ℂ) ρ ∩ Complex.re ⁻¹' Ioo 0 1 := fun z hz => by
    have h1 : |z.re - c.2| < min c.2 (1 - c.2) :=
      (Complex.abs_re_le_norm (z - c.2)).trans_lt
        ((mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)) |>.trans_eq' (by simp)
    rw [lt_min_iff, abs_lt, abs_lt] at h1
    exact ⟨ball_subset_ball (min_le_left _ _) hz, by linarith [h1.1.1], by linarith [h1.2.2]⟩
  obtain ⟨h0, h1⟩ := hD (v ∘ Complex.equivRealProdCLM) c.2 r b (min ρ (min c.2 (1 - c.2))) s
    (lt_min hρ (lt_min hc2.1 (sub_pos.2 hc2.2)))
    (hv.differentiableOn.mono fun z hz => ⟨hsub hz.1, hz.2⟩) hv.hasSimplePole hs
  have hsol := hv.isStripSolution
  rw [univ_prod_univ] at hsol
  have hbot := tendsto_stripBot hemb hq
  have htop' := tendsto_stripTop hemb (v := v) (q := q') fun ε hε => by
    obtain ⟨T, hT⟩ := htop ε hε
    exact ⟨T, fun z hz => hT z ⟨hz.1, by simpa [halfLine] using hz.2⟩⟩
  by_cases hs0 : s = 0
  · obtain ⟨y, hy, hvy⟩ := h0 hs0
    exact hy (hj.isOpenEmbedding.injective ((hc hc2 v (j y) q' hsol hq' hbot htop'
      ((hj.isOpenEmbedding.continuous.tendsto y).comp (by simpa [comp_def] using hvy.comp hsym))).1
        (mem_range_self y)))
  · obtain ⟨y, hy, hvy, hfy⟩ := h1 hs0
    have hre : (s * w c.2).re = x := by simp [hsw]
    have him : (s * w c.2).im = x * c.1 := by simp [hsw]
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [hs0, hw0 _ hc2] at hsw
    refine (hc hc2 v y q' hsol hq' hbot htop' (by simpa [comp_def] using hvy.comp hsym)).2 s hs0 hy
      ?_ ?_ ?_
    · convert hfy using 3 with z
      exact congrFun (update_comp_eq_of_injective (j ∘ v) Complex.equivRealProdCLM.injective
        (c.2 : ℂ) y) z
    · exact (lt_of_le_of_ne hx hx0.symm).trans_eq hre.symm
    · simp only [hre, him]
      exact mul_div_cancel_left₀ _ hx0

end SeidelSmith
