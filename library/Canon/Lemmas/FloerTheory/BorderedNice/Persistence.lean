/-
The orbit of a regular curve of index one persists for the nearby structures.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.TwoStoryEnd
import Canon.Lemmas.FloerTheory.BorderedNice.Persistence.Arc
import Canon.Lemmas.FloerTheory.BorderedNice.Persistence.Line

/-!
# Persistence of a rigid orbit

At an embedded curve of index one whose kernels move by translation the equation of a regular
model is onto with a line as kernel.  So for every nearby structure the small zeros are one arc,
their tautological maps are all the maps of the class near that of the curve, and, as the
translations move such maps freely, these are one orbit.

## Main results

* `FloerTheory.BorderedNice.exists_nhds_eventually_orbit`: the persistence.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Function MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerTheory.BorderedNice

open BorderedFloer BorderedFloer.Strips BorderedFloer.Strips.Linear
  BorderedFloer.Strips.CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {x y : H.Generator} {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
/-- **Persistence.**  Near a tautological map of index one at which the kernels move by
translation, every nearby structure has tautological maps of the class, and any two of them are
translates of each other. -/
theorem exists_nhds_eventually_orbit (K₀ : H.structuresSplitOver V) (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (hindex : H.embeddedIndex x y n ρs = 1) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {w₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw₀ : w₀ ∈ tautMaps H (K₀.1 : H.StructureFamily) x y n ρs)
    (hmv : MovesByTranslation (fun K : H.structuresSplitOver V =>
      tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) p K₀ w₀) :
    ∃ O ∈ 𝓝 w₀, ∀ᶠ K : H.structuresSplitOver V in 𝓝 K₀,
      (tautMaps H (K.1 : H.StructureFamily) x y n ρs ∩ O).Nonempty ∧
      ∀ w ∈ tautMaps H (K.1 : H.StructureFamily) x y n ρs ∩ O,
        ∀ w' ∈ tautMaps H (K.1 : H.StructureFamily) x y n ρs ∩ O, ∃ τ, translate τ w = w' := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hne0 : H.embeddedIndex x y n ρs ≠ 0 := by norm_num [hindex]
  have hwne := exists_ne_of_mem_tautMaps hne0 hw₀
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩ := hw₀
  have := hc.source.1
  have := hc.source.2
  obtain ⟨hne, hg⟩ := (isSimpleCurve_of_isCurve hc).exists_notMem_bottom K₀.2 hw hwne
  obtain ⟨Va, hVa⟩ := Adjunction.exists_isAngularField H
  obtain ⟨es⟩ := nonempty_flatSystem (H := H)
  refine (exists_regularModel K₀ hV hVc es hVa hg hc hn hw hindex hne hp hp' hmv).elim
    fun _ h => (h.2 1 one_pos).elim fun ι h => h.elim fun iι h => h.elim fun M h =>
      h.elim fun t h => h.elim fun δ h => h.elim fun ξ h => h.elim fun hK h => ?_
  replace h := h.2.2
  have ht := h.1
  have hcen := h.2.1
  have hsep := h.2.2.1
  have hE := h.2.2.2.1
  have hord := h.2.2.2.2.1
  have hδ := h.2.2.2.2.2.2.2.1
  have hu := h.2.2.2.2.2.2.2.2.1
  have hpatch := h.2.2.2.2.2.2.2.2.2.2.1
  have hread := h.2.2.2.2.2.2.2.2.2.2.2.1
  have hKeq := h.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdom := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hzero := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsurj := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hker := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨η₀, hη₀, hclose⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hξ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hF := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear h
  have hv := (isSimpleCurve_of_isCurve hc).isStripMap
  have hbd := hc.boundary
  let hL := M.isFrame hbd hv
  have hL' := SourceCover.isFrame_valueFrame hv hL hK
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  -- the tautological maps of small families
  have hR := isEmbeddedReference_of_isCurve M.data hc hV K₀.2 rfl
  obtain ⟨N₁, hN₁, O₁, hO₁, Φ, hΦ, hΦc, hinj⟩ := M.exists_tautological_chartMap hv hbd hV hR
    (exists_centre_east hc hE) hsep hp hp' hδ hδ2 hread hu
  let Λ := sectionIncl (M.cover.system hv hL) p (ContinuousLinearMap.id ℝ M.data.Parameter)
  let z₀ : M.data.Parameter × (M.cover.system hv hL).sections p := (0, ξ)
  have hΛ : Λ z₀ = ((0 : M.data.Parameter), ξ.1) := by
    simp only [z₀, Λ, sectionIncl_apply, map_zero]
  have hΛi : Injective Λ := fun a b hab => by
    simp only [Λ, sectionIncl_apply, ContinuousLinearMap.id_apply] at hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    exact Prod.ext h1 (Subtype.ext h2)
  have hΦ₀ : Φ (Λ z₀) = w₀ := by
    rw [hΛ]
    have h0 : IsTautological H Pm Pp u v (Φ (0, ξ.1)) := by
      simpa only [hu, DeformationData.deform_zero] using hΦ _ (mem_of_mem_nhds hO₁)
    exact h0.unique hw
  let F := M.structureEquation hv hL hL' hp' (ContinuousLinearMap.id ℝ M.data.Parameter)
  -- the small zeros are curves of the class
  have hgood : ∀ᶠ a : H.structuresSplitOver V ×
      (M.data.Parameter × (M.cover.system hv hL).sections p) in 𝓝 (K₀, z₀),
      Λ a.2 ∈ O₁ ∧ (F a.1 a.2 = 0 → M.SolvesPathEquations hv hbd a.1.1 (Λ a.2) ∧
        Φ (Λ a.2) ∈ tautMaps H (a.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) := by
    have hT : Tendsto (fun a : H.structuresSplitOver V ×
        (M.data.Parameter × (M.cover.system hv hL).sections p) => (a.1, Λ a.2))
        (𝓝 (K₀, z₀)) (𝓝 (K₀, ((0 : M.data.Parameter), ξ.1))) :=
      hΛ ▸ (continuous_fst.prodMk (Λ.continuous.comp continuous_snd)).tendsto (K₀, z₀)
    filter_upwards [hT.eventually (M.eventually_mem_tautMaps_of_solves hc hn hw hV hR hp hp' hδ hδ2
        hread hu hO₁ hΦ hΦc),
      hT.eventually (M.eventually_gluedMap_path_eq_zero_iff hv hbd hp hp' hδ hδ2 hread hK hKeq),
      hT.eventually ((continuous_snd.tendsto _).eventually hO₁)] with a hm hb ha
    refine ⟨ha, fun h0 => ?_⟩
    have h1 := hb.1 ((M.coe_structureEquation (hv := hv) (hL := hL) (hL' := hL') (hp' := hp')
      (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) a.1 a.2).symm.trans
        (congrArg Subtype.val h0))
    exact ⟨h1, hm h1⟩
  obtain ⟨N₂, hN₂, B, hB, hNB⟩ := mem_nhds_prod_iff.1 hgood
  obtain ⟨ε, hε, hεB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hB
  -- the line of zeros
  let : CompleteSpace ((M.cover.system hv hL).sections p) :=
    (M.cover.system hv hL).completeSpace_sections hp hp'
  let : CompleteSpace ((M.cover.system hv hL').values p) :=
    (M.cover.system hv hL').completeSpace_values (p := p) hp'
  obtain ⟨r₀, hr₀, -, hFc, hDc⟩ := exists_ball_sectionMap hp hp'
    (M.cover.isProduct_glue hv hL') isOpen_univ M.isOpen_params.2.2.1
    M.isContinuousStripFamily_structures hdom
  have hline := exists_line_of_zeros (F := F)
    (D := M.structureDeriv hv hL hL' hp' (ContinuousLinearMap.id ℝ M.data.Parameter))
    (θ₀ := K₀) (w₀ := z₀)
    (((continuous_snd.tendsto (K₀, z₀)).eventually
      ((isOpen_structureDomain hp hp').eventually_mem hdom)).mono fun q hq =>
        hasFDerivAt_structureEquation hp q.1 hq)
    (hDc K₀ (mem_univ _) z₀ (mem_ball_self hr₀))
    (Metric.tendsto_nhds.2 fun e he => (hFc K₀ (mem_univ _) (e / 2) (half_pos he)).mono
      fun K hK' => by
        rw [dist_eq_norm]
        exact (hK' z₀ (mem_ball_self hr₀)).trans_lt (half_lt_self he))
    hzero hsurj hker
  obtain ⟨ψ, hψ⟩ := hline
  obtain ⟨r, ⟨hr, hrε⟩, σ, hσ, ζ, hζt, hζ⟩ := hψ ε hε
  let γ := fun (K : H.structuresSplitOver V) (s : ℝ) => Φ (Λ (ζ K s))
  have hγt : Tendsto (fun q : H.structuresSplitOver V × ℝ => γ q.1 q.2) (𝓝 (K₀, 0)) (𝓝 w₀) := by
    have h1 : ContinuousAt Φ (Λ z₀) := hΦc.continuousAt (hΛ ▸ hO₁)
    have h2 := h1.tendsto.comp ((Λ.continuous.tendsto z₀).comp hζt)
    rwa [hΦ₀] at h2
  -- maps of the class near that of the curve lie on the arc
  have : FiniteDimensional ℝ ((M.structureDeriv hv hL hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K₀ z₀).comp
        (ContinuousLinearMap.inr ℝ M.data.Parameter _)).ker := hF.finite_ker
  have hcover : ∀ σ' ∈ Ioc (0 : ℝ) σ, ∃ U, IsOpen U ∧ w₀ ∈ U ∧
      ∀ᶠ K : H.structuresSplitOver V in 𝓝 K₀,
      ∀ w ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs ∩ U,
        ∃ s ∈ Ioo (-σ') σ', γ K s = w := by
    intro σ' hσ'
    have hev := M.eventually_exists_nearby_zero hc hw hV hVa K₀.2 hord ht hcen hsep hE
      (half_pos hδ.pos) hη₀ hclose hp hp' hL' ξ hξ
      (by simpa [CurveModel.structureDomain, sectionIncl_apply] using hdom) _
      (fun θ => (M.coe_structureDeriv (hv := hv) (hL := hL) (hL' := hL') (hp' := hp')
        (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) hp K₀ hdom (0, θ)).trans
          (by simp [sectionIncl_apply]))
      hF.isClosed_range (r := min r (σ' / (‖ψ‖ + 1)))
      (lt_min hr (div_pos hσ'.1 (by positivity)))
    obtain ⟨N, hN, U, hU, hNU⟩ := mem_nhds_prod_iff.1 hev
    obtain ⟨U', hU'U, hU', hwU'⟩ := mem_nhds_iff.1 hU
    refine ⟨U', hU', hwU', ?_⟩
    filter_upwards [hN, hN₂, hζ] with K hKN hKN₂ hKζ w hwK
    obtain ⟨z, hz, hz0, hzw⟩ := hNU (mk_mem_prod hKN (hU'U hwK.2)) (mem_iUnion.2 ⟨n, hwK.1⟩)
    have hzr : z ∈ closedBall z₀ r :=
      ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hz)
    have hs : |ψ (z - z₀)| < σ' := by
      rw [← Real.norm_eq_abs]
      refine (ψ.le_opNorm _).trans_lt ?_
      have h1 : ‖z - z₀‖ < σ' / (‖ψ‖ + 1) :=
        (mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at h1
      linarith [norm_nonneg (z - z₀)]
    rw [abs_lt] at hs
    refine ⟨ψ (z - z₀), hs, ?_⟩
    have hFz : F K z = 0 := Subtype.ext ((M.coe_structureEquation (hv := hv) (hL := hL)
      (hL' := hL') (hp' := hp') (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) K z).trans
        (by simpa [sectionIncl_apply] using hz0))
    have hze : z = ζ K (ψ (z - z₀)) :=
      hKζ.2.2 z hzr _ ⟨by linarith [hσ'.2], by linarith [hσ'.2]⟩ hFz rfl
    have hΛz := (hNB (mk_mem_prod hKN₂ (hεB (closedBall_subset_closedBall hrε hzr)))).1
    show Φ (Λ (ζ K _)) = w
    rw [← hze]
    refine (hΦ _ hΛz).unique ?_
    simpa [Λ, sectionIncl_apply] using hzw
  obtain ⟨U₁, hU₁, hwU₁, hU₁c⟩ := hcover σ ⟨hσ, le_rfl⟩
  have h := hγt.eventually (hU₁.eventually_mem hwU₁)
  rw [nhds_prod_eq] at h
  obtain ⟨pK, hpK, pS, hpS, hKS⟩ := eventually_prod_iff.1 h
  obtain ⟨σ₂, hσ₂, hσ₂S⟩ := Metric.nhds_basis_ball.mem_iff.1 hpS
  obtain ⟨U, hU, hwU, hUc⟩ := hcover (min σ σ₂) ⟨lt_min hσ hσ₂, min_le_left _ _⟩
  refine ⟨U, hU.mem_nhds hwU, ?_⟩
  filter_upwards [hU₁c, hUc, hpK, hN₁, hN₂, hζ,
    (hγt.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually (hU.eventually_mem hwU)]
    with K hK₁ hK₂ hK₃ hK₄ hK₅ hKζ h0U
  have hin : ∀ s ∈ Icc (-σ) σ, Λ (ζ K s) ∈ O₁ ∧
      M.SolvesPathEquations hv hbd K.1 (Λ (ζ K s)) ∧
        γ K s ∈ tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs := fun s hs => by
    obtain ⟨h1, h2, -⟩ := hKζ.2.1 s hs
    have h3 := hNB (mk_mem_prod hK₅ (hεB (closedBall_subset_closedBall hrε h1)))
    exact ⟨h3.1, h3.2 h2⟩
  have hγc : ContinuousOn (γ K) (Icc (-σ) σ) :=
    hΦc.comp (Λ.continuous.comp_continuousOn hKζ.1) fun s hs => (hin s hs).1
  have hγi : InjOn (γ K) (Icc (-σ) σ) := fun s hs s' hs' he => by
    have h1 := hinj K hK₄ ⟨(hin s hs).1, (ζ K s).2.2, (hin s hs).2.1⟩
      ⟨(hin s' hs').1, (ζ K s').2.2, (hin s' hs').2.1⟩ he
    exact ((hKζ.2.1 s hs).2.2.symm.trans (congrArg (fun z => ψ (z - z₀)) (hΛi h1))).trans
      (hKζ.2.1 s' hs').2.2
  refine ⟨⟨γ K 0, (hin 0 ⟨(neg_lt_zero.2 hσ).le, hσ.le⟩).2.2, h0U⟩, fun w hw' w' hw'' => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hK₂ w hw'
  obtain ⟨s', hs', rfl⟩ := hK₂ w' hw''
  refine exists_translate_eq_of_arc (fun τ a ha => translate_mem_tautMaps τ a ha)
    (fun a ha => exists_ne_of_mem_tautMaps hne0 ha) hγc hγi (fun r hr => (hin r hr).2.2) hU₁
    (fun a ha => ?_) (fun r hr => ⟨?_, ?_⟩) (fun r hr => hKS hK₃ (hσ₂S ?_)) hs hs'
  · obtain ⟨r, hr, he⟩ := hK₁ a ha
    exact ⟨r, Ioo_subset_Icc_self hr, he⟩
  · linarith [hr.1, min_le_left σ σ₂]
  · linarith [hr.2, min_le_left σ σ₂]
  · rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hr.1, min_le_right σ σ₂], by linarith [hr.2, min_le_right σ σ₂]⟩

end FloerTheory.BorderedNice
