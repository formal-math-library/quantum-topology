/-
The cokernel of the derivative of a model near a twisted curve along the components of the curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCokernel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Cokernel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelTests

/-!
# The cokernel of a model near a twisted curve

Over a component of the source on which the surface projection of a twisted curve is not constant,
a functional on glued values kills the test maps if it kills the derivative of the glued equation in
the sections and in every direction of perturbation.  The change of the equation in a direction is
that of the moving map, carried back by the twist, and the moving map is a curve inside.

## Main results

* `BorderedFloer.Isotopy.CurveModel.eq_zero_of_component`: components that are not constant.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open BorderedRiemannSurface
open Complex (I)

open private fibreInverse_facts vanishesNear_transport from
  Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelCokernel

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Linear

/-- The inverse derivative of a twist along continuous maps is continuous in charts. -/
private theorem Twist.continuousOn_derivInv {k : ℕ} {Z : PointedMatchedCircle k}
    {H : AnalyticBorderedDiagram Z} (T : Twist H) {c b : OpenPartialHomeomorph H.Surface ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) {O : Set ℂ} {w : ℂ → ℂ}
    {a U : ℂ → H.Surface} (hw : ContinuousOn w O) (hU : ContinuousOn U O)
    (hUT : ∀ z ∈ O, U z = T (w z) (a z)) (hac : MapsTo a O c.source) (hUb : MapsTo U O b.source) :
    ContinuousOn (fun z => ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (a z)).comp
      (T.derivInv (w z) (a z))).comp
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) b.symm (b (U z)))) O := by
  have hinv : ∀ z ∈ O, T.symm (w z) (b.symm (b (U z))) = a z := fun z hz => by
    rw [b.left_inv (hUb hz), hUT z hz]
    exact T.inv_toFun _ _
  have hmem : ∀ z ∈ O, (w z, b (U z)) ∈ T.symm.readingDomain b c := fun z hz =>
    ⟨b.map_source (hUb hz), by rw [hinv z hz]; exact hac hz⟩
  refine ((T.symm.contDiffOn_readingDeriv hb hc).1.continuousOn.comp
    (hw.prodMk (b.continuousOn.comp hU hUb)) hmem).congr fun z hz =>
      ContinuousLinearMap.ext fun y => ?_
  refine Eq.trans ?_ (T.symm.readingFibre_apply hb hc (hmem z hz) y).symm
  have key : ∀ x, x = T (w z) (a z) → ∀ y : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (a z) (T.derivInv (w z) (a z) y) : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (T.symm (w z) x) (T.symm.deriv (w z) x y) : ℂ) := by
    rintro x rfl y
    have key' : ∀ x, x = a z → ∀ y : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (a z) y : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c x y : ℂ) := by
      rintro x rfl y
      rfl
    exact key' _ (T.inv_toFun _ _) _
  exact key _ ((b.left_inv (hUb hz)).trans (hUT z hz)) _

namespace CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  {Js : H.StructureFamily} {g₁ g₂ : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {η : Fin M.cover.size → TR.StripSections 1 p}
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure η))
  (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈
    H.structuresSplitOver V) (h : IsSimpleCurve H Js g₁ g₂ ρs Pm Pp E u v) (hJp : J p₀ = Js)
  (hη : ∀ i, IsSmoothDecaying (CR.rep (η i)))
  {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ M.radius)
  (hchange : ∀ i j, ∀ q ∈ (M.cover.chart i).source ∩ (M.cover.chart j).source, q ∉ E →
    ∀ w : Fin 1 → ℂ, ‖w‖ < δ →
      M.point j q (M.cover.frameChange M.centre j i q w) = M.point i q w)
  (hsmall : ∀ l x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η l) x‖ ≤ δ / 2)
  (hcurve : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
    (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) x) =
      u (chartPoint (M.cover.chart i) x))

include hv hbd hK hp' hδ hδr hsmall in
/-- On a part where the cut-off function is not zero the leading coefficient squares to minus
one. -/
private theorem linLead_sq (q₀ : X) (i : Fin M.cover.size) {z : ℂ}
    (hz : z ∈ M.componentPart q₀ i) (w : Fin 1 → ℂ) :
    TR.linLead (M.lead i) (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
      (Complex.equivRealProdCLM z)
      (TR.linLead (M.lead i) (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
        (Complex.equivRealProdCLM z) w) = -w := by
  obtain ⟨hxs, hq, hqE⟩ := M.of_mem_offEast hz.1.1
  set q := chartPoint (M.cover.chart i) (Complex.equivRealProdCLM z)
  have hxq : Complex.equivRealProdCLM ((M.cover.chart i).toFun q) = Complex.equivRealProdCLM z := by
    rw [(M.chartPoint_mem hxs).2, ContinuousLinearEquiv.apply_symm_apply]
  have hpq : CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i)
      (Complex.equivRealProdCLM z) = M.cover.patch (M.cover.frameChange M.centre) η i q := by
    rw [← hxq]
    exact M.patch_eq_rep hv hp' (M.isFrame hbd hv) η hq (subset_tsupport _ hz.1.2)
  have hw : ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius := by
    rw [← hpq]
    exact (hsmall i _).trans_lt (by linarith)
  have hlead : TR.linLead (M.lead i) (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
      (Complex.equivRealProdCLM z) = M.valueStructure η i q := by
    rw [TR.linLead, readAt_apply, hpq, ← hxq]
    exact M.lead_eq_valueStructure hv hq hqE (by rw [hxq]; exact (M.cutoff_eq_one hxs hz.1.2).1) hw
  rw [hlead]
  exact hK.sq i q ⟨hq, hqE⟩ w

include hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall hcurve in
/-- **Components that are not constant.**  A functional that kills the derivative of the glued
equation in the sections and in every direction of perturbation kills the test maps over a
component on which the surface projection of the curve is not constant. -/
theorem eq_zero_of_component [FiniteDimensional ℝ P] (hV : closure V ⊆ H.endChart.source)
    (hL' : M.cover.IsFrame (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure η)))
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    (hΛσ : ∀ σ : (M.cover.system hv (M.isFrame hbd hv)).sections p,
      Λ (fderiv ℝ (gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL') M.lead
        M.zero) (M.base, η) (0, σ.1)) = 0)
    (K : H.structuresSplitOver V) (hKp : K.1 = J p₀)
    (hΛY : ∀ Y : DirectionOf H.1 V, Λ (M.directionValue (M.cover.reading hv (M.isFrame hbd hv))
      (M.cover.gluing hv hL') Y K ((0 : M.data.Parameter), η)) = 0)
    {q₀ : X} (hq₀ : q₀ ∈ Pm) (hne : ¬∀ᶠ q in 𝓝 q₀, u q = u q₀)
    (j : Fin M.cover.size) (f : continuousTests (Fin 1 → ℂ) (M.componentPart q₀ j)) :
    Λ (combineValue (M.cover.system hv hL').glue p
      (Pi.single j (testValue p (M.componentPart q₀ j) f))) = 0 := by
  let T : ∀ _ : Fin M.cover.size, Lp (Fin 1 → ℂ) p (volume.restrict strip) →L[ℝ] ℝ := fun i =>
    Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
      (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) i))
  let l : ∀ i, continuousTests (Fin 1 → ℂ) (M.componentPart q₀ i) →ₗ[ℝ] ℝ := fun i =>
    (T i).toLinearMap.comp (testValue p (M.componentPart q₀ i))
  have hz := M.mem_domain_of_small hv hbd hδ hδr hsmall
  have hΦ := fibreInverse_facts M.toCurveModel hv hbd hδ hδr hsmall q₀
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => h.punctures.2.1 (.inr hq)
  suffices hl0 : l j = 0 from DFunLike.congr_fun hl0 f
  have hpe : ((p.toNNReal : ℝ≥0) : ℝ≥0∞) = p := ENNReal.coe_toNNReal hp'
  set U := H.moving Pm Pp u v
  obtain ⟨hinj, hdouble, hbound⟩ := h.moving_facts hV
  have hq : ∀ i, ∀ z ∈ M.componentPart q₀ i,
      (M.cover.chart i).invFun z ∈ (M.cover.chart i).source ∧
        (M.cover.chart i).invFun z ∉ Pm ∪ Pp := fun i z hzi => by
    have h1 := (M.cover.chart i).map_target' ((M.cover.chart i).isOpen_inner.2
      (M.componentPart_subset q₀ i hzi))
    exact ⟨h1, disjoint_left.1 (M.cover.disjoint_source i) h1⟩
  have hqc : ∀ i, MapsTo (fun z => u ((M.cover.chart i).invFun z)) (M.componentPart q₀ i)
      (M.cover.readingChart i).source := fun i z hzi =>
    M.cover.mapsTo_readingChart i (M.cover.mem_nbhd (hq i z hzi).1)
  have hca : ∀ i, M.cover.readingChart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface := fun i =>
    (M.cover.readingChart i).mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  have hnU : ¬∀ᶠ q in 𝓝 q₀, U q = U q₀ := fun hc => hne (by
    have h0 : U =ᶠ[𝓝 q₀] u := h.moving_eventually_eq (.inl hq₀)
    filter_upwards [hc, h0] with q h1 h2
    rw [← h2, h1, h0.self_of_nhds])
  -- the change of the equation of the moving map, carried back to the curve
  let R : Fin M.cover.size → ℂ → ℂ →L[ℝ] ℂ := fun i z =>
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.cover.readingChart i)
      (u ((M.cover.chart i).invFun z))).comp
        (H.twist.derivInv (v ((M.cover.chart i).invFun z)) (u ((M.cover.chart i).invFun z)))
  refine ((h.isInsideCurve hJ).mono subset_union_left).eq_zero_of_directions hJ (C := H.boundSet V)
    (F := Fin 1 → ℂ) hinj hdouble (H.isClosed_boundSet V) subset_union_right hq₀ (hbound q₀ hq₀) hnU
    (fun i => M.cover.chart i) (fun i => M.isOpen_componentPart q₀ i)
    (fun i => M.componentPart_subset q₀ i) (fun i z hzi => hzi.2) ?_
    (Φ := fun i z => ((fderiv ℝ (M.fibre i (Complex.equivRealProdCLM z))
        (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i)
          (Complex.equivRealProdCLM z))).inverse.comp
            scalarEquiv.symm.toContinuousLinearMap).comp (R i z)) (fun i b hb => ?_)
    (fun i z hzi => ((hΦ i).2 z hzi).1.comp ?_)
    (a := fun i z => TR.linLead (M.lead i)
      (readAt (M.cover.reading hv (M.isFrame hbd hv)) i (M.base, η))
      (Complex.equivRealProdCLM z))
    (B := fun i z => M.operatorZero hv hbd η i (Complex.equivRealProdCLM z))
    (fun i => ?_) (fun i z hzi => M.linLead_sq hv hbd hK hp' hδ hδr hsmall q₀ i hzi) (fun i => ?_)
    (p := p.toNNReal) ?_ (M := fun i => ‖T i‖) (fun i => norm_nonneg _) (l := l) ?_ ?_ ?_ ?_ j
  · -- the charts cover the component
    rintro q ⟨hqc, hqi⟩
    obtain ⟨i, hi⟩ : ∃ i, M.cover.psi i q ≠ 0 := by
      by_contra hall
      push Not at hall
      simpa [hall] using M.cover.sum_plateau_mul_psi q
    have hnb : q ∉ (𝓡∂ 2).boundary X := by
      rw [← (𝓡∂ 2).compl_boundary] at hqi
      exact hqi
    have hqs : q ∈ (M.cover.chart i).source := by
      rw [M.cover.source_eq]
      exact ⟨M.cover.psi_subset i (subset_tsupport _ hi),
        fun hq => hnb (h.punctures.2.1 (.inl hq))⟩
    refine mem_iUnion.2 ⟨i, (M.cover.chart i).toFun q, ⟨?_, ?_⟩, (M.cover.chart i).left_inv' hqs⟩
    · refine M.mem_weightPart hEb ?_ ?_ ?_
      · have hop : (M.cover.chart i).toFun q ∈ StripCover.openStrip := by
          by_contra hno
          exact hnb (((M.cover.chart i).mem_boundary_iff q hqs).2 hno)
        exact mem_interior_strip_iff.2 (by
          simpa [StripCover.openStrip, complexStrip] using hop)
      · rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (M.cover.chart i).map_source' hqs
      · rwa [M.chartPoint_coord hqs]
    · rw [mem_preimage, (M.cover.chart i).left_inv' hqs]
      exact hqc
  · have hcont : ContinuousOn (M.cover.chart i).invFun
        (M.componentPart q₀ i ∩ (U ∘ (M.cover.chart i).invFun) ⁻¹' b.source) :=
      (M.cover.chart i).continuousOn_invFun.mono fun z hzi =>
        (M.cover.chart i).isOpen_inner.2 (M.componentPart_subset q₀ i hzi.1)
    exact ((hΦ i).1.mono inter_subset_left).clm_comp (H.twist.continuousOn_derivInv (hca i) hb
      (h.continuous.2.comp hcont fun z hzi => (hq i z hzi.1).2)
      (h.continuous_moving.comp_continuousOn hcont)
      (fun z hzi => TwistedDiagram.moving_of_notMem (hq i z hzi.1).2)
      ((hqc i).mono_left inter_subset_left) fun z hzi => hzi.2)
  · intro w
    obtain ⟨w', hw'⟩ := (mdifferentiable_of_mem_maximalAtlas (hca i)).mfderiv_surjective
      (hqc i hzi) w
    refine ⟨H.twist.deriv (v ((M.cover.chart i).invFun z)) (u ((M.cover.chart i).invFun z)) w', ?_⟩
    refine Eq.trans ?_ hw'
    exact congrArg _ (H.twist.derivInv_deriv _ _ _)
  · refine (((M.isSmoothStripCoeff i).contDiffOn_lead).comp (f := fun z =>
      (Complex.equivRealProdCLM z, (M.base, CR.rep (combine (M.cover.reading hv
        (M.isFrame hbd hv)) p η i) (Complex.equivRealProdCLM z)))) ?_ fun z hzi =>
      ⟨interior_subset hzi.1.1.1.1, M.isOpen_domain.2,
        mem_ball_zero_iff.2 ((hsmall i _).trans_lt (by linarith))⟩).of_le (by simp)
    exact Complex.equivRealProdCLM.contDiff.contDiffOn.prodMk (contDiffOn_const.prodMk
      ((M.cover.isSmoothDecaying_reading hv (M.isFrame hbd hv) hp' hη i).smooth.comp
        Complex.equivRealProdCLM.contDiff.contDiffOn fun z hzi => interior_subset hzi.1.1.1.1))
  · obtain ⟨hd1, hd2⟩ := M.readingDeriv_facts hv hbd hη hp' i
    obtain ⟨-, hAc, -, -⟩ := (M.isSmoothStripCoeff i).linCoeff_props hp hp' (hz.2 i) hd1 hd2
    exact hAc.comp Complex.equivRealProdCLM.continuous.continuousOn
      fun z hzi => interior_subset hzi.1.1.1.1
  · rw [← ENNReal.coe_le_coe, hpe]
    exact hp.le
  · intro i g
    rw [hpe]
    exact ((T i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_testValue_le g) (norm_nonneg _))
  · intro i ξ hξ hξc hξs g hg
    obtain ⟨σ, hσ⟩ := M.exists_fderiv_eq_test hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange hsmall
      hcurve hL' i inter_subset_left hξ hξc hξs g fun z _ => hg z
    exact (congrArg Λ hσ.symm).trans (hΛσ σ)
  · exact fun i₁ i₂ z hz₁ z' hz₂ he => vanishesNear_transport M.toCurveModel hv hp' hL' Λ q₀
      (fun i g => rfl) hz₁ hz₂ he
  · intro i Y g hY hg
    refine (congrArg Λ (M.directionValue_eq_test hv hbd hK hp hp' hJ h hJp hη hδ hδr hchange
      hsmall hcurve hL' K hKp Y i inter_subset_left hY g fun z hzi => ?_).symm).trans (hΛY Y)
    intro q U' dI
    refine ((congrArg _ (hg z hzi)).trans (((hΦ i).2 z hzi).2 _)).trans ?_
    rw [show (K.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = Js from hKp.trans hJp]
    rfl

end CurveModel

end BorderedFloer.Isotopy
