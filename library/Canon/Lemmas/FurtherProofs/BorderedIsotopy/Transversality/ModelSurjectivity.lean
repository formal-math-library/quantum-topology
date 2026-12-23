/-
Directions of perturbation complete the derivative of a model at the section of a twisted curve.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EquationFredholm
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.WeakEquation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ConstantComponent
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.ModelCokernel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Transversality.TrivialComponent

/-!
# Surjectivity at a curve

In a model at a simple curve, at the small smooth decaying section that gives the curve back, the
derivative of the equation in the sections together with finitely many directions of perturbation
is onto.  A functional on the values that kills both kills the test maps over every component of
the source: over a component with a constant surface projection the sections suffice, over the
others the directions are used.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_directions_surjective`: finitely many directions.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {Js : H.StructureFamily}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {V : Set H.Surface}

/-- A constant value of the surface projection near a puncture at `-∞` is on curves of both kinds
and is carried by a trivial component. -/
private theorem trivial_component_value
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) {q₀ : X} (hq₀ : q₀ ∈ Pm)
    (hev : ∀ᶠ q in 𝓝 q₀, u q = u q₀) :
    u q₀ ∈ H.alphaSet ∧ u q₀ ∈ H.betaSet ∧ u q₀ ≠ H.puncture := by
  obtain ⟨hu, -, -, hE, hbij⟩ := h.trivial_component hJ hq₀ hev
  have hne : u q₀ ≠ H.puncture := fun hp =>
    disjoint_left.1 hE mem_connectedComponent ((h.eq_puncture_iff q₀).1 hp)
  have hside : ∀ c : ℂ, c ∈ closedStrip → c.re ∉ Ioo (0 : ℝ) 1 → ∃ q,
      q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E) ∧ v q = c ∧ u q = u q₀ := fun c hc hc' => by
    obtain ⟨q, hq, hqc⟩ := hbij.surjOn hc
    refine ⟨q, ⟨by_contra fun hb => hc' (hqc ▸ h.isStripMap.re_mem_Ioo hb), ?_⟩, hqc, hu hq.1⟩
    exact fun hh => hh.elim hq.2 (disjoint_left.1 hE hq.1)
  obtain ⟨q₁, hq₁, hv₁, hu₁⟩ := hside 1 (by simp [closedStrip]) (by simp)
  obtain ⟨q₂, hq₂, hv₂, hu₂⟩ := hside 0 (by simp [closedStrip]) (by simp)
  refine ⟨?_, ?_, hne⟩
  · rcases h.boundary q₁ hq₁ with hh | hh
    · exact hu₁ ▸ hh.2
    · exact absurd (hv₁ ▸ hh.1) (by simp)
  · rcases h.boundary q₂ hq₂ with hh | hh
    · exact absurd (hv₂ ▸ hh.1) (by simp)
    · exact hu₂ ▸ hh.2

namespace CurveModel

open Linear

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (ℓ : Q →L[ℝ] M.data.Parameter)
  (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
  (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJp : J p₀ = Js)
  (hV : closure V ⊆ H.endChart.source) (hp : 2 < p) (hp' : p ≠ ⊤)
  {δ : ℝ} (hδ : M.IsChangeRadius δ)
  (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
  (hcurve : M.curve ξ.1 = u)
  (hξ : ∀ i, IsSmoothDecaying (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i)))
  (hpatch : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2)
  (hread : ∀ i a, ‖CR.rep (combine
    (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) p ξ.1 i) a‖ ≤ δ / 2)
  (hz : (M.base, ξ.1) ∈ gluedDomain
    (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.domain
    fun _ => M.radius)

include h hJ hJp hV hp hp' hδ hcurve hξ hpatch hread in
/-- A functional that kills the derivative in the sections and in the directions kills the test
maps of the part of a chart where its cut-off function is not zero. -/
private theorem eq_zero_of_weightPart [FiniteDimensional ℝ P]
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1)))
    (Λ : (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ] ℝ)
    (hΛσ : ∀ σ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      Λ (fderiv ℝ (gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') M.lead M.zero) (M.base, ξ.1) (0, σ.1)) = 0)
    (hΛY : ∀ Y : DirectionOf H.1 V, Λ (M.directionValue
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
      (M.cover.gluing h.isStripMap hL') Y ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩
      ((0 : M.data.Parameter), ξ.1)) = 0)
    (j : Fin M.cover.size)
    (f : continuousTests (Fin 1 → ℂ) (Complex.equivRealProdCLM ⁻¹' M.weightPart j)) :
    Λ (combineValue (M.cover.system h.isStripMap hL').glue p
      (Pi.single j (testValue p (Complex.equivRealProdCLM ⁻¹' M.weightPart j) f))) = 0 := by
  have hv := h.isStripMap
  have hbd := h.boundary
  let Ω : Set ℂ := Complex.equivRealProdCLM ⁻¹' M.weightPart j
  let T := Λ.comp ((combineValue (M.cover.system hv hL').glue p).comp (ContinuousLinearMap.single ℝ
    (fun _ : Fin M.cover.size => Lp (Fin 1 → ℂ) p (volume.restrict strip)) j))
  suffices hl : T.toLinearMap.comp (testValue p Ω) = 0 from DFunLike.congr_fun hl f
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hK := M.isFibreStructure_valueStructure hv hbd hδ (fun i => (hξ i).smooth)
    fun i q hq => (hpatch i q hq).trans_lt hδ2
  have hcur : ∀ i, ∀ x ∈ M.weightPart i, M.point i (chartPoint (M.cover.chart i) x)
      (CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) x) =
        u (chartPoint (M.cover.chart i) x) := fun i x hx =>
    (M.readingChart_curve_eq hv hbd hp' hδ hδ2 hread i hx).2.symm.trans (congrFun hcurve _)
  have hEb : E ⊆ (𝓡∂ 2).boundary X := fun q hq => h.punctures.2.1 (.inr hq)
  refine eq_zero_of_forall_vanishesNear fun z hzΩ => ?_
  obtain ⟨q₀, hq₀C, hq₀⟩ := h.branchedCover.1 ((M.cover.chart j).invFun z)
  have hzC : z ∈ M.componentPart q₀ j :=
    ⟨hzΩ, by rw [mem_preimage, ← connectedComponent_eq hq₀C]; exact mem_connectedComponent⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((M.isOpen_componentPart q₀ j).mem_nhds hzC)
  refine ⟨r, hr, fun g hg => ?_⟩
  let g' : continuousTests (Fin 1 → ℂ) (M.componentPart q₀ j) :=
    ⟨g.1, g.2.1, g.2.2.1, hg.trans hball⟩
  show Λ (combineValue (M.cover.system hv hL').glue p
    (Pi.single j (testValue p (M.componentPart q₀ j) g'))) = 0
  by_cases hev : ∀ᶠ q in 𝓝 q₀, u q = u q₀
  · obtain ⟨hu, -, -, hSE, hbij⟩ := h.trivial_component hJ hq₀ hev
    obtain ⟨hαa, hβa, hne⟩ := trivial_component_value hJ h hq₀ hev
    obtain ⟨hab, hb, hdet⟩ := flatChartAt_spec hne
    exact M.eq_zero_of_constant_part hv hbd
      ⟨isClosed_connectedComponent, BorderedRiemannSurface.isOpen_connectedComponent q₀⟩ hbij hu
      hαa hβa (h.notMem_support hq₀) hb hab hξ hp hp' hδ.pos hδ.le_radius hread hδ.point_change
      hcur hSE hEb hK hJ h hJp hL' ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ rfl (hdet _ hab).le Λ hΛσ
      j (fun w hw => hw.1) (fun w hw => hw.2) g'
  · exact M.eq_zero_of_component hv hbd hK hp hp' hJ h hJp hξ hδ.pos hδ.le_radius hδ.point_change
      hread hcur hV hL' Λ hΛσ ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ rfl hΛY hq₀ hev j g'

include hJ hJp hV hp hδ hcurve hξ hpatch hread hz in
/-- No functional on the values but zero kills the operator and all directions. -/
private theorem eq_zero_of_values [FiniteDimensional ℝ P]
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1)))
    (Λ : (M.cover.system h.isStripMap hL').values p →L[ℝ] ℝ)
    (hΛT : ∀ σ, Λ ((M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).operator
      (M.cover.system h.isStripMap hL') p
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
      (M.cover.cutoff h.isStripMap hL') (M.operatorLead ξ.1)
      (M.operatorZero h.isStripMap h.boundary ξ.1) σ) = 0)
    (hΛB : ∀ Y : DirectionOf H.1 V, Λ (M.structureDirection h.isStripMap
      (M.isFrame h.boundary h.isStripMap) hL' hp' ℓ Y
      ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : Q), ξ)) = 0) : Λ = 0 := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have h0 : sectionIncl (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)) p ℓ
      ((0 : Q), ξ) = ((0 : M.data.Parameter), ξ.1) := by
    rw [sectionIncl_apply, map_zero]
  let Λ' := Λ.comp (M.valueProjection (p := p) (hv := h.isStripMap) hL')
  have hπ : ∀ η : (M.cover.system h.isStripMap hL').values p, Λ' η.1 = Λ η :=
    fun η => congrArg Λ (M.valueProjection_coe (hv := h.isStripMap) (hL' := hL') hp' η)
  have hpr : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ < M.radius :=
    fun i q hq => ((hpatch i q hq).trans_lt (half_lt_self hδ.pos)).trans_le hδ.le_radius
  have hσ : ∀ σ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      Λ' (fderiv ℝ (gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') M.lead M.zero) (M.base, ξ.1) (0, σ.1)) = 0 := fun σ =>
    (congrArg Λ' (M.fderiv_gluedMap_eq_modelOperator h.isStripMap h.boundary hξ hp hp' hpr hz
      hL' σ)).trans ((hπ _).trans (hΛT σ))
  have hY : ∀ Y : DirectionOf H.1 V, Λ' (M.directionValue
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
      (M.cover.gluing h.isStripMap hL') Y ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩
      ((0 : M.data.Parameter), ξ.1)) = 0 := fun Y => by
    refine Eq.trans ?_ ((hπ _).trans (hΛB Y))
    exact congrArg Λ' (congrArg (M.directionValue
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
      (M.cover.gluing h.isStripMap hL') Y ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩) h0.symm)
  refine ContinuousLinearMap.ext fun η => (hπ η).symm.trans ?_
  refine M.cover.eq_zero_of_chart_tests h.isStripMap hL' hp' Λ'
    (Ω := fun j => Complex.equivRealProdCLM ⁻¹' M.weightPart j) (fun i a ha hat hψ => ?_)
    (fun i f => M.eq_zero_of_weightPart h hJ hJp hV hp hp' hδ ξ hcurve hξ hpatch hread hL' Λ'
      hσ hY i f) η.2
  rw [mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
  exact M.mem_weightPart (fun q hq => h.punctures.2.1 (.inr hq)) ha hat hψ

include hJ hJp hV hp hδ hcurve hξ hpatch hread hz in
/-- Finitely many directions complete the operator in the sections. -/
private theorem exists_operator_directions [FiniteDimensional ℝ P]
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1))) :
    ∃ (m : ℕ) (Y : Fin m → DirectionOf H.1 V), ∀ l, ∃ (c : Fin m → ℝ)
      (σ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p),
        (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).operator
            (M.cover.system h.isStripMap hL') p
            (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
            (M.cover.cutoff h.isStripMap hL') (M.operatorLead ξ.1)
            (M.operatorZero h.isStripMap h.boundary ξ.1) σ +
          ∑ i, c i • M.structureDirection h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp'
            ℓ (Y i) ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : Q), ξ) = l := by
  refine (M.exists_isFredholm_operator h.isStripMap h.boundary hp hp' hδ hξ
    (fun i q hq => (hpatch i q hq).trans_lt (half_lt_self hδ.pos)) hz).elim fun _ hF => ?_
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have := (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).completeSpace_sections
    (p := p) hp hp'
  have := (M.cover.system h.isStripMap hL').completeSpace_values (p := p) hp'
  exact exists_directions_complete
    (W := (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (L := (M.cover.system h.isStripMap hL').values p) hF
    (fun Y => M.structureDirection h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp' ℓ Y
      ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : Q), ξ))
    fun Λ hΛT hΛB => M.eq_zero_of_values ℓ h hJ hJp hV hp hp' hδ ξ hcurve hξ hpatch hread hz hL'
      Λ hΛT hΛB

include hJp hV hp hδ hcurve hξ hpatch hread hz in
/-- **Directions complete the derivative.**  At the small smooth decaying section of a simple
curve, the derivative of the equation of the structure of the curve in the sections and finitely
many directions of perturbation take every value. -/
theorem exists_directions_surjective [FiniteDimensional ℝ P]
    (hL' : M.cover.IsFrame
      (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1))) :
    ∃ (m : ℕ) (Y : Fin m → DirectionOf H.1 V), ∀ l, ∃ (c : Fin m → ℝ)
      (θ : Q × (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p),
        M.structureDeriv h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp' ℓ
            ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : Q), ξ) θ +
          ∑ i, c i • M.structureDirection h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp'
            ℓ (Y i) ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩ ((0 : Q), ξ) = l := by
  have hT := (M.structureDeriv_comp_inr h.isStripMap h.boundary ℓ hp hp' hL' ξ hξ
    (fun i q hq =>
      ((hpatch i q hq).trans_lt (half_lt_self hδ.pos)).trans_le hδ.le_radius) hz).2
  refine (M.exists_operator_directions ℓ h
    (hJp ▸ M.split p₀ M.isOpen_params.2.1) hJp hV hp hp' hδ ξ hcurve hξ hpatch hread hz
    hL').imp fun m hm => hm.imp fun Y hY l => (hY l).elim fun c hc => hc.elim fun σ hσ => ?_
  exact ⟨c, ((0 : Q), σ), (congrArg (· + _) (DFunLike.congr_fun hT σ)).trans hσ⟩

end CurveModel

end BorderedFloer.Isotopy
