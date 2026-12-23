/-
The data of a twisted level from a regular model.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Nonconstant
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.CentredRegular
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EmbeddedChart
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.LevelNonconstant
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.LevelNormalisation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.LevelZeros

/-!
# The data of a twisted level from a regular model

In a model at an embedded curve, with the values glued along the section of the curve, a zero of
the equation of a structure near the section solves the equations of the charts.  So where the
maps of the class near each one are its translates and the equation is regular of index one at
the section, the level has a clock, a functional that is its value on families and does not see
the ends, and that functional completes the derivative to an isomorphism.

## Main results

* `BorderedFloer.Isotopy.CurveModel.eventually_translate_of_zero`: the zeros are translates.
* `BorderedFloer.Isotopy.CurveModel.exists_levelData`: **the data of a level**.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy.CurveModel

open Strips Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jp : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  {x y : H.Generator} {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (M : CurveModel H V Jp U₀ p₀ u v Pm Pp E ι (Fin ρs.length)) (K : H.structuresSplitOver V)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hv : IsStripMap v Pm Pp)
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ : ℝ} (hδ : M.IsChangeRadius δ)
  (ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p) (hcurve : M.curve ξ.1 = u)
  (hsm : ∀ i, ContDiffOn ℝ ∞ (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i)) strip)
  (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2)
  (hread : ∀ i a,
    ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ δ / 2)
  (hL' : M.cover.IsFrame
    (M.cover.valueFrame (M.cover.frameChange M.centre) (M.valueStructure ξ.1)))
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  (hV : V ∈ 𝓝 H.puncture) (hn : H.IsDomain Pm Pp u v n) (hw : IsTautological H.1 Pm Pp u v w)
  (hJp : Jp p₀ = K.1)
  (hdisc : ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs, ∀ᶠ w' in 𝓝 w,
    ∃ τ, translate τ w.1 = w'.1)

include hV hn hw hp hδ hcurve hsm hξ hread hJp hdisc in
/-- **The zeros near the curve are translates.** -/
theorem eventually_translate_of_zero :
    ∀ᶠ zb in 𝓝 ((0 : M.data.Parameter), ξ),
      M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) K zb = 0 →
        let U := M.curve zb.2.1
        let d := M.data.deform zb.1
        ∃ (C : ChartedSpace (EuclideanHalfSpace 2) X) (J' : H.StructureFamily)
          (x' y' : H.Generator) (ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))) (τ : ℝ),
          @IsSimpleCurve _ _ H X _ C J' x' y' ρs' Pm Pp E U d ∧
            IsTautological H.1 Pm Pp U d (translate τ w) := by
  have hbd := hc.boundary
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have hfib := M.isFibreStructure_valueStructure hv hbd hδ hsm
    fun i q hq => (hξ i q hq).trans_lt hδ2
  have hbr := M.eventually_gluedMap_path_eq_zero_iff hv hbd hp hp' hδ hδ2 hread hfib
    fun i q hq hψ hqE => M.lead_eq_valueStructure hv hq hqE
      (M.cutoff_one i q hq (subset_tsupport _ (by
        rw [Function.mem_support,
          (eventually_nhdsSet_iff_forall.1 (M.cover.plateau_one i) q hψ).self_of_nhds]
        exact one_ne_zero)))
      ((hξ i q hq).trans_lt (hδ2.trans_le hδ.le_radius))
  have htr := M.eventually_translate_of_solves hV hc hn K.2 hJp hv hp hp' hδ hδ2 hcurve hread hw
    hdisc
  have hK : (⟨Jp p₀, M.split p₀ M.isOpen_params.2.1⟩ : H.structuresSplitOver V) = K :=
    Subtype.ext hJp
  rw [hK] at hbr
  let Λ := sectionIncl (M.cover.system hv (M.isFrame hbd hv)) p
    (ContinuousLinearMap.id ℝ M.data.Parameter)
  have hΛ : ∀ zb, Λ zb = (zb.1, zb.2.1) := fun zb => by
    simp only [Λ, sectionIncl_apply, ContinuousLinearMap.id_apply]
  have hT : Tendsto Λ (𝓝 ((0 : M.data.Parameter), ξ)) (𝓝 ((0 : M.data.Parameter), ξ.1)) :=
    hΛ (0, ξ) ▸ Λ.continuous.tendsto _
  filter_upwards [hT.eventually htr,
    (tendsto_const_nhds.prodMk_nhds hT).eventually hbr] with zb h1 h2 h0
  have h3 := h1 (h2.1 ((M.coe_structureEquation K zb).symm.trans (congrArg Subtype.val h0)))
  simp only [hΛ] at h3
  exact h3

-- unifying the structures of the space of sections is slow
set_option maxHeartbeats 800000 in
include hV hn hw hp hδ hcurve hsm hξ hread hJp hdisc in
/-- **The data of a level.**  At a curve whose nearby maps in the class are translates, a regular
model of index one gives a clock with a functional for it that does not see the ends and
completes the derivative to an isomorphism. -/
theorem exists_levelData (hindex : H.embeddedIndex x y n ρs ≠ 0)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    (hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain hv (M.isFrame hc.boundary hv)
      (ContinuousLinearMap.id ℝ M.data.Parameter))
    (h0 : M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) = 0)
    (hsurj : Surjective (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)))
    (hker : Module.finrank ℝ (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).ker = 1) :
    ∃ (G G' : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → ℝ) (s₀ : I) (a b : ℝ)
      (l : (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] ℝ) (W : Set (H.Surface × H.Surface)),
      Orbits.IsClock w G G' ∧ (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ IsOpen W ∧ (∀ z, (z, z) ∈ W) ∧
      (∀ᶠ β in 𝓝 (0 : M.data.Parameter), ∀ (η : Fin M.cover.size → TR.StripSections 1 p)
        (f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus)),
        (∀ i, ∀ q ∈ (M.cover.chart i).source, M.cover.psi i q ≠ 0 →
          ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < M.radius ∧
            M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q)) →
        (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
          (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ M.data.deform β r = windowPoint s₀ t) ∧
          (∀ r ∈ S, (u r, M.curve η r) ∈ W) ∧
          SymmetricProductSpace.points (f (t, s₀)) = S.val.map (M.curve η)) →
        G f = l η - l ξ.1) ∧
      (∃ R : ℝ, ∀ η : Fin M.cover.size → TR.StripSections 1 p,
        (∀ j, η j = 0 ∨ ((M.cover.nbhd j ∩ (Pm ∪ Pp)).Nonempty ∧
          ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l η = 0) ∧
      ∃ e : (M.data.Parameter × (M.cover.system hv (M.isFrame hc.boundary hv)).sections p) ≃L[ℝ]
          (M.cover.system hv hL').values p × ℝ,
        ∀ zb, e zb = (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
          (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) zb, l zb.2.1) := by
  have hδ2 : δ / 2 < δ := half_lt_self hδ.pos
  have : CompleteSpace ((M.cover.system hv hL').values p) :=
    (M.cover.system hv hL').completeSpace_values hp'
  have hwne := exists_ne_of_mem_tautMaps hindex
    (⟨fun a ha => Adjunction.hasWindingAt_domain hw hn ha,
      X, _, cs, Pm, Pp, E, u, v, hc, hw⟩ : w ∈ tautMaps H _ x y n ρs)
  obtain ⟨q₀, hq₀, hne⟩ :=
    (isSimpleCurve_of_isCurve hc).exists_not_eventually_const K.2 hw hwne
  have hF : HasStrictFDerivAt (M.structureEquation hv (M.isFrame hc.boundary hv) hL' hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) K)
      (M.structureDeriv hv (M.isFrame hc.boundary hv) hL' hp'
        (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)) (0, ξ) :=
    ((M.contDiffOn_structureEquation hp K).contDiffAt
      ((M.isOpen_structureDomain hp hp').mem_nhds hdom)).hasStrictFDerivAt'
      (M.hasFDerivAt_structureEquation hp K hdom) (by simp)
  exact M.exists_normalisation K.2 hv _ hp hp' hc hq₀ hne (exists_centre_east hc hE) hsep
    (fun i hi => injective_mfderiv_surface M.data hc (fun s hs => (K.2.2 s hs).1) hi)
    hδ hδ2 hcurve hread (fun i q hq => (hξ i q hq).trans_lt hδ2) hw hwne hF h0 hsurj hker
    (M.eventually_translate_of_zero K hc hv hp hp' hδ ξ hcurve hsm hξ hread hL' hV hn hw hJp
      hdisc)

end BorderedFloer.Isotopy.CurveModel
