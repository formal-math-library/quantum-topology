import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.Matching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.SelfMatching

/-!
# Diagrams with analytic data as placed pointed diagrams

A system of orientations of a diagram with analytic data is the restriction of one for all tamed
paths, with its signs, so with its differences and with its counts at the paths of the data.  So
matched placed pointed diagrams give matched diagrams, the homology modulo two being given.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.exists_tamedExtension`: the extension, with its signs.
* `FurtherProofs.DInvariant.HeegaardFloer.exists_hasSignRatio_tamed`: tamed systems have a ratio
  over every class.
* `FurtherProofs.DInvariant.HeegaardFloer.haveMatchedHomologies_of_signedMatched`: the bridge. -/

open scoped Manifold ContDiff Polynomial ENNReal

open Set FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Degeneration
  FloerAnalysis.Orientation

open FloerAnalysis.AnalyticBridge (pointed data IsRegular)

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

/-- The two tori of a pointed diagram have flat charts. -/
theorem hasFlatCharts_pointed (D : PointedDiagram) :
    HasFlatCharts (d := D.d) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) :=
  hasFlatCharts_tori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses D.contMDiff_lower
    D.contMDiff_upper

/-- The complex structure is a tamed path. -/
theorem isTamedPath_complexPath (D : PointedDiagram) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (complexPath D.d (SymmetricProductSpace D.Surface D.d)) := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  exact FarFloer.Signs.isTamedPath_of_isPath A.toNearlySymmetricData.isPath_complexStructurePath

/-- **Two systems for tamed paths have a ratio over every class.** -/
theorem exists_hasSignRatio_tamed {D : PointedDiagram} (õ õ' : TamedOrientations D)
    {x y : D.Generator} (φ : Cls D.lower D.upper x y) :
    ∃ ε : ℤˣ, HasSignRatio õ õ' φ ε := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  exact exists_hasSignRatio (hasFlatCharts_pointed D)
    (FarFloer.Signs.hasTransports_of_tamed hF fun _ h => h) (fun _ h => h.1)
    (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁) õ õ' φ

/-- **A ratio at one path is the ratio.**  Where the second system is `ε` times the first at the
framings over a class of the complex structure, it is so at all tamed paths. -/
theorem hasSignRatio_of_complexPath {D : PointedDiagram} {õ õ' : TamedOrientations D}
    {x y : D.Generator} {φ : Cls D.lower D.upper x y} {ε : ℤˣ}
    (h : ∀ (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b : StripBorder D.d),
      r.IsOver φ → b.IsFraming (r.operator (complexPath D.d _)) (stripSections D.d)
        (stripTargets D.d) (stripForms D.d) →
      õ'.sign φ (complexPath D.d _) r b = ε * õ.sign φ (complexPath D.d _) r b) :
    HasSignRatio õ õ' φ ε := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨ε', hε'⟩ := exists_hasSignRatio_tamed õ õ' φ
  obtain ⟨k, R, r, -, hr, -⟩ :=
    exists_isOver_static (hasFlatCharts_pointed D) hF x.2 y.2 φ 0
  have hJ := isTamedPath_complexPath D
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  rwa [(isRatioAt_of_framing hJ hr hb (h r b hr hb)).unique (hε' _ r hJ hr) hJ hr hb]

/-- **Extension.**  A system for the paths of data of a pointed diagram is, with its signs, the
restriction of one for all tamed paths. -/
theorem exists_tamedExtension {D : PointedDiagram} {A : AnalyticData D}
    (or : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper))) :
    ∃ õ : TamedOrientations D, ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y)
      (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)) (b : StripBorder D.d),
      A.IsPath J → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections D.d) (stripTargets D.d) (stripForms D.d) →
        õ.sign φ J r b = or.sign φ J r b := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  have hJi : A.IsPath (complexPath D.d _) := A.toNearlySymmetricData.isPath_complexStructurePath
  have := NeZero.mk D.d_pos.ne'
  have := compactSpace_symmetricProduct D
  exact FarFloer.Signs.exists_extension (hasFlatCharts_pointed D) hF
    (fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath hJ) (fun J₀ h₀ J₁ h₁ => by
      obtain ⟨K, hK, hK0, hK1, hKs⟩ := A.toNearlySymmetricData.exists_joiningFamily h₀ h₁
      exact ⟨fun τ => K (2 * τ - 1), fun τ _ => hK _,
        (continuousOn_smoothFamily isOpen_univ hKs).comp (by fun_prop) (mapsTo_univ _ _),
        hK0 _ (by norm_num), hK1 _ (by norm_num)⟩) hJi (fun _ _ _ => rfl)
    (fun _ _ _ w hw hwx hε =>
      hasSignRatio_one_of_const F hJi (fun _ _ _ => rfl) ⟨w, hw, rfl, hwx⟩ hε) or

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D D' : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {hd' : 0 < D'.genus + 1 - 1} {s : Manifold.VectorFieldClass (𝓡 3) Y} {f : Flavour}

omit [CompactSpace Y] in
/-- Where the tamed systems agree with those of the diagram, the difference of these is theirs. -/
theorem hasTamedDifference_of_hasOrientationDifference {G : Set D.Generator}
    {or or₂ : D.Orientations} {õ õ₂ : TamedOrientations (pointed D hd)}
    (h : ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y) J r b, (data D hd).IsPath J →
      r.IsOver φ → b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        õ.sign φ J r b = CoherentOrientation.sign or φ J r b)
    (h₂ : ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y) J r b, (data D hd).IsPath J →
      r.IsOver φ → b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        õ₂.sign φ J r b = CoherentOrientation.sign or₂ φ J r b)
    {δ : C(Y, Circle) →* ℤˣ}
    (hδ : AnalyticDiagram.HasOrientationDifference or or₂ G δ) :
    HasTamedDifference (placedSet D hd G) õ õ₂ δ := by
  intro x hx φ T θ hc hm hT
  refine hasSignRatio_of_complexPath fun r b hr hb => ?_
  have hJ : (data D hd).IsPath (complexPath _ _) :=
    (data D hd).toNearlySymmetricData.isPath_complexStructurePath
  rw [h₂ φ _ r b hJ hr hb, h φ _ r b hJ hr hb]
  exact hδ x hx φ T θ (hc.imp (fun hm0 => hm0 0) id) (fun p hp => hm p hp) hT _ hJ r hr b hb

omit [CompactSpace Y] in
/-- Restricting the systems keeps the differences. -/
theorem hasOrientationDifference_restrictPaths {G : Set D.Generator}
    {õ õ₂ : TamedOrientations (pointed D hd)}
    (hT : {J | (data D hd).IsPath J} ⊆
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J})
    {δ : C(Y, Circle) →* ℤˣ} (hδ : HasTamedDifference (placedSet D hd G) õ õ₂ δ) :
    AnalyticDiagram.HasOrientationDifference (D := D)
      (FarFloer.Signs.restrictPaths õ hT) (FarFloer.Signs.restrictPaths õ₂ hT) G δ :=
  fun x hx φ T θ hc hm hθ J hJ r hr b hb =>
    hδ x hx φ T θ (hc.imp (fun h0 _ => h0) id) (fun p hp => hm p hp) hθ J r (hT hJ) hr b hb

omit [CompactSpace Y] in
/-- The signed homology of a diagram is that of the counts of a tamed system with its signs. -/
theorem integralHomology_eq_tamedCount {G : Set D.Generator} (or : D.Orientations)
    (õ : TamedOrientations (pointed D hd))
    (h : ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y) J r b, (data D hd).IsPath J →
      r.IsOver φ → b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        õ.sign φ J r b = CoherentOrientation.sign or φ J r b)
    {J : D.StructurePath} (hJ : IsRegular D hd J)
    (hG : FlavourLevels.HasDomainAntichain (pointed D hd) G) :
    D.integralHomology or J f G =
      levelHomology (tamedCount õ (0 : Fin 1) J G) f.levels := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have := (pointed D hd).finite_generator
  refine congrArg (fun c => levelHomology c f.levels) (funext fun a => funext fun b => funext
    fun n => ?_)
  refine (integralHomology_count_eq_weightCount or J (fun x y ⟨⟨φ, _⟩, _, u, hu, _⟩ n hn =>
      GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu
        ((pointed D hd).w_notMem (0 : Fin 1)) hn) ((pointed D hd).w_notMem (0 : Fin 1))
    ((data D hd).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl (0 : Fin 1) hw
      hG a.2 b.2 n)).trans (finsum_congr fun t => ?_)
  exact FarFloer.Signs.diskSign_eq_of_sign_eq (o := õ) (o' := or)
    (FarFloer.Signs.isTamedPath_of_isPath (A := data D hd) hJ.1) hJ.1
    (fun r b hr hb => (h _ _ r b hJ.1 hr hb).symm) _

/-- **Matched placed diagrams give matched diagrams**, the homology modulo two being given. -/
theorem haveMatchedHomologies_of_signedMatched (hf : D.IsAdmissibleFor f s)
    (hf' : D'.IsAdmissibleFor f s)
    (h : SignedMatched f (placedSet D hd (D.spinGenerators s))
      (placedSet D' hd' (D'.spinGenerators s)))
    (hmod : D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
      Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
        D'.homology J' f (D'.spinGenerators s))) :
    HaveMatchedHomologies D D' f s := by
  obtain ⟨μ, hμ, hiso⟩ := h
  obtain ⟨G₁, G₂, hG₁, hG₂, e⟩ := hiso (data D hd) (data D' hd')
  have hanti : ∀ {E : AnalyticDiagram o} (he : 0 < E.genus + 1 - 1), E.IsAdmissibleFor f s →
      FlavourLevels.HasDomainAntichain (pointed E he) (E.spinGenerators s) := fun {E} he hE => by
    have hidx := AnalyticBridge.hasIndexPairing E (subset_refl (E.spinGenerators s))
    by_cases hl : (-1 : ℤ) ∈ f.levels
    · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
        (hE.1 hl) hidx).hasDomainAntichain
    · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hE.2 hl) hidx
  choose ext hext using fun or : D.Orientations => exists_tamedExtension (A := data D hd) or
  have hT : {J | (data D' hd').IsPath J} ⊆
      {J | IsTamedPath (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) J} :=
    fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := data D' hd') hJ
  refine ⟨fun or => FarFloer.Signs.restrictPaths (μ (ext or)) hT, fun hD hD' or or₂ δ hd₂ =>
    hasOrientationDifference_restrictPaths hT (hμ hD hD' _ _ δ
      (hasTamedDifference_of_hasOrientationDifference (hext or) (hext or₂) hd₂)), ?_⟩
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hmod
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_of_data D hd hG₁)
      (AnalyticBridge.holdsForGenericPath_isRegular D hd))) fun J ⟨hJm, hJg, hJ⟩ => ?_
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and hJm
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_of_data D' hd' hG₂)
      (AnalyticBridge.holdsForGenericPath_isRegular D' hd'))) fun J' ⟨hm, hJg', hJ'⟩ =>
        ⟨hm, fun or => ?_⟩
  rw [integralHomology_eq_tamedCount or (ext or) (hext or) hJ (hanti hd hf),
    integralHomology_eq_tamedCount (FarFloer.Signs.restrictPaths (μ (ext or)) hT) (μ (ext or))
      (fun _ _ _ _ _ _ _ _ _ => rfl) hJ' (hanti hd' hf')]
  exact e J J' hJg hJg' (0 : Fin 1) (0 : Fin 1) (ext or)

end FurtherProofs.DInvariant.HeegaardFloer
