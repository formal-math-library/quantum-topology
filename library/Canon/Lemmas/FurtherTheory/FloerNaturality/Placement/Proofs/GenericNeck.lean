/-
Long necks at points in general position have the discs of the diagram.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Discs
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.CarriedModel
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.GivenPoint
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.PlainCount
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.StrongBound
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.BandMaps
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HeegaardFloer.Invariance.SpinGeneratorsClosed

/-!
# Long necks at points in general position

A strongly admissible diagram with a generic path has finitely many discs of index one between the
generators of the `Spin^c` structure.  So all points of the region of the basepoint off a finite set
are points of stabilisation at which the paths of the models of long necks have the discs of the
diagram.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegular.finite_disc`: there are finitely many discs.
* `FurtherTheory.FloerNaturality.Placement.exists_finite_hasDiagramDiscs`: the discs of the models.
-/

open Set Metric Topology Filter HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- **Finitely many discs of index one** between two generators of a set closed under classes with a
strong domain antichain, at a path of the data whose discs of low index are regular. -/
theorem IsLowRegular.finite_disc {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {S : Set D.Generator} {J : D.target.Path D.d} (hreg : IsLowRegular p S J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasStrongDomainAntichain D S) {x y : D.Generator} (hx : x ∈ S)
    (hy : y ∈ S) : Finite (Disc D.lower D.upper J x y) := by
  obtain ⟨l, w, -, hw⟩ := A.exists_isNearlySymmetric.choose_spec.1.1.fin_param
  have : Finite {t : Disc D.lower D.upper J x y // True} :=
    DiscLevels.finite_of_exponent_antichain (T := Disc D.lower D.upper J x y)
      (fun t => exponent D.lower D.upper w t.1.1)
      (hreg.finite_disc_of_exponent hp hp' hJ hk hS hw hx y) (fun _ => True)
      fun t t' _ _ => A.exponent_eq_of_le_of_strong hw hanti hx hy t.1.2 t'.1.2
        (nonneg_disc hJ hw t) (nonneg_disc hJ hw t')
  exact Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)

namespace Placement

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} (hd : 0 < D.genus + 1 - 1)
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {J : D.StructurePath}

/-- The discs of a generic path are regular. -/
theorem isLowRegular_of_mem_genericPaths [Fact (1 ≤ (3 : ℝ≥0∞))] (hJ : J ∈ GenericPaths D)
    (G : Set D.Generator) : IsLowRegular (D := pointed D hd) 3 G J :=
  fun x _ y _ φ _ _ _ u hu ⟨z, z', hne⟩ =>
    (FloerTheory.GenericPaths.isRegular_of_mem hd hJ).2 x y φ u hu <| by
      by_contra h
      push Not at h
      exact hne ((h z).trans (h z').symm)

/-- **Points in general position.**  On a strongly admissible diagram with a generic path all points
of the region of the basepoint off a finite set are points of stabilisation that see the crossings
of the discs between the generators of the `Spin^c` structure. -/
theorem exists_finite_stabSetup (hadm : D.IsAdmissibleFor Flavour.minus s)
    (hJ : J ∈ GenericPaths D) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ c₀ : BoundaryCoordinates (pointed D hd).Surface 1,
      (c₀.coord 0).target = ball 0 4 →
      Disjoint (c₀.coord 0).source (Manifold3.circleSet (pointed D hd).lower ∪
        Manifold3.circleSet (pointed D hd).upper ∪ range (pointed D hd).w) →
      c₀.point 0 ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper))
        D.basepoint →
      (∀ x : D.SymProduct, (∃ a ∈ SymmetricProductSpace.points x, a ∈ (c₀.coord 0).source) →
        x ∈ D.nearDiagonal) → c₀.point 0 ∉ F →
      ∃ (S : Stab.StabSetup (pointed D hd) (data D hd) J) (l : ℝ),
        Stab.IsShrunkCoordinate S.coord c₀ l ∧ S.coord.point 0 = c₀.point 0 ∧
          SeesCrossings S (D.spinGenerators s) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hreg := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have hlow := isLowRegular_of_mem_genericPaths hd hJ (D.spinGenerators s)
  have hS := isClassClosed_spinGenerators' hd (D := D) s
  have hanti := AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd)
    (hadm.1 (show (-1 : ℤ) < 0 by norm_num))
    (AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s)))
  obtain ⟨F, hF, h⟩ := exists_finite_crossings (A := data D hd) (G := D.spinGenerators s) hreg.1
    (fun x hx y hy => hlow.finite_disc (by norm_num) ENNReal.ofNat_ne_top hreg.1 rfl
      (fun x hx y h => (hS x y h).1 hx) hanti hx hy)
    fun x hx y hy φ μ hμ u hu hne => hlow.one_le (by norm_num) ENNReal.ofNat_ne_top hreg.1 hx hy hμ
      hu hne
  refine ⟨F, hF, fun c₀ h₀ hdis hpt hnear hpF => ?_⟩
  obtain ⟨Y, hY, hcr⟩ := h _ hpF (connectedComponentIn_subset _ _ hpt)
    fun x hx => hnear x ⟨_, hx, c₀.point_mem 0⟩
  obtain ⟨S, l, hl, hp, rfl, -⟩ := exists_stabSetup_of_point hreg c₀ h₀ hdis (i₀ := (0 : Fin 1)) hpt
    hnear Y hY
  exact ⟨S, l, hl, hp, fun x hx y hy φ μ hμ hμ1 u hu hne z hz hpz =>
    hcr x hx y hy φ μ hμ hμ1 u hu hne z hz (hp ▸ hpz)⟩

/-- The coordinate of a smaller neck at a disc is shrunk from that of a larger one. -/
theorem isShrunkCoordinate_neckCoordinates {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : OpenPartialHomeomorph S ℂ}
    (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target) {r r₁ : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) (1 / 16)) (hr₁ : r₁ ∈ Ioc (0 : ℝ) (1 / 16)) (h : r ≤ r₁) :
    Stab.IsShrunkCoordinate (neckCoordinates hzm hz hr) (neckCoordinates hzm hz hr₁) (r / r₁) := by
  have h0 := hr.1
  have h1 := hr₁.1
  refine ⟨div_pos h0 h1, (div_le_one h1).2 h, neckCoordinates_target hzm hz hr,
    neckCoordinates_target hzm hz hr₁, fun x => ?_, fun x _ => ?_⟩
  · rw [mem_neckCoordinates_source, mem_neckCoordinates_source, neckCoordinates_apply, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) (h0.le.trans h)), div_lt_iff₀
          (mul_pos zero_lt_four (h0.trans_le h)),
      show 4 * (r / r₁) * (4 * r₁) = 16 * r by field_simp; ring]
    exact ⟨fun hx => ⟨⟨hx.1, hx.2.trans_le (mul_le_mul_of_nonneg_left h (by norm_num))⟩, hx.2⟩,
        fun hx => ⟨hx.1.1, hx.2⟩⟩
  · have h0' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    have h1' : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
    rw [neckCoordinates_apply, neckCoordinates_apply]
    push_cast
    field_simp

/-- **Long necks at points in general position.**  On a strongly admissible diagram with a generic
path all discs in the region of the basepoint with the centre off a finite set have a smaller disc
such that the paths of the stretched stabilisations have the discs of the diagram, when the neck is
long. -/
theorem exists_finite_hasDiagramDiscs [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hadm : D.IsAdmissibleFor Flavour.minus s) (hJ : J ∈ GenericPaths D) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ {z : OpenPartialHomeomorph D.Surface ℂ}
      (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
      (hdisj : Disjoint (z.symm '' closedBall 0 1)
        ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})),
      (∀ p : Fin (D.genus + 1 - 1) → D.Surface,
        (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal) →
      z.symm 0 ∉ F → z.symm 0 ∈
        connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) D.basepoint →
      ∃ c₀ : BoundaryCoordinates (pointed D hd).Surface 1,
        (c₀.coord 0).source ⊆ z.symm '' closedBall 0 1 ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ hε : ε ∈ Ioc (0 : ℝ) (1 / 16),
          (∃ l, Stab.IsShrunkCoordinate (neckCoordinates hzm hz hε) c₀ l ∧ 4 * l ≤ 1) ∧
            HasDiagramDiscs c₀ (D.spinGenerators s) J (neckPath J hd hzm hz hdisj hε) := by
  obtain ⟨F, hF, h⟩ := exists_finite_stabSetup hd hadm hJ
  refine ⟨F, hF, fun {z} hzm hz hdisj hnear hzF hreg => ?_⟩
  have h16 : (1 / 16 : ℝ) ∈ Ioc (0 : ℝ) (1 / 16) := ⟨by norm_num, le_rfl⟩
  have hsub := neckCoordinates_source_subset hzm hz h16
  obtain ⟨S, l₁, hl₁, hp, hcr⟩ := h (neckCoordinates hzm hz h16) (neckCoordinates_target hzm hz h16)
    (disjoint_neckCoordinates hd hzm hz hdisj h16) hreg (fun x ⟨a, ha, haU⟩ => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
      exact hnear p ⟨k, hsub haU⟩) hzF
  refine ⟨S.coord, fun x hx => hsub ((hl₁.mem_source x).1 hx).1, ?_⟩
  have hstr := hadm.1 (show (-1 : ℤ) < 0 by norm_num)
  obtain ⟨N, hN⟩ := exists_hasLowDomainBound D hd hstr
  have hev := eventually_hasDiagramDiscs S rfl
    (fun x hx y h => ((isClassClosed_spinGenerators' hd s) x y h).1 hx) hN
    (hasShiftedDomainOrder_of_isStronglyAdmissible D hd hstr) hcr
    (isLowRegular_of_mem_genericPaths hd hJ _) contMDiff_modelCutoff
    (fun e => FloerTheory.StageEdges.radiusStep_mem_Icc _) (fun e he => modelCutoff_eq_zero he)
    fun e he => modelCutoff_eq_one fun hs =>
      disjoint_left.1 (Stab.disjoint_torusCoord_source_crossNbhd (by norm_num)) hs he
  have hl0 := hl₁.pos
  have ht : Tendsto (fun ε : ℝ => ε / (1 / 16) / l₁) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact div_pos (div_pos hε (by norm_num)) hl0
  filter_upwards [ht.eventually hev,
    Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 16 * (l₁ / 4) by positivity)] with ε h1 h2
  have hl1 := hl₁.le_one
  have hε : ε ∈ Ioc (0 : ℝ) (1 / 16) := ⟨h2.1, by linarith [h2.2]⟩
  have hle : ε / (1 / 16) ≤ l₁ / 4 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith [h2.2]
  have hs := isShrunkCoordinate_div (isShrunkCoordinate_neckCoordinates hzm hz hε h16 hε.2) hl₁
    (hle.trans (div_le_self hl0.le (by norm_num)))
  refine ⟨hε, ⟨_, hs, ?_⟩, h1 _ _ _ hs hp.symm⟩
  rw [← mul_div_assoc, div_le_one hl0]
  linarith

end Placement

end FurtherTheory.FloerNaturality

end
