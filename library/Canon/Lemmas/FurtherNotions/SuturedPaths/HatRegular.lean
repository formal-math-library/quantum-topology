/-
Finiteness at the paths of a based diagram that are regular for the hat complex.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.HatRegular
import Canon.Lemmas.FloerApplications.Based.CONT.PersistenceRegularity
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramDirichlet
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramEnergy
import Canon.Lemmas.FloerApplications.Based.CPT.DiagramStrips
import Canon.Lemmas.FloerApplications.Based.CPT.FiniteModuli
import Canon.Lemmas.FloerApplications.Based.GLUA.DiscChartExists
import Canon.Lemmas.FloerApplications.Based.HAT.BoundedClasses
import Canon.Lemmas.FloerApplications.Based.HAT.FiniteClasses
import Canon.Lemmas.FloerApplications.Based.TR.DiagramDensity
import Canon.Lemmas.FloerApplications.Based.TR.DiscIndex
import Canon.Lemmas.FloerApplications.Based.TR.RegularityOpenDiagram
import Canon.Lemmas.FloerAnalysis.CPT.CloseArcs
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction

/-!
# Paths regular for the hat complex

A generic path of the data of a based diagram is regular for the hat complex.  At such a path a
class of index one that avoids the basepoints has finitely many discs up to translation, and in an
admissible diagram finitely many classes of one index carry discs.

## Main results

* `FurtherNotions.SuturedPaths.holdsForGenericPath_isHatRegular`: generic paths are regular.
* `FurtherNotions.SuturedPaths.finite_unparametrizedModuli`: finitely many discs.
* `FurtherNotions.SuturedPaths.finite_classes`: finitely many classes.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

variable {D : BasedDiagram} (A : AnalyticData D)
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- The discs of all paths are smooth up to the boundary with exponential ends. -/
theorem hasSmoothDiscs : TR.HasSmoothDiscs A := fun _ _ J _ hv =>
  isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A J.2 hv.1 hv.2

/-- The linearised equation at every disc is Fredholm, of index the Maslov index. -/
theorem hasDiscIndex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) : TR.HasDiscIndex A p :=
  TR.hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)

/-- **Generic paths are regular for the hat complex.** -/
theorem holdsForGenericPath_isHatRegular {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    A.HoldsForGenericPath (D.IsHatRegular p) := by
  refine TR.holdsForGenericPath_isRegularDisc (hasSmoothDiscs A)
    (TR.hasOpenRegularity hp hp' (hasDiscIndex A hp hp') (hasSmoothDiscs A))
    (TR.hasNullSingularDirections hp hp' (fun J x y u hu => ?_) (hasDiscIndex A hp hp')
      (hasSmoothDiscs A)) fun J hJ x y φ _ u hu ⟨z, hz⟩ => ?_
  · obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x y J u hu
    exact GLUA.exists_sectionChart_diagram A p J x y hu.1 hsm hends
  · obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact hJ x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩

/-- **Compactness.**  A sequence of discs of classes that avoid the basepoints with bounded
Dirichlet integrals has a chain subsequence. -/
theorem hasChainSubseq (hJ : A.IsPath J) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C₁, hC₁, htame⟩ := exists_forall_sum_sq_le_taming_of_path A.metric hV hdiag hg hJ
  choose _ hW hφ hhol using hu
  have hsm := fun n =>
    (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ (hW n) (hhol n)).1
  have hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ s ≤ r, ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u n)) w‖ ^ 2) ≤ ENNReal.ofReal η := fun η hη => by
    obtain ⟨r, hr, h⟩ := A.exists_small_energy_stripForm T.contMDiff hC₁ hη
    exact ⟨r, hr, fun n z hz s hs => h J hJ (fun t ht p hp a b hab => (htame t ht p hp a b hab).2)
      x.1 y.1 (φ n) (hfree n) (u n) ⟨hJ.1, hW n, hφ n, hhol n⟩ (hsm n) z hz s hs⟩
  have hB' : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal (max B 0) :=
    fun n => (hB n).trans (ENNReal.ofReal_le_ofReal (le_max_left B 0))
  obtain ⟨C, hC⟩ := A.exists_isBoundedStrip hJ T hW hhol hsm hsmall hB'
  exact hasChainSubseq_of_isBoundedStrip T (fun q z hz z' hz' => A.tendsto_chartCoeff hJ q hz hz')
    (A.sq_apply_of_isPath hJ) (fun q hq => A.isTamedCorner_of_isPath hJ hq) (le_max_right B 0) hW hC

/-- **The energy bound.**  One constant `C` serves all discs of a path: the energy is at most
`C M` when `M` bounds the multiplicities at the marked points. -/
theorem exists_energy_le_mul_marked (hJ : A.IsPath J)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q) :
    ∃ C : ℝ≥0, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  obtain ⟨J₀, ⟨-, -, hV, hdis, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := exists_energy_le_mul G (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2)
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    A.meetsEveryRegion ⟨hV, hdis, hBV, hT, hg⟩ hJ
  refine ⟨C, fun x y φ u hu => hC x.1 y.1 φ u hu ?_⟩
  have h := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hu.2.1 hu.2.2.2
  exact EN.energy_ball_ne_top h.1 h.2

/-- The Dirichlet integrals of the discs of one class are bounded. -/
theorem exists_dirichletIntegral_le (hJ : A.IsPath J) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    ∃ B : ℝ, ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal B := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := exists_energy_le_mul_marked A hJ G
  obtain ⟨-, ⟨hfin, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hfin hoff φ
  obtain ⟨B, hB⟩ := exists_forall_dirichletIntegral_le_of_finite (G := G) he (J := J)
    (Set.finite_singleton φ) fun ψ hψ => by
      obtain rfl : ψ = φ := hψ
      refine ⟨C * M, fun u hu v hv => ?_⟩
      rw [energy_congr_of_eqOn G isOpen_ball (v := diskExtension u) fun z hz => by
        rw [diskExtension, dif_pos (ball_subset_closedBall hz)]
        exact hv ⟨z, ball_subset_closedBall hz⟩]
      exact (hC x y ψ u hu M hM).trans_eq (by simp)
  exact ⟨B, fun u hu => hB φ rfl u hu⟩

/-- **Finitely many classes of bounded multiplicities** carry discs between two generators. -/
theorem finite_bounded_classes (hJ : A.IsPath J) (x y : D.Generator) (μ : ℤ) (M : ℕ) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨S⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := exists_energy_le_mul_marked A hJ G
  refine (finite_classes_of_bounded_multiplicity A.toNearlySymmetricData
    (fun φ => IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) G T.contMDiff
    ⟨C, fun φ _ u hu K hK => hC x y φ u hu K hK⟩
    (fun B => ?_) M).subset fun φ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  by_contra hinf
  set f := Set.Infinite.natEmbedding _ hinf
  choose hp u hu hB using fun n => (f n).2
  obtain ⟨σ, hσ, Φ, hΦ⟩ := (hasChainSubseq A hJ T (fun n => (hp n).1) hu (B := (B : ℝ))
    fun n => (hB n).trans (ENNReal.ofReal_coe_nnreal).ge).exists_subseq_class_eq S
      T.isClosedEmbedding.isEmbedding hu
  obtain ⟨K, hK⟩ := eventually_atTop.1 hΦ
  exact (hσ K.lt_succ_self).ne
    (f.injective (Subtype.ext ((hK K le_rfl).trans (hK (K + 1) K.le_succ).symm)))

/-- **Finitely many classes.**  In an admissible diagram finitely many classes of one index that
avoid the basepoints carry discs between two generators. -/
theorem finite_classes (hJ : A.IsPath J) (hadm : D.IsAdmissible) (x y : D.Generator) (μ : ℤ) :
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite :=
  finite_classes_with_disc A.toNearlySymmetricData hJ hadm μ
    fun M => finite_bounded_classes A hJ x y μ M

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
  (hreg : D.IsHatRegular p J) {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)

include hreg hfree in
/-- The discs of a class that avoids the basepoints are regular unless they are constant. -/
theorem isRegularDisc_of_nonconstant
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) (hne : ∃ c c', u c ≠ u c') :
    TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  refine hreg x y φ hfree u hu ?_
  obtain ⟨c, c', hc⟩ := hne
  by_contra h
  push Not at h
  exact hc ((h c).trans (h c').symm)

include A hJ hreg hfree in
/-- A disc of a class that avoids the basepoints and has an index other than zero is regular. -/
theorem isRegularDisc_of_isMaslovIndex {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (h0 : μ ≠ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) :
    TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨hd, hc⟩ := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
  exact isRegularDisc_of_nonconstant hreg hfree hu (FloerAnalysis.GLUA.exists_ne_of_isMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 hμ h0 hd.1 hc)

include hp hp' hJ hreg hfree in
/-- A class that avoids the basepoints and has a disc that is not constant has index at least
one. -/
theorem one_le_index {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (hne : ∃ c c', u c ≠ u c') {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) : 1 ≤ μ := by
  by_contra hlt
  have h := (TR.regular_moduli hp hp' (hasDiscIndex A hp hp') (hasSmoothDiscs A x y)
    (J := ⟨J, hJ⟩) (fun v hv => isRegularDisc_of_nonconstant hreg hfree hv.1 hv.2) hμ).1
    (by omega)
  exact eq_empty_iff_forall_notMem.1 h u ⟨hu, hne⟩

include hp hp' hJ hreg hfree in
/-- **Finitely many discs.**  A class of index one that avoids the basepoints has finitely many
discs up to translation. -/
theorem finite_unparametrizedModuli
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  have := FarFloer.Based.secondCountableTopology_diskMaps D
  obtain ⟨μ, hμ', huniq⟩ := TR.existsUnique_isMaslovIndex φ
  obtain ⟨h0, hchart⟩ := TR.regular_moduli hp hp' (hasDiscIndex A hp hp')
    (hasSmoothDiscs A x y) (J := ⟨J, hJ⟩)
    (fun v hv => isRegularDisc_of_nonconstant hreg hfree hv.1 hv.2) hμ'
  have hinv : ∀ τ : ℝ, ∀ u ∈ TR.nonconstantDiscs (A := A) ⟨J, hJ⟩ x y φ,
      translate τ u ∈ TR.nonconstantDiscs (A := A) ⟨J, hJ⟩ x y φ :=
    fun τ u hu => TR.translate_mem_nonconstantDiscs hu τ
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := exists_dirichletIntegral_le A hJ T.contMDiff x y φ
  refine CPT.finite_unparametrizedModuli_of_seq_compact hμ
    ⟨μ, fun ν => ⟨huniq ν, fun h => h ▸ hμ'⟩, h0,
      fun n hn => ⟨inferInstance, inferInstance, FloerAnalysis.nonempty_chartedSpace (hchart n hn)⟩,
      fun τ u hu h => translate_free hu.2 h, hinv,
      isProperMap_translate (fun u hu => hu.2) hinv⟩ fun u hu => ?_
  refine (hasChainSubseq A hJ T (fun _ => hfree) hu fun n => hB _ (hu n)).exists_tendsto_translate
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (fun i => D.w_notMem i) hfree hμ
    (fun q r ψ v hv l n hn => ?_)
    (fun q hq r hr ψ hψ v hv hne ν hν => one_le_index A hp hp' hJ hreg
      (x := ⟨q, hq⟩) (y := ⟨r, hr⟩) hψ hv hne hν)
    T.isClosedEmbedding.isEmbedding hu
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hv
    (by rw [iUnion_union_distrib]; exact D.w_notMem l) hn

end FurtherNotions.SuturedPaths
