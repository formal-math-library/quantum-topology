/-
The index of a holomorphic disk in a family of charts.
-/
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Canon.Lemmas.Links2.DiskIndex.FrameIndependence
import Canon.Published2.DiskIndex

/-!
# The index of a holomorphic disk in a family of charts

The proofs about moduli spaces write the equation of holomorphic disks in a family of charts along
the strip and differentiate it there, `FloerAnalysis.TR.linearisation`. Their property
`FarFloer.Based.TR.HasDiscIndex` says that the derivative at a disk is Fredholm and that its index
is the Maslov index. Officially the index of a disk is that of the linearised equation in a frame of
the tangent spaces along the disk, `Published2.DiskIndex.HasIndex`.

The derivatives of the charts are such a frame, and the index does not depend on the frame; so both
notions agree.

## Main results

* `Published2.Links.DiskIndex.hasIndex_iff`: the index of one disk.
* `Published2.Links.DiskIndex.hasDiscIndex_iff`: the property of the proofs in official words.
-/

open FloerAnalysis HeegaardFloer MeasureTheory Metric Set TR
open scoped ContDiff ENNReal Manifold

namespace Published2.Links.DiskIndex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The index in a family of charts.** Let `2 < p < ∞`, and let a holomorphic disk that is smooth
up to the boundary with exponential ends be given by the section `ξ` in a family of charts `Φ`. Then
the disk has the index `n` if and only if the derivative at `ξ` of the equation in the charts is a
Fredholm operator of index `n`. -/
theorem hasIndex_iff (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => J) (chartZero Φ fun _ => J))
    (hw : IsWhitneyDisk Tα Tβ x y u) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) {n : ℤ} :
    DiskIndex.HasIndex p J (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα Tβ x y) u n ↔
      (linearisation Φ J ξ).IsFredholm ∧ (linearisation Φ J ξ).toLinearMap.index = n := by
  have hspan : Submodule.span ℝ (realVectors d) = CR.realSubspace d :=
    Submodule.span_eq (CR.realSubspace d)
  have hzero := stripMap_eq_zero_of_isSectionOf h (c := (0 : EuclideanSpace ℝ (Fin 0)))
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hJ.1 hu hξ
  obtain ⟨r, hrρ, hr⟩ := hξ.1
  obtain ⟨hb, -, -, -, -⟩ := Transverse.exists_bounds_section h hsm hends hξ
  set f := CR.rep ξ
  have hf : ContDiffOn ℝ ∞ f strip := (hb.1 ()).of_le le_rfl
  have hfr : ∀ q ∈ strip, ‖f q‖ ≤ r := fun q _ => hr q
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr 0)
  have hsmall : ∀ q ∈ strip, ‖f q‖ < ρ := fun q _ => (hr q).trans_lt hrρ
  have hP := Transverse.hasUniformDerivBounds_chartPotential h hJ hab hr0 hrρ hb hfr
  have hA := Transverse.hasUniformDerivBounds_comp_section (R := R + 1) hr0 hrρ
    (Transverse.contDiffOn_chartPotential h hJ).1
    (fun s hs t ht v hv =>
      (hab.static_pos s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1)
    (fun s hs t ht v hv =>
      (hab.static_neg s hs t ht ((0 : EuclideanSpace ℝ (Fin 0)), v) ⟨mem_univ _, hv⟩).1) hb hfr
  obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
  obtain ⟨CP, -, hCP⟩ := hP.exists_norm_le
  have hr' := Transverse.isOver_chartRep hJ h hab hw hsm hends hξ
  have hl' : (Transverse.chartRep Φ J f).IsLinearization J :=
    Transverse.isLinearization_chartRep h hJ hf hsmall fun q hq =>
      (contDiffOn_rep_of_stripMap_eq_zero hp hp' hab ⟨mem_univ _, r, hrρ, hr⟩ hzero).2 q hq.1
  have hm' : ∀ q ∈ strip, (Transverse.chartRep Φ J f).map q = diskExtension u (stripPoint q) :=
    fun q hq => (hξ.2 q hq).symm.trans (Transverse.diskExtension_stripPoint u q).symm
  have hD : CauchyRiemannType.IsRealCauchyRiemann
      (fun q => ((Transverse.chartRep Φ J f).coframe q).comp
        ((J q.1 ((Transverse.chartRep Φ J f).map q)).comp ((Transverse.chartRep Φ J f).frame q)))
      (Transverse.chartRep Φ J f).potential (linearisation Φ J ξ) := by
    refine ⟨fun η hη => hη.1, fun q hq v => hab.sq_lead q hq ((0 : EuclideanSpace ℝ (Fin 0)), f q)
      ⟨mem_univ _, mem_ball_zero_iff.2 (hsmall q hq)⟩ v, fun η => ?_⟩
    rw [linearisation, Transverse.linearisation_eq_linOperator hp hp' hJ h hab hsm hends hξ]
    exact linOperator_ae_eq (hA.1 ()).continuousOn (hP.1 ()).continuousOn
      ⟨max CA CP, fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _),
        (hCP () q hq).trans (le_max_right _ _)⟩⟩ η
  unfold DiskIndex.HasIndex
  rw [hspan]
  constructor
  · rintro ⟨-, r₁, D, hr₁, hm₁, hl₁, hD₁, hF, rfl⟩
    have key := fun D D' => DiskIndex.isFredholm_index_eq (p := p) (D := D) (D' := D') hr' hr₁
      (fun q hq => (hm₁ q hq).trans (hm' q hq).symm) hJ hl' hl₁
    rw [hspan] at key
    exact key _ _ hD hD₁ hF
  · exact fun hF => ⟨⟨hJ, hw, rfl, hu⟩, _, _, hr', hm', hl', hD, hF⟩

open FarFloer.Based in
/-- **The index of the disks of a diagram.** For a Heegaard diagram and `2 < p < ∞` the proofs state
that in every family of charts the linearised equation at a holomorphic disk is Fredholm, with the
Maslov index as its index. In official words: every holomorphic disk has an index, and it is the
Maslov index of the class of the disk. -/
theorem hasDiscIndex_iff {D : BasedDiagram} (A : FarFloer.Based.AnalyticData D) (hp : 2 < p)
    (hp' : p ≠ ⊤) : FarFloer.Based.TR.HasDiscIndex A p ↔
      ∀ (J : A.PathsOf) (x y : D.Generator)
        (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 φ,
          ∃ n, DiskIndex.HasIndex p J.1 φ u n ∧
            ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → n = μ := by
  constructor
  · rintro hI J x y _ u ⟨-, hw, rfl, hu⟩
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := GLUA.hasDiscCharts A p J x y u ⟨hw, hu⟩
    obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y J u ⟨hw, hu⟩
    obtain ⟨hF, hμ⟩ := hI J x y u ⟨hw, hu⟩ Φ Ψ V W ρ R h ξ hξ
    exact ⟨_, (hasIndex_iff hp hp' J.2.1 h (TR.isStripCoeff_const h _ J) hw hu hsm hends hξ).2
      ⟨hF, rfl⟩, hμ⟩
  · intro hI J x y u hu Φ Ψ V W ρ R h ξ hξ
    obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y J u hu
    obtain ⟨n, hn, hμ⟩ := hI J x y _ u ⟨J.2.1, hu.1, rfl, hu.2⟩
    obtain ⟨hF, rfl⟩ := (hasIndex_iff hp hp' J.2.1 h (TR.isStripCoeff_const h _ J) hu.1 hu.2 hsm
      hends hξ).1 hn
    exact ⟨hF, hμ⟩

end Published2.Links.DiskIndex
