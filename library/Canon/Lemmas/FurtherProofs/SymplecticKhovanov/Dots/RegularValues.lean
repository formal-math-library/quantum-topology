/-
Almost every value is regular for a condition on the centres of discs.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.RegularDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.ChartChange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.LevelValues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Sign

/-!
# Regular values of a condition on discs

When all discs of a path are regular they form manifolds, and a smooth function of the sections of a
chart family is smooth there, for example the function of a condition at the centres.  Countably
many chart families see all discs, since the maps of the disc into a manifold have a countable base,
so by the theorem of Morse and Sard almost every complex number is a regular value of the condition.

## Main results

* `SeidelSmith.exists_nhds_ae_surjective_level`: near a disc with regular conditions almost every
  value of a smooth function of the sections is regular.
* `SeidelSmith.PointCondition.contDiffOn_centre`: the function at the centres of sections.
* `SeidelSmith.PointCondition.ae_isRegularValue`: almost every value is regular.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath evalAt)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap stripDomain chartLead
  chartZero linearisation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-- What holds for almost every value near each point of a set holds for almost every value on the
whole set. -/
theorem ae_forall_mem_of_nhdsWithin {α β : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace β] {μ : Measure β} {S : Set α} {P : β → α → Prop}
    (h : ∀ w ∈ S, ∃ N ∈ 𝓝[S] w, ∀ᵐ c ∂μ, ∀ v ∈ N, P c v) : ∀ᵐ c ∂μ, ∀ w ∈ S, P c w := by
  choose! N hN hP using h
  obtain ⟨t, htS, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hN
  filter_upwards [(ae_ball_iff ht).2 fun w hw => hP w (htS hw)] with c hc w hw
  obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.1 (hcov hw)
  exact hc v hv w hwv

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ}
  {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Conditions that are onto together with the linearised equation have at most the dimension of the
index of the disc. -/
theorem IsRegularOfIndex.finrank_le {n : ℕ} (h : IsRegularOfIndex p Tα Tβ J x y u n)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    {F : Type*} [AddCommGroup F] [Module ℝ F] {Λ : StripSections d p →ₗ[ℝ] F}
    (hs : Function.Surjective fun v => (linearisation Φ J ξ v, Λ v)) : Module.finrank ℝ F ≤ n := by
  obtain ⟨-, hfin, hn⟩ := h Φ Ψ V W ρ R hΦ ξ hξ
  rw [← hn]
  refine LinearMap.finrank_le_finrank_of_surjective
    (f := Λ.domRestrict (linearisation Φ J ξ).ker) fun z => ?_
  obtain ⟨v, hv⟩ := hs (0, z)
  exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv⟩

/-- **Near a disc with regular conditions** `g₁` on the sections of a chart family almost every
value of a further smooth function is regular on the discs with these conditions. -/
theorem exists_nhds_ae_surjective_level [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {O : Set (StripSections d p)} (hO : IsOpen O) {g₁ : StripSections d p → F}
    (hg₁ : ContDiffOn ℝ ∞ g₁ O) (hξO : ξ ∈ O)
    (hsurj : Function.Surjective fun v => (linearisation Φ J ξ v, fderiv ℝ g₁ ξ v))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {g : StripSections d p → G} (hg : ContDiffOn ℝ ∞ g O) :
    ∃ N ∈ 𝓝 u, ∀ᵐ c ∂μ, ∀ w ∈ N, IsDiscBetween Tα Tβ J x y w → ∃ η ∈ O, IsSectionOf Φ ρ η w ∧
      (g₁ η = g₁ ξ → g η = c → Function.Surjective fun v =>
        (linearisation Φ J η v, fderiv ℝ g₁ η v, fderiv ℝ g η v)) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have := FiniteDimensional.complete ℝ F
  have hfin := (hfred x y u hu Φ Ψ V W ρ R hΦ ξ hξ).finite_ker
  let P := EuclideanSpace ℝ (Fin 0)
  set E : StripSections d p → Lp (Fin d → ℂ) p (volume.restrict strip) :=
    fun η => stripMap (p := p) (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) (0, η)
  set U : Set (StripSections d p) :=
    {η | ((0 : P), η) ∈ stripDomain (d := d) (p := p) (univ : Set P) ρ}
  have hU₀ := TR.isOpen_stripDomain (d := d) hp hp' (isOpen_univ : IsOpen (univ : Set P)) ρ
  have hU : IsOpen U := hU₀.preimage (by fun_prop)
  have hsm := TR.contDiffOn_stripMap (p := p) hp hp' (hT.isStripCoeff_const hJ hΦ P)
  have hEsm : ContDiffOn ℝ ∞ E U :=
    hsm.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun η hη => hη
  have hder : ∀ η ∈ U ∩ O, fderiv ℝ (fun η => (E η, g₁ η)) η =
      (linearisation Φ J η).prod (fderiv ℝ g₁ η) := fun η hη =>
    ((((hsm.contDiffAt (hU₀.mem_nhds hη.1)).differentiableAt (by simp)).hasFDerivAt.comp η
      (hasFDerivAt_prodMk_right (0 : P) η)).prodMk
        ((hg₁.contDiffAt (hO.mem_nhds hη.2)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hξU : ξ ∈ U ∩ O := ⟨⟨mem_univ _, hξ.1⟩, hξO⟩
  have : FiniteDimensional ℝ (fderiv ℝ (fun η => (E η, g₁ η)) ξ).ker := by
    rw [hder ξ hξU]
    exact Submodule.finiteDimensional_of_le (S₂ := (linearisation Φ J ξ).ker)
      fun v hv => congrArg Prod.fst hv
  obtain ⟨N, hN, hNU, hae⟩ := exists_nhds_ae_surjective_prodMk μ (hU.inter hO)
    ((hEsm.mono inter_subset_left).prodMk (hg₁.mono inter_subset_right))
    (hg.mono inter_subset_right) hξU (by rwa [hder ξ hξU])
  have hzero : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p},
      IsDiscBetween Tα Tβ J x y w → IsSectionOf Φ ρ η w → E η = 0 := fun hw hη =>
    IsDiscBetween.stripMap_eq_zero (F := fun _ : P => J) hΦ hJ.1 hw hη
  refine ⟨_, (Continuous.prodMk_right J).continuousAt.eventually (hT.eventually_exists_section_mem
    hJ hfred hΦ hp hp' hu hξ hN), ?_⟩
  filter_upwards [hae] with c hc w hw hwd
  obtain ⟨⟨η, hη⟩, hall⟩ := hw hJ hwd
  have hηU := hNU (hall η hη)
  refine ⟨η, hηU.2, hη, fun hgη hgc z => ?_⟩
  obtain ⟨v, hv⟩ := hc η (hall η hη) (Prod.ext ((hzero hwd hη).trans (hzero hu hξ).symm) hgη) hgc
    ((z.1, z.2.1), z.2.2)
  rw [hder η hηU] at hv
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
  exact ⟨v, Prod.ext h3 (Prod.ext h4 h2)⟩

/-- **Near a regular disc** almost every value of a smooth function of the sections of a chart
family is regular on the discs. -/
theorem exists_nhds_ae_surjective_linearisation [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hsurj : Function.Surjective (linearisation Φ J ξ))
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    {O : Set (StripSections d p)} (hO : IsOpen O) {g : StripSections d p → G}
    (hg : ContDiffOn ℝ ∞ g O) (hξO : ξ ∈ O) :
    ∃ N ∈ 𝓝 u, ∀ᵐ c ∂μ, ∀ w ∈ N, IsDiscBetween Tα Tβ J x y w → ∃ η ∈ O, IsSectionOf Φ ρ η w ∧
      (g η = c → Function.Surjective fun v => (linearisation Φ J η v, fderiv ℝ g η v)) := by
  obtain ⟨N, hN, hae⟩ := exists_nhds_ae_surjective_level hp hp' hT hJ hfred hu hΦ hξ hO
    (g₁ := fun _ => (0 : Fin 0 → ℝ)) contDiffOn_const hξO (fun z => (hsurj z.1).imp fun v hv =>
      Prod.ext hv (Subsingleton.elim _ _)) μ hg
  refine ⟨N, hN, hae.mono fun c hc w hw hwd => ?_⟩
  obtain ⟨η, hηO, hη, hs⟩ := hc w hw hwd
  refine ⟨η, hηO, hη, fun hgc z => ?_⟩
  obtain ⟨v, hv⟩ := hs rfl hgc (z.1, 0, z.2)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  exact ⟨v, Prod.ext h1 (Prod.ext_iff.1 h2).2⟩

namespace PointCondition

variable (h : PointCondition d X)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The function at the centres of sections** of a chart family is smooth, and its derivative is
the form of the condition on the vector at the centre. -/
theorem contDiffOn_centre {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤) :
    IsOpen {η : StripSections d p | (centre, CR.rep η centre) ∈ V ∩ Φ ⁻¹' h.source} ∧
      ContDiffOn ℝ ∞ (fun η : StripSections d p => h.toFun (Φ (centre, CR.rep η centre)))
        {η | (centre, CR.rep η centre) ∈ V ∩ Φ ⁻¹' h.source} ∧
      ∀ η : StripSections d p, (centre, CR.rep η centre) ∈ V ∩ Φ ⁻¹' h.source → ∀ v,
        fderiv ℝ (fun η : StripSections d p => h.toFun (Φ (centre, CR.rep η centre))) η v =
          h.form (Φ (centre, CR.rep η centre))
            (GLUB.fibreDeriv Φ (centre, CR.rep η centre) (CR.rep v centre)) := by
  set ev : StripSections d p →L[ℝ] (Fin d → ℂ) := evalAt hp hp' ⟨centre, centre_mem_strip⟩
  have hO : IsOpen (V ∩ Φ ⁻¹' h.source) :=
    hΦ.contMDiffOn.continuousOn.isOpen_inter_preimage hΦ.isOpen_source h.isOpen_source
  have ha : ContDiff ℝ ∞ fun η : StripSections d p => (centre, ev η) :=
    contDiff_const.prodMk ev.contDiff
  have hs : ContDiffOn ℝ ∞ (h.toFun ∘ Φ) (V ∩ Φ ⁻¹' h.source) := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn.comp (hΦ.contMDiffOn.mono inter_subset_left) fun q hq => hq.2)
  refine ⟨hO.preimage ha.continuous, hs.comp ha.contDiffOn fun η hη => hη, fun η hη v => ?_⟩
  have h1 : HasFDerivAt (fun η : StripSections d p => (centre, ev η))
      ((0 : StripSections d p →L[ℝ] ℝ × ℝ).prod ev) η :=
    (hasFDerivAt_const _ _).prodMk ev.hasFDerivAt
  have h2 := ((hs.contDiffAt (hO.mem_nhds hη)).differentiableAt (by simp)).hasFDerivAt.comp η h1
  have h3 := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I' := 𝓘(ℝ, Fin d → ℂ))
    (I'' := 𝓘(ℝ, ℂ)) (centre, CR.rep η centre)
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hη.2)).mdifferentiableAt (by simp))
    ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hη.1)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h3
  exact (DFunLike.congr_fun h2.fderiv v).trans (DFunLike.congr_fun h3 ((0 : ℝ × ℝ), ev v))

/-- If the condition is cut out transversally in one chart family, it is in every other. -/
theorem isRegularAt_of_chart (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hu : IsDiscBetween Tα Tβ J x y u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective fun v => (linearisation Φ J ξ v, h.form (stripForm u centre)
      (GLUB.fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep v centre)))) :
    h.IsRegularAt p Tα Tβ J x y u := by
  intro Φ' Ψ' V' W' ρ' R' hΦ' ξ' hξ'
  obtain ⟨E, M, hM, hE⟩ := hT.exists_linearisation_change hJ hp hp' hu hΦ hΦ' hξ hξ'
  rintro ⟨f, z⟩
  obtain ⟨g, rfl⟩ := hM f
  obtain ⟨v, hv⟩ := hs (g, z)
  refine ⟨E v, Prod.ext ?_ ?_⟩
  · exact (hE v).1.trans (congrArg M (congrArg Prod.fst hv))
  · exact (congrArg (h.form (stripForm u centre)) ((hE v).2 centre centre_mem_strip)).trans
      (congrArg Prod.snd hv)

/-- **Near a disc** almost every value is regular. -/
theorem exists_nhds_ae_isRegularAt [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hreg : HasRegularDiscs p Tα Tβ J deg) (hu : IsDiscBetween Tα Tβ J x y u)
    (hc : stripForm u centre ∈ h.source) :
    ∃ O ∈ 𝓝 u, ∀ᵐ c : ℂ, ∀ w ∈ O, IsDiscBetween Tα Tβ J x y w →
      stripForm w centre ∈ h.fibre c → h.IsRegularAt p Tα Tβ J x y w := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hO, hg, hdg⟩ := h.contDiffOn_centre (p := p) hΦ hp hp'
  have hval : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {η : StripSections d p}, IsSectionOf Φ ρ η w →
      stripForm w centre = Φ (centre, CR.rep η centre) := fun hη => hη.2 _ centre_mem_strip
  obtain ⟨n, hn, -⟩ := hreg x y u hu
  obtain ⟨N, hN, hae⟩ := exists_nhds_ae_surjective_linearisation hp hp' hT hJ
    (hreg.hasFredholmDiscs hp hp') hu hΦ hξ (hn Φ Ψ V W ρ R hΦ ξ hξ).1 (volume : Measure ℂ) hO hg
    ⟨hΦ.subset_source ⟨centre_mem_strip, hξ.mem_ball _⟩, by rwa [mem_preimage, ← hval hξ]⟩
  refine ⟨N, hN, hae.mono fun c hc w hw hwd hwc => ?_⟩
  obtain ⟨η, hηO, hη, hs⟩ := hc w hw hwd
  refine h.isRegularAt_of_chart hT hJ hp hp' hwd hΦ hη ?_
  convert hs ((congrArg h.toFun (hval hη)).symm.trans hwc.2) using 2 with v
  rw [hdg η hηO v, hval hη]

/-- **Almost every value is regular.** -/
theorem ae_isRegularValue [T2Space X] [SecondCountableTopology X]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hfin : (Tα ∩ Tβ).Finite) (hreg : HasRegularDiscs p Tα Tβ J deg) :
    ∀ᵐ c : ℂ, h.IsRegularValue p Tα Tβ J c := by
  have hpair : ∀ x y, ∀ᵐ c : ℂ, ∀ u ∈ {u | IsDiscBetween Tα Tβ J x y u ∧
      stripForm u centre ∈ h.source}, stripForm u centre ∈ h.fibre c →
        h.IsRegularAt p Tα Tβ J x y u := fun x y => ae_forall_mem_of_nhdsWithin fun u hu => by
    obtain ⟨O, hO, hc⟩ := h.exists_nhds_ae_isRegularAt hp hp' hT hJ hreg hu.1 hu.2
    exact ⟨_, inter_mem_nhdsWithin _ hO, hc.mono fun c hc w hw => hc w hw.2 hw.1.1⟩
  filter_upwards [(ae_ball_iff hfin.countable).2 fun x _ => (ae_ball_iff hfin.countable).2
    fun y _ => hpair x y] with c hc x y u hu hcu
  exact hc x hu.left_mem y hu.right_mem u ⟨hu, hcu.1⟩ hcu

end PointCondition

end SeidelSmith
