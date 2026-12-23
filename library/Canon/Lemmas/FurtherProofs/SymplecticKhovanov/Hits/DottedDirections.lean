/-
Velocities at discs with zeros at a moving point and conditions on the centre.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.GenericPoints

/-!
# Zeros at a moving point and conditions on the centre

Along a disc holomorphic functions have zeros of given orders at a moving point, and smooth
functions vanish at the centre, which is another point.  The conditions at the two points do not
disturb each other, so the velocities complete the range of the linearised equation together with
all of them.

## Main definitions

* `SeidelSmith.IsDottedPair`: discs with these zeros.

## Main results

* `SeidelSmith.IsStraightPair.exists_dottedDirections`: **the velocities**.
-/

open Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open HeegaardFloer.PathCoefficients
open FloerAnalysis.GLUB (flatDeriv flatPath fibreDeriv)
open FloerAnalysis.Orientation (chartDeriv IsTamedPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeidelSmith

open PointCondition

/-- The operator of a representative sees the sections near a point only. -/
theorem operator_eq_of_eventuallyEq {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] (r : StripRep d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {ζ ζ' : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (h : ζ =ᶠ[𝓝 q] ζ') :
    r.operator J ζ q = r.operator J ζ' q := by
  simp only [StripRep.operator, h.eq_of_nhds,
    (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h.eq_of_nhds]

/-- **Vertical fields** near a point of the strip with a given value there. -/
theorem exists_verticalField {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)}
    {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)} (hQE : IsFibred p D Q E) {z : ℝ × ℝ}
    {O : Set (ℝ × ℝ)} (hO : O ∈ 𝓝 z) (hOs : O ⊆ openStrip) {e : Fin d → ℂ} (he : Q z e = 0) :
    ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ O ∧
      (∀ q ∈ HeegaardFloer.strip, Q q (ζ q) = 0) ∧ ζ z = e := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hO
  let χ : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  have hχ : tsupport (χ : ℝ × ℝ → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (half_lt_self hδ)).trans hsub
  have hs : tsupport (fun q => χ q • verticalPart Q E q e) ⊆ tsupport (χ : ℝ × ℝ → ℝ) :=
    tsupport_smul_subset_left _ _
  refine ⟨fun q => χ q • verticalPart Q E q e, contDiff_iff_contDiffAt.2 fun q => ?_,
    χ.hasCompactSupport.smul_right, hs.trans hχ, fun q hq => ?_, ?_⟩
  · by_cases hq : q ∈ tsupport (χ : ℝ × ℝ → ℝ)
    · have h1 := hQE.contDiffOn_verticalPart.contDiffAt
        (mem_of_superset (isOpen_openStrip.mem_nhds (hOs (hχ hq))) TR.openStrip_subset_strip)
      exact χ.contDiff.contDiffAt.smul (h1.clm_apply contDiffAt_const)
    · refine (contDiffAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with z hz
      simp [hz]
  · rw [map_smul, hQE.proj_verticalPart hq, smul_zero]
  · refine (congrArg₂ (· • ·) (χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le))
      (show verticalPart Q E z e = e - E z (Q z e) from rfl)).trans ?_
    rw [he, map_zero, sub_zero, one_smul]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {κ κ' : Type*}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {P : Type}

/-- Along the disc `v.2` the functions `f i` have zeros of the orders `o i` at the point that `q`
gives for the parameter `v.1`, in the region `R`, and the functions `h i` vanish at the centre,
which is another point. -/
structure IsDottedPair (R : Set (ℝ × X)) (f : κ → X → ℂ) (o : κ → ℕ) (q : P → ℂ)
    (h : κ' → PointCondition d X) (v : P × C(closedBall (0 : ℂ) 1, X)) : Prop
    extends IsJetPair R f o q v where
  ne_centre : Complex.equivRealProdCLM (q v.1) ≠ centre
  mem_fibre : ∀ i, stripForm v.2 centre ∈ (h i).fibre 0

/-- A disc about a point of the strip, small enough for an open set of points, off two points. -/
theorem exists_closedBall_of_ne {R : Set (ℝ × X)} (hR : IsOpen R) (u : C(closedBall (0 : ℂ) 1, X))
    {a : ℂ} (ha : a.re ∈ Ioo (0 : ℝ) 1)
    (haR : (a.re, stripForm u (Complex.equivRealProdCLM a)) ∈ R) {z₀ z₁ : ℝ × ℝ}
    (hz₀ : Complex.equivRealProdCLM a ≠ z₀) (hz₁ : Complex.equivRealProdCLM a ≠ z₁) :
    ∃ ρ > 0, ∀ b ∈ closedBall a ρ, Complex.equivRealProdCLM b ≠ z₀ ∧
      Complex.equivRealProdCLM b ≠ z₁ ∧ b.re ∈ Ioo (0 : ℝ) 1 ∧
        (b.re, stripForm u (Complex.equivRealProdCLM b)) ∈ R ∧
          stripForm u (Complex.equivRealProdCLM b) ∈
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u (Complex.equivRealProdCLM a))).source := by
  obtain ⟨ρ, hρ, h⟩ := exists_closedBall (d := d) hR u ha haR hz₀
  obtain ⟨ρ', hρ', h'⟩ := exists_closedBall (d := d) hR u ha haR hz₁
  exact ⟨min ρ ρ', lt_min hρ hρ', fun b hb =>
    ⟨(h b (closedBall_subset_closedBall (min_le_left _ _) hb)).1,
      h' b (closedBall_subset_closedBall (min_le_right _ _) hb)⟩⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {R : Set (ℝ × X)} {f : κ → X → ℂ} {N : Set X} {o : κ → ℕ} {q : P → ℂ}
  {h : κ' → PointCondition d X} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Sections that vary the jets and have a given value at the centre.** -/
theorem IsComplexOn.exists_dottedSection [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hR : IsComplexOn J R) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) (hr : r.IsOver φ)
    (hmap : ∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension u (stripPoint q))
    (hlin : r.IsLinearization J)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    (ho : ∀ i, o i ≤ 1) {a : ℂ} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : ρ < ρ') (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hb : ∀ z ∈ closedBall a ρ', z.re ∈ Ioo (0 : ℝ) 1 ∧
      (z.re, r.map (Complex.equivRealProdCLM z)) ∈ R ∧ r.map (Complex.equivRealProdCLM z) ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (Complex.equivRealProdCLM a))).source)
    (hbc : ∀ z ∈ closedBall a ρ', Complex.equivRealProdCLM z ≠ centre) {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ v ∈ W, ∀ i, o i = k →
      derivAt (E := Fin d → ℂ) (f i) (r.map (Complex.equivRealProdCLM a)) v = b i)
    (hWc : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W → v ∈ W) {m : ℕ} {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)}
    {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)} (hQE : IsFibred p (r.operator J) Q E)
    (hQW : ∀ q ∈ HeegaardFloer.strip, ∀ e, Q q e = 0 ↔ r.frame q e ∈ W) (b : κ → ℂ)
    {e : Fin d → ℂ} (he : r.frame centre e ∈ W) :
    ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ openStrip ∧
      (∀ q ∈ HeegaardFloer.strip, r.frame q (ζ q) ∈ W) ∧
      (∀ q ∈ Complex.equivRealProdCLM '' closedBall a ρ, r.operator J ζ q = 0) ∧
      (∀ i, cauchyJet a ρ (o i) a
        (SymplecticKhovanov.planeForm id (variation (f i) r ζ)) = b i) ∧ ζ centre = e := by
  obtain ⟨ζ, h1, h2, h3, h4, h5, h6⟩ := hR.exists_section_cauchyJet hJ hu hr hmap hlin hf ho hρ hρ'
    hRN hb hW hWc b
  have hK := (isCompact_closedBall a ρ').image Complex.equivRealProdCLM.continuous
  have hO : openStrip \ Complex.equivRealProdCLM '' closedBall a ρ' ∈ 𝓝 centre := by
    refine (isOpen_openStrip.sdiff hK.isClosed).mem_nhds ⟨⟨by norm_num [centre], mem_univ _⟩, ?_⟩
    rintro ⟨z, hz, h⟩
    exact hbc z hz h
  obtain ⟨η, h1', h2', h3', h4', h5'⟩ :=
    exists_verticalField hQE hO sdiff_subset ((hQW centre centre_mem_strip e).2 he)
  have hη : ∀ q ∈ Complex.equivRealProdCLM '' closedBall a ρ', η =ᶠ[𝓝 q] 0 := fun q hq =>
    notMem_tsupport_iff_eventuallyEq.1 fun h => (h3' h).2 hq
  have hsub : Complex.equivRealProdCLM '' closedBall a ρ ⊆
      Complex.equivRealProdCLM '' closedBall a ρ' :=
    image_mono (closedBall_subset_closedBall hρ'.le)
  refine ⟨ζ + η, h1.add h1', h2.add h2', (tsupport_add ζ η).trans (union_subset (h3.trans ?_)
    (h3'.trans sdiff_subset)), fun q hq => ?_, fun q hq => ?_, fun i => ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hb z (ball_subset_closedBall hz)).1, mem_univ _⟩
  · rw [Pi.add_apply, map_add]
    exact W.add_mem (h4 q) ((hQW q hq _).1 (h4' q hq))
  · refine (operator_eq_of_eventuallyEq r J (ζ' := ζ) ?_).trans (h5 q hq).self_of_nhds
    filter_upwards [hη q (hsub hq)] with z hz
    rw [Pi.add_apply, hz, Pi.zero_apply, add_zero]
  · refine (cauchyJet_congr hρ.le fun z hz => ?_).trans (h6 i)
    have h7 := (hη _ (hsub (mem_image_of_mem _ (sphere_subset_closedBall hz)))).self_of_nhds
    change variation (f i) r (ζ + η) _ = variation (f i) r ζ _
    rw [variation, Pi.add_apply, h7, Pi.zero_apply, add_zero]
    rfl
  · have h7 : ζ centre = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      obtain ⟨z, hz, hzc⟩ := h3 h
      exact hbc z (ball_subset_closedBall hz) hzc
    rw [Pi.add_apply, h5', h7, zero_add]

/-- These sections in the coordinates of a chart family. -/
theorem IsComplexOn.exists_dottedSection_chart [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
    {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {V' : Set ((ℝ × ℝ) × X)} {ρ T : ℝ}
    (hT : IsStraightPair (d := d) Tα Tβ) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V V' ρ T) {u : C(closedBall (0 : ℂ) 1, X)}
    (hR : IsComplexOn J R) (hJ : IsTamedPath Tα Tβ J) (hu : IsDiscBetween Tα Tβ J x y u)
    {ξ : StripSections d p} (hsec : IsSectionOf Φ ρ ξ u)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    (ho : ∀ i, o i ≤ 1) {a : ℂ} {r₀ R₀ : ℝ} (hr₀ : 0 < r₀) (hR₀ : r₀ < R₀) (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hball : ∀ b ∈ closedBall a R₀, Complex.equivRealProdCLM b ≠ centre ∧ b.re ∈ Ioo (0 : ℝ) 1 ∧
      (b.re, stripForm u (Complex.equivRealProdCLM b)) ∈ R ∧
        stripForm u (Complex.equivRealProdCLM b) ∈
          (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u (Complex.equivRealProdCLM a))).source)
    {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ v ∈ W, ∀ i, o i = k →
      derivAt (E := Fin d → ℂ) (f i) (stripForm u (Complex.equivRealProdCLM a)) v = b i)
    (hWc : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W → v ∈ W)
    (hW' : ∀ c : κ' → ℂ, ∃ e ∈ W, ∀ i, (h i).form (stripForm u centre) e = c i) {m : ℕ}
    {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)} {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hQE : IsFibred p ((Transverse.chartRep Φ J (CR.rep ξ)).operator J) Q E)
    (hQW : ∀ q ∈ HeegaardFloer.strip, ∀ e, Q q e = 0 ↔ fibreDeriv Φ (q, CR.rep ξ q) e ∈ W)
    (b : κ → ℂ) (c : κ' → ℂ) :
    ∃ ζ : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ openStrip ∧
      (∀ q ∈ HeegaardFloer.strip, fibreDeriv Φ (q, CR.rep ξ q) (ζ q) ∈ W) ∧
      (∀ q ∈ Complex.equivRealProdCLM '' closedBall a r₀,
        (Transverse.chartRep Φ J (CR.rep ξ)).operator J ζ q = 0) ∧
      (∀ i, (cauchyJet a r₀ (o i) a fun b => derivAt (E := Fin d → ℂ) (f i)
        (Φ (Complex.equivRealProdCLM b, CR.rep ξ (Complex.equivRealProdCLM b)))
        (fibreDeriv Φ (Complex.equivRealProdCLM b, CR.rep ξ (Complex.equivRealProdCLM b))
          (ζ (Complex.equivRealProdCLM b)))) = b i) ∧
      ∀ i, (h i).form (Φ (centre, CR.rep ξ centre))
        (fibreDeriv Φ (centre, CR.rep ξ centre) (ζ centre)) = c i := by
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJ hp hp' hu hΦ hsec
  have hr := (hT.linearisation_eq hJ hp hp' hu hΦ hsec).1
  have hmap : ∀ q ∈ HeegaardFloer.strip,
      (Transverse.chartRep Φ J (CR.rep ξ)).map q = stripForm u q := fun q hq => (hsec.2 q hq).symm
  have hs : ∀ z ∈ closedBall a R₀, Complex.equivRealProdCLM z ∈ HeegaardFloer.strip := fun z hz =>
    ⟨Ioo_subset_Icc_self (hball z hz).2.1, mem_univ _⟩
  have has := hmap _ (hs a (mem_closedBall_self (hr₀.trans hR₀).le))
  obtain ⟨e', he, hec⟩ := hW' c
  obtain ⟨e, rfl⟩ :=
    (hΦ.isInvertible _ (hΦ.rep_mem_source hsec centre_mem_strip)).surjective e'
  obtain ⟨ζ, h1, h2, h3, h4, h5, h6, h7⟩ := hR.exists_dottedSection hJ.1 hu.isHolomorphicDisk hr hm
    hl hf ho hr₀ hR₀ hRN (fun z hz => by
      obtain ⟨-, h1, h2⟩ := hball z hz
      rw [hmap _ (hs z hz), has]
      exact ⟨h1, h2⟩) (fun z hz => (hball z hz).1) (has ▸ hW) hWc hQE hQW b he
  refine ⟨ζ, h1, h2, h3, h4, h5, h6, fun i => ?_⟩
  rw [h7, ← hsec.2 centre centre_mem_strip]
  exact hec i

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The conditions on sections are smooth, and these are their derivatives. -/
theorem contDiffOn_dottedValue [Fintype κ] [Fintype κ'] [FiniteDimensional ℝ P] {Tα Tβ : Set X}
    {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {V' : Set ((ℝ × ℝ) × X)} {ρ T : ℝ}
    (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V V' ρ T) (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i)) (hR : IsOpen R)
    (hRN : ∀ b ∈ R, b.2 ∈ N) (hq : ContDiff ℝ ∞ q) (h : κ' → PointCondition d X) {a : ℂ} {r : ℝ}
    (ha : ∀ b ∈ closedBall a r, b.re ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r) :
    IsOpen (jetDomain (p := p) R Φ V a r q ∩ centreDomain P p h Φ V) ∧
      ContDiffOn ℝ ∞ (fun z : P × StripSections d p =>
        (jetValue f o Φ a r q z, centreValues h Φ z)) (jetDomain R Φ V a r q ∩
          centreDomain P p h Φ V) ∧
      ∀ z ∈ jetDomain (p := p) R Φ V a r q ∩ centreDomain P p h Φ V, ∀ ζ,
        fderiv ℝ (fun z : P × StripSections d p =>
          (jetValue f o Φ a r q z, centreValues h Φ z)) z (0, ζ) =
            (fun i => cauchyJet a r (o i) (q z.1) fun b => derivAt (E := Fin d → ℂ) (f i)
              (Φ (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b)))
              (fibreDeriv Φ (Complex.equivRealProdCLM b, CR.rep z.2 (Complex.equivRealProdCLM b))
                (CR.rep ζ (Complex.equivRealProdCLM b))),
            fun i => (h i).form (Φ (centre, CR.rep z.2 centre))
              (fibreDeriv Φ (centre, CR.rep z.2 centre) (CR.rep ζ centre))) := by
  obtain ⟨hD, hDs, hDd⟩ := contDiffOn_jetValue (p := p) (f := f) (o := o) hp hp' hΦ.isOpen_source
    hΦ.contMDiffOn hN (fun i => (hf i).contMDiffOn) hR hRN hq ha hr
  obtain ⟨hC, hCs, hCd⟩ := contDiffOn_centreValues (P := P) hΦ hp hp' h
  refine ⟨hD.inter hC, (hDs.mono inter_subset_left).prodMk (hCs.mono inter_subset_right),
    fun z hz ζ => ?_⟩
  have h1 := ((hDs.contDiffAt (hD.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hCs.contDiffAt (hC.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
  rw [(h1.prodMk h2).fderiv]
  exact Prod.ext (hDd z hz.1 ζ) (hCd z hz.2 (0, ζ))

/-- Velocities that complete the range together with the derivatives of the conditions. -/
theorem IsStraightPair.exists_dottedSpan [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [Finite κ] [Finite κ'] {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {V' : Set ((ℝ × ℝ) × X)}
    {ρ T : ℝ} (hT : IsStraightPair (d := d) Tα Tβ) (hfred : HasFredholmDiscs p Tα Tβ J)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V V' ρ T)
    {u : C(closedBall (0 : ℂ) 1, X)} (hR : IsComplexOn J R) (hJ : IsTamedPath Tα Tβ J)
    (hu : IsDiscBetween Tα Tβ J x y u) {ξ : StripSections d p} (hsec : IsSectionOf Φ ρ ξ u)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    (ho : ∀ i, o i ≤ 1) {a : ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀) (hRN : ∀ b ∈ R, b.2 ∈ N) {z₀ : ℝ × ℝ}
    (hball : ∀ b ∈ closedBall a R₀, Complex.equivRealProdCLM b ≠ z₀ ∧
      Complex.equivRealProdCLM b ≠ centre ∧ b.re ∈ Ioo (0 : ℝ) 1 ∧
        (b.re, stripForm u (Complex.equivRealProdCLM b)) ∈ R ∧
          stripForm u (Complex.equivRealProdCLM b) ∈
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u (Complex.equivRealProdCLM a))).source)
    {W : Submodule ℂ (Fin d → ℂ)}
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ v ∈ W, ∀ i, o i = k →
      derivAt (E := Fin d → ℂ) (f i) (stripForm u (Complex.equivRealProdCLM a)) v = b i)
    (hWc : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W → v ∈ W)
    (hW' : ∀ c : κ' → ℂ, ∃ e ∈ W, ∀ i, (h i).form (stripForm u centre) e = c i) {m : ℕ}
    {Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)} {E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hQE : IsFibred p ((Transverse.chartRep Φ J (CR.rep ξ)).operator J) Q E)
    (hQW : ∀ q ∈ HeegaardFloer.strip, ∀ e, Q q e = 0 ↔ fibreDeriv Φ (q, CR.rep ξ q) e ∈ W)
    {Λ : StripSections d p →L[ℝ] (κ → ℂ) × (κ' → ℂ)} (hΛ : ∀ η, Λ η =
      (fun i => cauchyJet a (R₀ / 2) (o i) a fun b => derivAt (E := Fin d → ℂ) (f i)
        (Φ (Complex.equivRealProdCLM b, CR.rep ξ (Complex.equivRealProdCLM b)))
        (fibreDeriv Φ (Complex.equivRealProdCLM b, CR.rep ξ (Complex.equivRealProdCLM b))
          (CR.rep η (Complex.equivRealProdCLM b))),
        fun i => (h i).form (Φ (centre, CR.rep ξ centre))
          (fibreDeriv Φ (centre, CR.rep ξ centre) (CR.rep η centre)))) {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hz₀c : z₀ ≠ centre) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm u z ≠ x ∧ stripForm u z ≠ y ∧
      ∀ t, stripForm u (z.1, t) = stripForm u z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w ∈ W, ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        ContinuousAt (coefficients Z₀ (stripForm u z)) q) ∧ (∀ s q e, flatPath Z₀ s q e ∈ W) ∧
      flatPath Z₀ z.1 (stripForm u z) (flatDeriv (stripForm u) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm u z) (stripForm u z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm u z) f Z₀ (vel y J)) :
    ∃ (n : ℕ) (Y' : Fin n → Y) (hm : ∀ i, MemLp
        (velocityTerm Φ (vel (Y' i) J) (stripForm u) (CR.rep ξ)) p (volume.restrict strip)),
      ∀ η c, ∃ (ξ' : StripSections d p) (a : Fin n → ℝ),
        linearisation Φ J ξ ξ' + ∑ i, a i • (hm i).toLp _ = η ∧ Λ ξ' = c := by
  cases nonempty_fintype κ
  cases nonempty_fintype κ'
  have hr₀ := half_pos hR₀
  have hsub : closedBall a (R₀ / 2) ⊆ closedBall a R₀ := closedBall_subset_closedBall (by linarith)
  have hK := (isCompact_closedBall a (R₀ / 2)).image Complex.equivRealProdCLM.continuous
  set S := Complex.equivRealProdCLM '' closedBall a (R₀ / 2)
  have hS : ∀ z ∈ S, z ≠ z₀ ∧ z ≠ centre := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨(hball b (hsub hb)).1, (hball b (hsub hb)).2.1⟩
  refine hT.exists_constrained_directions hJ hfred hp hp' hu hΦ hsec (V := fun _ => W) hQE hQW
    (Λ := Λ) (Ω := (openStrip \ S) \ {centre})
    ((isOpen_openStrip.sdiff hK.isClosed).sdiff isClosed_singleton) ?_
    (sdiff_subset.trans sdiff_subset) ?_ ?_
    (U := (U \ S) \ {centre}) ((hU.sdiff hK.isClosed).sdiff isClosed_singleton)
    ⟨z₀, ⟨hz₀, fun h => (hS z₀ h).1 rfl⟩, hz₀c⟩
    (sdiff_subset_sdiff_left (sdiff_subset_sdiff_left hUs)) (fun z hz => hinj z hz.1.1)
    fun z hz => hvel z hz.1.1
  · exact isPreconnected_sdiff_singleton (isOpen_openStrip.sdiff hK.isClosed)
      (isPreconnected_openStrip_sdiff hr₀ (half_lt_self hR₀) fun b hb => (hball b hb).2.2.1) _
  · intro η h1
    rw [hΛ]
    refine Prod.ext (funext fun i => (cauchyJet_congr (G := 0) hr₀.le fun b hb => ?_).trans
      (by simp [cauchyJet, circleIntegral])) (funext fun i => ?_)
    · beta_reduce
      rw [h1 _ fun h => h.1.2 (mem_image_of_mem _ (sphere_subset_closedBall hb)), map_zero]
      exact map_zero (derivAt (f i) _)
    · beta_reduce
      rw [h1 _ fun h => h.2 rfl, map_zero]
      exact map_zero _
  · rintro ⟨b, c⟩
    obtain ⟨ζ, h1, h2, h3, h4, h5, h6, h7⟩ := hR.exists_dottedSection_chart hT hp hp' hΦ hJ hu hsec
      hf ho hr₀ (half_lt_self hR₀) hRN (fun b hb => (hball b hb).2) hW hWc hW' hQE hQW b c
    refine ⟨ζ, h1, h2, h3, h4, ?_, fun η hη => ?_⟩
    · filter_upwards [TR.ae_mem_openStrip, ae_restrict_of_ae
        (compl_mem_ae_iff.2 (measure_singleton centre))] with q hq hqc hqΩ
      exact h5 q (by_contra fun h => hqΩ ⟨⟨hq, h⟩, hqc⟩)
    · rw [hΛ, hη]
      exact Prod.ext (funext h6) (funext h7)

/-- **Velocities at discs with zeros at a moving point and conditions on the centre.** -/
theorem IsStraightPair.exists_dottedDirections [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [Fintype κ] [Fintype κ'] [FiniteDimensional ℝ P] {Tα Tβ : Set X}
    (hT : IsStraightPair (d := d) Tα Tβ) {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (h𝒥 : ∀ K ∈ 𝒥, IsTamedPath Tα Tβ K ∧ IsComplexOn K R) (hJ : J ∈ 𝒥)
    (hfred : HasFredholmDiscs p Tα Tβ J) (hp : 2 < p) (hp' : p ≠ ⊤) (hN : IsOpen N)
    (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hf : ∀ i, IsHolomorphicFunction (complexStructurePath (d := d) X) N (f i))
    (ho : ∀ i, o i ≤ 1) (hq : ContDiff ℝ ∞ q) {v : P × C(closedBall (0 : ℂ) 1, X)}
    (hv : IsDottedPair R f o q h v) {x y : X} (hu : IsDiscBetween Tα Tβ J x y v.2)
    {W : Submodule ℂ (Fin d → ℂ)}
    (hWc : ∀ x₀ x : X, x ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source → ∀ v,
      chartDeriv (d := d) x₀ x v ∈ W → v ∈ W)
    (hW : ∀ (k : ℕ) (b : κ → ℂ), ∃ e ∈ W, ∀ i, o i = k → derivAt (E := Fin d → ℂ) (f i)
      (stripForm v.2 (Complex.equivRealProdCLM (q v.1))) e = b i)
    (hW' : ∀ c : κ' → ℂ, ∃ e ∈ W, ∀ i, (h i).form (stripForm v.2 centre) e = c i) {m : ℕ}
    (hfib : ∀ r : StripRep d X,
      r.IsOver (Quot.mk _ ⟨v.2, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) →
      (∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension v.2 (HeegaardFloer.stripPoint q)) →
      r.IsLinearization J → ∃ (Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin m → ℂ))
        (E : ℝ × ℝ → (Fin m → ℂ) →L[ℝ] (Fin d → ℂ)), IsFibred p (r.operator J) Q E ∧
          ∀ q ∈ HeegaardFloer.strip, ∀ e, Q q e = 0 ↔ r.frame q e ∈ W) {Y : Type*}
    {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUs : U ⊆ openStrip)
    (hinj : ∀ z ∈ U, stripForm v.2 z ≠ x ∧ stripForm v.2 z ≠ y ∧
      ∀ t, stripForm v.2 (z.1, t) = stripForm v.2 z → t = z.2)
    (hvel : ∀ z ∈ U, ∀ w ∈ W, ∃ Z₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X,
      (∀ᶠ q in 𝓝 (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm v.2 z) (stripForm v.2 z)),
        ContinuousAt (coefficients Z₀ (stripForm v.2 z)) q) ∧ (∀ s q e, flatPath Z₀ s q e ∈ W) ∧
      flatPath Z₀ z.1 (stripForm v.2 z) (flatDeriv (stripForm v.2) z (0, 1)) = w ∧ ∃ r > 0,
      ∀ f : ContDiffBump (z.1, extChartAt 𝓘(ℝ, Fin d → ℂ) (stripForm v.2 z) (stripForm v.2 z)),
        f.rOut ≤ r → ∃ y, IsCutOffOf (stripForm v.2 z) f Z₀ (vel y J)) :
    ∃ L : LocalConditions p ((κ → ℂ) × (κ' → ℂ)) Tα Tβ 𝒥 {v | IsDottedPair R f o q h v} x y,
      L.HasDirections vel J v := by
  obtain ⟨hJt, hR⟩ := h𝒥 J hJ
  obtain ⟨t₀, u⟩ := v
  set a := q t₀ with ha
  obtain ⟨Φ, Ψ, V', W', ρ, T, hΦ, ξ, hsec⟩ :=
    hT.exists_sectionChart hJt p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hm, hl⟩ := hT.isLinearization_section hJt hp hp' hu hΦ hsec
  have hr := (hT.linearisation_eq hJt hp hp' hu hΦ hsec).1
  obtain ⟨Q, E, hQE, hQV⟩ := hfib _ hr hm hl
  -- the size of the disc
  obtain ⟨z₀, hz₀U, hz₀⟩ : (U ∩ {Complex.equivRealProdCLM a, centre}ᶜ).Nonempty :=
    ((toFinite _).countable.dense_compl ℝ).inter_open_nonempty U hU hUne
  obtain ⟨R₀, hR₀, hball⟩ := exists_closedBall_of_ne (d := d) hR.isOpen u hv.re_mem hv.mem_region
    (fun h => hz₀ (.inl h.symm)) hv.ne_centre
  have hr₀ := half_pos hR₀
  have hsub : closedBall a (R₀ / 2) ⊆ closedBall a R₀ := closedBall_subset_closedBall (by linarith)
  have hre : ∀ b ∈ closedBall a (R₀ / 2), b.re ∈ Ioo (0 : ℝ) 1 := fun b hb =>
    (hball b (hsub hb)).2.2.1
  obtain ⟨hD, hDs, hDd⟩ := contDiffOn_dottedValue (p := p) (o := o) hΦ hp hp' hN hf hR.isOpen hRN
    hq h hre hr₀.le
  have hcV : (centre, CR.rep ξ centre) ∈ V' := hΦ.rep_mem_source hsec centre_mem_strip
  have hcu : stripForm u centre = Φ (centre, CR.rep ξ centre) := hsec.2 centre centre_mem_strip
  have hmem : (t₀, ξ) ∈ jetDomain (p := p) R Φ V' a (R₀ / 2) q ∩ centreDomain P p h Φ V' := by
    refine ⟨⟨mem_ball_self hr₀, ?_⟩, fun i => ⟨hcV, ?_⟩⟩
    · rintro _ ⟨b, hb, rfl⟩
      have hbs : Complex.equivRealProdCLM b ∈ HeegaardFloer.strip :=
        ⟨Ioo_subset_Icc_self (hre b hb), mem_univ _⟩
      refine ⟨hΦ.rep_mem_source hsec hbs, ?_⟩
      rw [mem_preimage, ← hsec.2 _ hbs]
      exact (hball b (hsub hb)).2.2.2.1
    · rw [mem_preimage, ← hcu]
      exact (hv.mem_fibre i).1
  refine ⟨⟨Φ, Ψ, V', W', ρ, T, hΦ, fun z => (jetValue f o Φ a (R₀ / 2) q z, centreValues h Φ z), _,
    hD, hDs, fun K hK z hz w hw hdw hwz => Prod.ext (hw.1.jetValue_eq_zero (h𝒥 K hK).2
      (h𝒥 K hK).1.1 hRN hf ho hr₀.le hre hz.1 hdw.isHolomorphicDisk hwz) (funext fun i =>
        (congrArg (h i).toFun (hwz.2 centre centre_mem_strip).symm).trans (hw.mem_fibre i).2)⟩,
    ξ, hsec, hmem, ?_⟩
  exact hT.exists_dottedSpan hfred hp hp' hΦ hR hJt hu hsec hf ho hR₀ hRN hball hW hWc hW' hQE hQV
    (Λ := (fderiv ℝ (fun z : P × StripSections d p =>
      (jetValue f o Φ a (R₀ / 2) q z, centreValues h Φ z)) (t₀, ξ)).comp
        (ContinuousLinearMap.inr ℝ P _)) (fun η => hDd (t₀, ξ) hmem η) hU hz₀U
    (fun h => hz₀ (.inr h)) hUs hinj hvel

end SeidelSmith
