/-
Regular paths near a regular path are joined to it.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Blend
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.FixedSurface
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.LowPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.BlendedNeck

/-!
# Regular paths near a regular path

The paths of the data near a path that is regular in low index are joined to it by a continuous
curve of such paths over the same surface: the curve between two paths tends to its start, at all
times at once, when its end does.

## Main results

* `FurtherProofs.FloerNaturality.tendsto_blendPath`: the curves tend to their start.
* `FurtherProofs.FloerNaturality.eventually_exists_lowCurve`: nearby paths are joined.
-/

open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.FlavourLevels FloerAnalysis.Scaling FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Limit

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- **The curve between two paths tends to its start**, at all times at once, when its end does. -/
theorem tendsto_blendPath
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) {ι : Type*} {l : Filter ι}
    {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ i, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J i))
    (hlim : Tendsto J l (𝓝 J₀)) (t : ι → ℝ) :
    Tendsto (β := EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (fun i => blendPath J₀ (J i) (t i)) l (𝓝 J₀) := by
  refine tendsto_path_of_isSmoothLimit (E := Fin d → ℂ) (X := SymmetricProductSpace S d)
    fun x₀ => ?_
  have hs := uniqueDiffOn_chartDomain (E := Fin d → ℂ) (X := SymmetricProductSpace S d) x₀
  have hC := isSmoothLimit_path (X := SymmetricProductSpace S d) (A := J) (A₀ := J₀)
    (fun i => contDiffOn_coefficients (hJ i).1.2) (contDiffOn_coefficients h₀.1.2) hlim x₀
  have key : ∀ (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (t' : ℝ),
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J' →
      ∀ q ∈ PathSpace.chartDomain (Fin d → ℂ) x₀,
        IsUnit (coefficients J' x₀ q + mulI (Fin d → ℂ)) ∧
        IsUnit (1 + ((1 - Real.smoothTransition t') • deviation (coefficients J₀ x₀ q) +
          Real.smoothTransition t' • deviation (coefficients J' x₀ q))) ∧
        coefficients (blendPath J₀ J' t') x₀ q = ofDeviation
          ((1 - Real.smoothTransition t') • deviation (coefficients J₀ x₀ q) +
            Real.smoothTransition t' • deviation (coefficients J' x₀ q)) := fun J' t' hJ' q hq => by
    obtain ⟨h1, h2, h3⟩ := coefficients_interpolatedFamily hV hg (D := univ ×ˢ Icc (0 : ℝ) 1)
      (F := blendFamily J₀ J') (c := blendWeight) (fun k => (blendFamily_properties h₀ hJ' k).2)
      (fun k a _ => (blendWeight_properties k).2.1 a)
      (fun a _ => ((blendWeight_properties 0).2.2 a).le) x₀ (q := ((t', q.1), q.2))
      ⟨⟨mem_univ _, hq.1⟩, hq.2⟩
    rw [Fin.sum_univ_two] at h2 h3
    refine ⟨h1 1, h2, Eq.trans ?_ h3⟩
    have h4 : blendPath J₀ J' t' q.1 = interpolatedFamily blendWeight (blendFamily J₀ J')
        (t', q.1) := if_pos hq.1
    rw [← h4]
    rfl
  have hU : IsOpen {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | IsUnit (A + mulI (Fin d → ℂ))} :=
    Units.isOpen.preimage (continuous_id.add continuous_const)
  have hdev : ContDiffOn ℝ ∞ (deviation (E := Fin d → ℂ))
      {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | IsUnit (A + mulI (Fin d → ℂ))} := fun A hA =>
    (contDiffAt_deviation hA).contDiffWithinAt
  have hU' : IsOpen {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | IsUnit (1 + A)} :=
    Units.isOpen.preimage (continuous_const.add continuous_id)
  have hof : ContDiffOn ℝ ∞ (ofDeviation (E := Fin d → ℂ))
      {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | IsUnit (1 + A)} := fun A hA =>
    (contDiffAt_ofDeviation hA).contDiffWithinAt
  have hμ₀ := IsSmoothLimit.const (l := l) hs (hdev.comp hC.contDiffOn_limit
    fun q hq => (key J₀ 0 h₀ q hq).1)
  have hμ := hC.comp_left hs hU hdev (fun i q hq => (key (J i) 0 (hJ i) q hq).1)
    fun q hq => (key J₀ 0 h₀ q hq).1
  have hsub := ((hμ.prodMk hs hμ₀).comp_left hs isOpen_univ
    (g := fun p : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => p.1 - p.2)
    (contDiff_fst.sub contDiff_snd).contDiffOn (fun _ => mapsTo_univ _ _)
    (mapsTo_univ _ _)).congr (g₀ := 0) (fun _ _ _ => rfl) fun q _ => (sub_self _).symm
  have h₁ := hsub.smul_of_bounded hs (c := fun i => Real.smoothTransition (t i)) (C := 1)
    fun i => abs_le.2
      ⟨by linarith [Real.smoothTransition.nonneg (t i)], Real.smoothTransition.le_one _⟩
  have h₂ := (hμ₀.prodMk hs h₁).comp_left hs isOpen_univ
    (g := fun p : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => p.1 + p.2)
    (contDiff_fst.add contDiff_snd).contDiffOn (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
  have e : ∀ (w : ℝ) (a b : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (1 - w) • a + w • b = a + w • (b - a) := fun w a b => by module
  have h0 : ∀ q ∈ PathSpace.chartDomain (Fin d → ℂ) x₀, _ := fun q hq => (key J₀ 0 h₀ q hq).2
  simp only [e, sub_self, smul_zero, (blendPath_eq h₀ h₀ hV hg).1 le_rfl] at h0 key
  exact (h₂.comp_left hs hU' hof (fun i q hq => (key (J i) (t i) (hJ i) q hq).2.1)
    fun q hq => (h0 q hq).1).congr (fun i q hq => (key (J i) (t i) (hJ i) q hq).2.2)
      fun q hq => (h0 q hq).2

end Limit

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
  {Z : MarkedSurface D.Surface}

/-- The curve between two paths of the data is continuous at all times. -/
theorem isContinuousCurve_blendPath
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d)}
    (h₀ : (markedData Z A).IsPath J₀) (h₁ : (markedData Z A).IsPath J₁) (t₀ : ℝ) :
    IsContinuousCurve A.nearDiagonal (fun _ => Z) fun t => blendPath J₀ J₁ (t₀ + t) := by
  have hV := (markedData Z A).diagonal_subset
  have hg := (markedData Z A).isInvariantI_metric
  have hpath := isNearlySymmetricPathFor_blendPath h₀ h₁ hV hg
  have hm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin D.d → ℂ).tangent) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d) =>
        ((t₀ + a.1.1, a.1.2), a.2) :=
    (((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd
  exact isContinuousCurve_of_contMDiffOn A.isOpen_nearDiagonal A.diagonal_subset Z
    (fun t s hs x hx => (hpath (t₀ + t)).2.1 s hs x (nearDiagonal_markedData Z A ▸ hx))
    ((contMDiffOn_blendPath h₀ h₁ hV hg).comp hm.contMDiffOn
      fun a ha => ⟨⟨mem_univ _, ha.1.2⟩, mem_univ _⟩)

/-- **Nearby paths are joined.**  The paths of the data near a path that is regular in low index are
joined to it by a continuous curve of such paths over the same surface. -/
theorem eventually_exists_lowCurve [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1)
    (hS : IsClassClosed D S) (hord : HasDomainOrder D S) (r : LowPath A 3 S Z) :
    ∃ O ∈ 𝓝 r.1, ∀ J ∈ O, (markedData Z A).IsPath J → ∃ q : ℝ → LowPath A 3 S Z,
      q 0 = r ∧ (q 1).1 = J ∧
        ∀ t₀, IsContinuousCurve A.nearDiagonal (fun _ => Z) fun t => (q (t₀ + t)).1 := by
  have hV := (markedData Z A).diagonal_subset
  have hg := (markedData Z A).isInvariantI_metric
  let P := {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z.Carrier D.d) |
    (markedData Z A).IsPath J}
  have : CompactSpace Z.Carrier := Z.map.toHomeomorph.compactSpace
  have : FirstCountableTopology P := firstCountableTopology_isNearlySymmetricPathFor
  have hlow := eventually_isLowRegular_of_tendsto (D := markedDiagram D Z)
    (l := 𝓝 (⟨r.1, r.2.1⟩ : P) ×ˢ 𝓟 (univ : Set ℝ))
    (F := fun i : P × ℝ => blendPath r.1 i.1.1 i.2) r.2.1
    (tendsto_blendPath hV hg r.2.1 (J := fun i : P × ℝ => i.1.1) (fun i => i.1.2)
      ((continuous_subtype_val.tendsto (⟨r.1, r.2.1⟩ : P)).comp tendsto_fst) fun i => i.2)
    (.of_forall fun i => isNearlySymmetricPathFor_blendPath r.2.1 i.1.2 hV hg i.2) hk (by norm_num)
    (by norm_num) (isClassClosed_marked Z fun x hx y h => (hS x y h).1 hx) r.2.2
    (hasDomainOrder_marked Z hord)
  rw [eventually_prod_principal_iff] at hlow
  obtain ⟨O, hO, hsub⟩ := (mem_nhds_subtype _ _ _).1 hlow
  exact ⟨O, hO, fun J hJ hJA => ⟨fun t => ⟨blendPath r.1 J t,
    isNearlySymmetricPathFor_blendPath r.2.1 hJA hV hg t, @hsub ⟨J, hJA⟩ hJ t (mem_univ t)⟩,
    Subtype.ext ((blendPath_eq r.2.1 hJA hV hg).1 le_rfl),
    (blendPath_eq r.2.1 hJA hV hg).2 le_rfl, isContinuousCurve_blendPath r.2.1 hJA⟩⟩

end FurtherProofs.FloerNaturality
