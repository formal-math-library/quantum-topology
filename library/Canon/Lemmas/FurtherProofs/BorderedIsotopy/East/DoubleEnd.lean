/-
One end at two merging sheets of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEnd
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.ChordsOfImage
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.PathEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleZero

/-!
# The end at a join or an odd shuffle of a twisted curve

A twisted curve of index zero does not move.  So at one with two merging sheets the matched zeros
form a path over the gap, which is read from the tautological map as that of the branch value next
to the edge.  The path maps injectively to the maps of the disc, and the twisted curves near the
merged one are one end.

## Main results

* `BorderedFloer.Isotopy.East.exists_double_path`: the matched zeros are a path over the gap.
* `BorderedFloer.Isotopy.East.DoublePair.exists_isEndAt`: the end.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East Linear

section Path

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **The path at two merging sheets.**  For exponents of opposite signs and a bijective derivative
in the unknowns the matched zeros near the merged curve are a path whose parameter is the gap
`2 √(p q)`, up to the gap zero. -/
theorem exists_double_path {Φ : (ℝ × ℝ) × W → L} {w₀ : W} (hΦ : ContDiffAt ℝ 1 Φ (0, w₀))
    (h₀ : Φ (0, w₀) = 0)
    (hbij : Function.Bijective (fderiv ℝ Φ (0, w₀) ∘L .inr ℝ (ℝ × ℝ) W))
    {M : (ℝ × ℝ) × W → ℝ} (hM : ContDiffAt ℝ 1 M (0, w₀)) {α β : ℝ} (hαβ : α * β < 0) :
    ∃ η > (0 : ℝ), ∃ G : ℝ → (ℝ × ℝ) × W, ContinuousOn G (Icc 0 η) ∧ G 0 = (0, w₀) ∧
      (∀ d ∈ Ioc 0 η, 0 < (G d).1.1 ∧ 0 < (G d).1.2 ∧ Φ (G d) = 0 ∧
        α * Real.log (G d).1.1 + β * Real.log (G d).1.2 = M (G d) ∧
        2 * Real.sqrt ((G d).1.1 * (G d).1.2) = d) ∧
      ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ), w₀), 0 < z.1.1 → 0 < z.1.2 → Φ z = 0 →
        α * Real.log z.1.1 + β * Real.log z.1.2 = M z → ∃ d ∈ Ioc 0 η, G d = z := by
  -- a variable more makes it a slab
  let π : (ℝ × ℝ) × (W × ℝ) →L[ℝ] (ℝ × ℝ) × W :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ W ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
  have hΦ' : ContDiffAt ℝ 1 (Φ ∘ π) (0, (w₀, 0)) :=
    ContDiffAt.comp (g := Φ) _ hΦ π.contDiff.contDiffAt
  have hM' : ContDiffAt ℝ 1 (M ∘ π) (0, (w₀, 0)) :=
    ContDiffAt.comp (g := M) _ hM π.contDiff.contDiffAt
  have hd : fderiv ℝ (Φ ∘ π) (0, (w₀, 0)) = (fderiv ℝ Φ (0, w₀)).comp π :=
    ((hΦ.differentiableAt one_ne_zero).hasFDerivAt.comp (f := π) (0, (w₀, 0))
      π.hasFDerivAt).fderiv
  obtain ⟨η, hη, a, ha, G, hG, hG0, -, hpos, -, hsnd, hall⟩ := exists_double_slab hΦ' h₀
    (ℓ := ContinuousLinearMap.snd ℝ W ℝ) (by
      rw [hd]
      refine ⟨fun x y h => ?_, fun y => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Prod.ext (hbij.1 h1) h2
      · obtain ⟨w, hw⟩ := hbij.2 y.1
        exact ⟨(w, y.2), Prod.ext hw rfl⟩) hM' hαβ
  have hmem : ∀ {d}, d ∈ Icc 0 η → (d, (0 : ℝ)) ∈ Icc 0 η ×ˢ Icc (-a) a := fun hd =>
    ⟨hd, by simp [ha.le]⟩
  refine ⟨η, hη, fun d => π (G (d, 0)), ?_, ?_, fun d hd => ?_, ?_⟩
  · exact π.continuous.comp_continuousOn
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn fun d hd => hmem hd)
  · exact congrArg π hG0
  · exact hpos d hd 0 (hmem (Ioc_subset_Icc_self hd)).2
  · have hσ : Tendsto (fun z : (ℝ × ℝ) × W => (z.1, (z.2, (0 : ℝ)))) (𝓝 (0, w₀))
        (𝓝 (0, (w₀, 0))) := (by fun_prop : Continuous fun z : (ℝ × ℝ) × W =>
          (z.1, (z.2, (0 : ℝ)))).tendsto' _ _ rfl
    refine (hσ.eventually hall).mono fun z hz h1 h2 h3 h4 => ?_
    obtain ⟨⟨d, τ⟩, hx, he⟩ := hz h1 h2 h3 h4
    have hτ := hsnd (d, τ) ⟨Ioc_subset_Icc_self hx.1, hx.2⟩
    rw [he] at hτ
    obtain rfl : τ = 0 := by simpa using hτ.symm
    exact ⟨d, hx.1, congrArg π he⟩

end Path

namespace DoublePair

open Strips.East.DoublePair (gluedProj)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [BorderedRiemannSurface X] [CompactSpace X]
  {Js : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρ' ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- **One end at a join or an odd shuffle.**  Let `e` carry the unknowns to parameters and
families, let the derivative of the equation `Φ` in them be bijective, and let `T` be continuous on
the zeros and give at the matched ones glued curves with the new chords, and every map of these near
`v₀`.  Then the twisted curves near `v₀` are one end. -/
theorem exists_isEndAt (h : IsSimpleCurve H Js x y ρ' Pm Pp E u v) (hne : ρ' ≠ ρs)
    (hchart : ∀ w : tautMaps H Js x y n ρs,
      ∃ Θ : OpenPartialHomeomorph (tautMaps H Js x y n ρs) ℝ, w ∈ Θ.source)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv₀ : v₀ ∈ tautMaps H Js x y n ρ') (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {e : W → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)}
    (he : ContDiff ℝ 1 e) {w₀ : W} (he0 : (e w₀).1 = M.base)
    {Φ : (ℝ × ℝ) × W → L} (hΦ : ContDiffAt ℝ 1 Φ (0, w₀)) (hΦ0 : Φ (0, w₀) = 0)
    (hbij : Function.Bijective (fderiv ℝ Φ (0, w₀) ∘L .inr ℝ (ℝ × ℝ) W))
    (hzero : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), Φ a = 0 ↔ D.SolvesEquations hv hbd a.1 (e a.2))
    {T : (ℝ × ℝ) × W → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {O : Set ((ℝ × ℝ) × W)} (hO : O ∈ 𝓝 ((0 : ℝ × ℝ), w₀))
    (hT : ContinuousOn T (O ∩ {a | (a.1, e a.2) ∈ D.zeroSet hv hbd})) (hT0 : T (0, w₀) = v₀)
    (hglued : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), D.IsMatchedZero hv hbd a.1 (e a.2) →
      ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X')
        (_ : ChartedSpace (EuclideanHalfSpace 2) X') (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
        D.IsGlued (e a.2).1.2 β a.1 f i j ∧
        H.IsCurve Js x y ρs (i '' Pm) (i '' Pp) (D.gluedEast a.1 i j)
          (D.gluedCurve a.1 (e a.2).2 i j) (gluedProj f) ∧
        H.IsDomain (i '' Pm) (i '' Pp) (D.gluedCurve a.1 (e a.2).2 i j) (gluedProj f) n ∧
        IsTautological H.1 (i '' Pm) (i '' Pp) (D.gluedCurve a.1 (e a.2).2 i j) (gluedProj f)
          (T a))
    (hnear : ∀ U ∈ 𝓝 ((0 : ℝ × ℝ), w₀), ∀ᶠ w' in 𝓝 v₀, w' ∈ tautMaps H Js x y n ρs →
      ∃ a ∈ U, D.IsMatchedZero hv hbd a.1 (e a.2) ∧ T a = w') :
    ∃ N L, Orbits.IsEndAt (M := Orbits.timed (tautMaps H Js x y n ρs)) (v₀.prodMk Orbits.clock)
      N L := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := secondCountableTopology_symmetricProduct (H := H.1)
  let : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨r, ⟨hr0, hr1⟩, hfull⟩ := h.exists_eventually_fibre_full M.data
  have hg : 0 < H.genus := by
    obtain ⟨hfin, hline, -⟩ := h.fibre_bounds
    rw [← hline (1 + t₀ * Complex.I) (.inr (by simp)), ncard_pos (hfin _ (by simp)).1]
    exact ⟨D.puncture true, fun hP => disjoint_left.1 h.punctures.2.2.2 hP
      (D.spec true).puncture.1, (D.spec true).puncture.2.2⟩
  -- what holds near the reference
  have hb0 : Tendsto (fun a : (ℝ × ℝ) × W => (e a.2).1.2) (𝓝 (0, w₀)) (𝓝 0) :=
    ((continuous_snd.comp (continuous_fst.comp he.continuous)).comp continuous_snd).tendsto'
      _ _ (by show (e w₀).1.2 = 0; rw [he0]; rfl)
  have hdom : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), (e a.2).1 ∈ M.domain :=
    ((continuous_fst.comp he.continuous).comp continuous_snd).continuousAt.preimage_mem_nhds
      (M.isOpen_domain.1.mem_nhds (by show (e w₀).1 ∈ _; rw [he0]; exact M.isOpen_domain.2))
  have hr8 : (0 : ℝ) < D.gluingRadius / 8 := by linarith [D.gluingRadius_spec.1]
  have hsmall : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀),
      a.1.1 < D.gluingRadius / 8 ∧ a.1.2 < D.gluingRadius / 8 :=
    ((continuous_fst.comp continuous_fst).tendsto' ((0 : ℝ × ℝ), w₀) 0 rfl |>.eventually
      (gt_mem_nhds hr8)).and ((continuous_snd.comp continuous_fst).tendsto' ((0 : ℝ × ℝ), w₀) 0
        rfl |>.eventually (gt_mem_nhds hr8))
  have hcoord : Continuous fun a : (ℝ × ℝ) × W => 2 * Real.sqrt (a.1.1 * a.1.2) := by fun_prop
  have hgap : ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), 2 * Real.sqrt (a.1.1 * a.1.2) < r :=
    (hcoord.tendsto' _ 0 (by simp)).eventually (gt_mem_nhds hr0)
  have hgood := (hb0.eventually hfull).and ((hb0.eventually M.data.eventually_regular).and
    ((hb0.eventually (M.data.eventually_re_deform_mem_Ioo hv)).and (hdom.and (hsmall.and
    (hgap.and (hzero.and (hglued.and (show ∀ᶠ a in 𝓝 ((0 : ℝ × ℝ), w₀), a ∈ O from hO))))))))
  -- the path
  obtain ⟨η₁, hη₁, G, hG, hG0, hGpos, hGall⟩ :=
    exists_double_path hΦ hΦ0 hbij (M := fun a => D.matchValue (e a.2).2)
      (((D.contDiff_matchValue hp hp').comp
        ((contDiff_snd.comp he).comp contDiff_snd)).contDiffAt) D.exponents.2.2
  have htend : Tendsto G (𝓝[Icc 0 η₁] 0) (𝓝 (0, w₀)) := hG0 ▸ hG _ (left_mem_Icc.2 hη₁.le)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1 (htend hgood)
  set η := min η₁ (δ / 2)
  have hη : 0 < η := lt_min hη₁ (half_pos hδ)
  have hK : Icc 0 η ⊆ Icc 0 η₁ := Icc_subset_Icc le_rfl (min_le_left _ _)
  have hK' := fun d (hd : d ∈ Icc 0 η) => hδsub (show d ∈ ball 0 δ ∩ Icc 0 η₁ from ⟨by
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hd.1]
    linarith [hd.2, min_le_right η₁ (δ / 2)], hK hd⟩)
  -- its matched zeros
  have hmat : ∀ d ∈ Ioc 0 η, D.IsMatchedZero hv hbd (G d).1 (e (G d).2) := fun d hd => by
    obtain ⟨-, hreg, hre, hdm, hsm, -, hz, -⟩ := hK' d (Ioc_subset_Icc_self hd)
    obtain ⟨hp1, hq1, hz0, hM, -⟩ := hGpos d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩
    exact ⟨⟨hp1, hq1, by linarith [hsm.1], by linarith [hsm.2]⟩, ⟨hdm, hreg⟩, hre, hM, hz.1 hz0⟩
  -- what the tautological map shows
  have hread : ∀ d ∈ Ioc 0 η, T (G d) ∈ tautMaps H Js x y n ρs ∧ stripGap H.1 (T (G d)) = d :=
    fun d hd => by
      obtain ⟨hf, -, -, -, -, hgr, -, hgl, -⟩ := hK' d (Ioc_subset_Icc_self hd)
      obtain ⟨β, X', _, _, f, i, j, hgd, hc, hn, hw⟩ := hgl (hmat d hd)
      exact ⟨⟨fun a ha => Adjunction.hasWindingAt_domain hw hn ha, X', _, _, _, _, _, _, _, hc, hw⟩,
        (IsGlued.stripGap_eq hgd hr1.le hf hgr hg hc hw).trans
          (hGpos d ⟨hd.1, hd.2.trans (min_le_left _ _)⟩).2.2.2.2⟩
  have hc : ContinuousOn (fun d => T (G d)) (Icc 0 η) := by
    refine hT.comp (hG.mono hK) fun d hd => ⟨(hK' d hd).2.2.2.2.2.2.2.2, ?_⟩
    rcases hd.1.eq_or_lt with rfl | hpos
    · exact .inl (by rw [hG0])
    · exact .inr (hmat d ⟨hpos, hd.2⟩)
  -- the end
  refine Orbits.exists_isEndAt_of_path hchart (fun hmem => hne (eq_of_mem_tautMaps hv₀ hmem).1) hη
    hc (by rw [hG0, hT0]) (fun d hd => (hread d hd).1) (fun d hd d' hd' he' => ?_) ?_
  · rw [← (hread d hd).2, ← (hread d' hd').2, he']
  · have hU : {a : (ℝ × ℝ) × W | 2 * Real.sqrt (a.1.1 * a.1.2) < η} ∈ 𝓝 ((0 : ℝ × ℝ), w₀) :=
      (hcoord.tendsto' _ 0 (by simp)).eventually (gt_mem_nhds hη)
    refine (hnear _ (inter_mem hU (hGall.and hzero))).mono fun w hw hmem => ?_
    obtain ⟨a, ⟨haU, hall, hz⟩, hma, he'⟩ := hw hmem
    obtain ⟨d, hd, rfl⟩ := hall hma.small.1 hma.small.2.1 (hz.2 hma.solves) hma.matched
    replace haU : 2 * Real.sqrt ((G d).1.1 * (G d).1.2) < η := haU
    rw [(hGpos d hd).2.2.2.2] at haU
    exact ⟨d, ⟨hd.1, haU⟩, he'.symm⟩

end DoublePair

end BorderedFloer.Isotopy.East

end
