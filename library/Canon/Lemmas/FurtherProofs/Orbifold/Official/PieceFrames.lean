/-
Smooth frames in the charts of a product piece.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ChartFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece

/-!
# Frames on product pieces

A bundle over the orbifold of a bifold of dimension four may be pulled back from a bifold of
dimension three over a product piece.  There smooth frames in the charts of the latter are smooth
frames in the product charts.

## Main result

* `FurtherProofs.Orbifold.Official.IsPiece.isChartFrame`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot.Official (contDiff_imTurn imTurn imTurn_trans isRotation_imTurn)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M] [Nonempty M]
  {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A} {g' : BifoldMetric A'} {τ : Set ℝ}
  {c : ℝ × M → W} {k : A'.Index → A.Index} {T : MetricFrame 𝓘(ℝ, Coord 4) (Bifold A) 4}
  {F : QuaternionBundle T} {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A') 3}
  {F' : QuaternionBundle T'}

/-- On a piece the gauges of the bundle are those of the slice up to smooth factors. -/
private theorem IsPiece.isSmoothChange_gaugeAlong (h : IsPiece g g' τ c k)
    (hF : F'.cylinder.AgreesAlong F.toMetricBundle h.map) {i : A'.Index} {j : charts A}
    {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4} {x : Coord 4} {l : T.cover.Index}
    (hψ : A.IsLift (k i) j U ψ) (hx : x ∈ U) (hl : Over.mk j (ψ x) ∈ T.cover.source l) :
    ∃ (l' : T'.cover.Index) (j' : charts A') (U' : Set (Coord 3)) (ψ' : Coord 3 → Coord 3),
      A'.IsLift i j' U' ψ' ∧ spacePart x ∈ U' ∧
        Over.mk j' (ψ' (spacePart x)) ∈ T'.cover.source l' ∧
          IsSmoothChange {y | IsFree (A.axes (k i)) y} x (gaugeAlong F l j ψ)
            fun z => gaugeAlong F' l' j' ψ' (spacePart z) := by
  have hxk := hψ.2.1 hx
  rw [h.domain_eq] at hxk
  obtain ⟨e₀, he₀, hxe₀, hex₀, hl₀, hea₀⟩ := exists_chosenChart hxk.2
  obtain ⟨e, Q, hQ⟩ := hF.isCovered (x 0, A'.chart i (spacePart x)) ⟨hxk.1, mem_univ _⟩
  -- the piece in the chart `k i`
  let Φ (z : Coord 4) : ℝ × Over A' := (z 0, e₀ (spacePart z))
  let e₁ : OpenPartialHomeomorph (Coord 4) (Over A) :=
    timeEquiv.symm.toHomeomorph.toOpenPartialHomeomorph.trans
      (((OpenPartialHomeomorph.refl ℝ).prod e₀).trans e)
  have hs {z : Coord 4} (hz : z ∈ e₁.source) : spacePart z ∈ e₀.source ∧ Φ z ∈ e.source :=
    ⟨hz.2.1.2, hz.2.2⟩
  have hxe₁ : x ∈ e₁.source := ⟨mem_univ _, ⟨mem_univ _, hxe₀⟩, by
    show (x 0, e₀ (spacePart x)) ∈ e.source
    rw [hex₀]
    exact hQ.lift_mem_source⟩
  have hΦ : ContMDiffOn 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) ∞ Φ e₁.source := by
    have h1 : ContMDiff 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℝ × Coord 3) ∞ timeEquiv.symm :=
      timeEquiv.symm.contDiff.contMDiff
    exact (contDiff_fst.contMDiff.comp h1).contMDiffOn.prodMk
      (he₀.contMDiffOn.comp (contDiff_snd.contMDiff.comp h1).contMDiffOn fun z hz => (hs hz).1)
  have he₁ : IsChartOver (k i) e₁ := by
    refine ⟨hQ.contMDiffOn.comp hΦ fun z hz => (hs hz).2, ?_, fun {z} hz => ?_⟩
    · have h1 := hQ.contMDiffOn_symm.mono fun y (hy : y ∈ e₁.target) => hy.1.1
      have h2 : ContMDiffOn 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℝ × Coord 3) ∞
          (fun y => ((e.symm y).1, e₀.symm (e.symm y).2)) e₁.target :=
        (contMDiff_fst.comp_contMDiffOn h1).prodMk_space (he₀.contMDiffOn_symm.comp
          (contMDiff_snd.comp_contMDiffOn h1) fun y hy => hy.1.2.2)
      exact timeEquiv.contDiff.contMDiff.comp_contMDiffOn h2
    · obtain ⟨h1, h2⟩ := hs hz
      exact (hQ.proj_apply h2).trans ((congrArg (fun m => h.map (z 0, m))
        (he₀.proj_apply h1)).trans ((h.chart_timeCons i (hQ.proj_mem_source h2).1
          (hl₀.2.1 h1)).symm.trans (congrArg _ (timeEquiv.apply_symm_apply z))))
  -- it differs by a local diffeomorphism from the chart along `ψ`
  obtain ⟨e₂, he₂, hxe₂, heU, hea₂⟩ := exists_isChartOver hψ hx
  obtain ⟨φ, hφ, hφe⟩ := he₁.exists_isMove he₂
  obtain ⟨D, hD, hD1⟩ := (F.toMetricBundle.isIdentificationOn_of_isMove hφ).exists_isCovered
  have hR := hQ.isCovered.trans hD hQ.contMDiffOn
  obtain ⟨l', hl'⟩ : ∃ l', (chosen i (spacePart x) : Over A') ∈ T'.cover.source l' :=
    ⟨_, T'.cover.mem_source_index _⟩
  refine ⟨l', _, _, _, hl₀, hxe₀, by rwa [← hea₀, hex₀], .symm
    (fun z => isRotation_gaugeAlong F' _ _ _ _) (isRotation_gaugeAlong F _ _ _)
    ⟨(e₁.source ∩ Φ ⁻¹' {q | q.2 ∈ T'.cover.source l'}) ∩ (e₂.source ∩ e₂ ⁻¹' T.cover.source l),
    fun z => imTurn (F'.cylinder.cover.readMap F.cover (e.trans φ)
      (fun y => (Q y).trans (D (e y))) l l' (Φ z)),
    (hΦ.continuousOn.isOpen_inter_preimage e₁.open_source
      ((T'.cover.isOpen_source l').preimage continuous_snd)).inter
        (e₂.isOpen_inter_preimage (T.cover.isOpen_source l)), ⟨⟨hxe₁, ?_⟩, hxe₂, ?_⟩,
    fun z hz => ?_, fun z hz => ?_⟩⟩
  · show e₀ (spacePart x) ∈ T'.cover.source l'
    rwa [hex₀]
  · rwa [mem_preimage, hea₂]
  · obtain ⟨h1, h2⟩ := hφe hz.1.1 hz.2.1
    have h3 := (hR l l' (Φ z) ⟨(hs hz.1.1).2, h1⟩ (by
      show φ (e₁ z) ∈ T.cover.source l
      rw [h2]
      exact hz.2.2) hz.1.2).comp z (hΦ.contMDiffAt (e₁.open_source.mem_nhds hz.1.1))
    exact (contDiff_imTurn.contDiffAt.comp z h3.contDiffAt).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := hφe hz.1.1.1 hz.1.2.1
    have h3 := he₁.mem_regular hz.1.1.1 (hψ.2.1 (heU hz.1.2.1)) hz.2
    have h4 := hQ.apply_eq (hs hz.1.1.1).2 (.inr ((hQ.mem_regular_iff (hs hz.1.1.1).2).1 h3))
    have h5 : F.cover.turn l (e₂ z) = (F'.cover.turn l' (e₀ (spacePart z))).trans
        ((F'.cover.turn l' (e₀ (spacePart z))).symm.trans
          (((Q (Φ z)).trans (D (e₁ z))).trans (F.cover.turn l (φ (e₁ z))))) := by
      rw [h2, hD1 _ ⟨h1, h3⟩, h4]
      exact LinearIsometryEquiv.ext fun p => by simp
    beta_reduce
    rw [gaugeAlong, gaugeAlong, ← hea₀, ← hea₂, h5, imTurn_trans (F'.turn_mul l' _)]
    rfl

/-- **Smooth frames on a product piece.** -/
theorem IsPiece.isChartFrame (h : IsPiece g g' τ c k)
    (hF : F'.cylinder.AgreesAlong F.toMetricBundle h.map) {i : A'.Index} {V : Coord 3 → End3}
    (hV : IsChartFrame F' i V) : IsChartFrame F (k i) fun z => V (spacePart z) where
  isRotation z := hV.isRotation _
  isSmoothChange {j U ψ x l} hψ hx hl := by
    obtain ⟨l', j', U', ψ', hψ', hx', hl', h1⟩ := h.isSmoothChange_gaugeAlong hF hψ hx hl
    obtain ⟨O, d, hO, hxO, hd, hdV⟩ := hV.isSmoothChange hψ' hx' hl'
    have h2 : ContDiff ℝ ∞ spacePart := contDiff_snd.comp timeEquiv.symm.contDiff
    exact h1.trans ⟨spacePart ⁻¹' O, d ∘ spacePart, hO.preimage h2.continuous, hxO,
      hd.comp h2.contDiffOn fun z hz => hz, fun z hz => hdV _ ⟨hz.1,
        WebProductCylinder.isFree_map.1 (h.axes_eq i ▸ hz.2)⟩⟩

end FurtherProofs.Orbifold.Official
