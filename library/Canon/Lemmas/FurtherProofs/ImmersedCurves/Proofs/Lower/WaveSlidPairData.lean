/-
The pair data of the first half of a slide of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.PieceFree
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Proofs.LeftTimes
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.PairDiscs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.CappedMatched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.GeneratorSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MiddleIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Lower.MiddleCycle

/-!
# The pair data of the first half of a slide

For a small wave and a narrow and low band sum the generators split into the cores, the left discs
with the upper circles have positive index, the wave and the band sum have no differential modulo
two and their non-negative domains have index at least zero, positive from the zeros at `π` unless
they vanish.  On a piece without the circle slid the wave and the slid circles are a band pair.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.WaveSlidPairData`,
over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_isLowerPairData_waveSlid`: the pair data.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide range_w_subset_fixedSide)
open SymmetricProductSpace (points)
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.Lower

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Lower

/-- A disc at the complex structure in a class free of the basepoints has a non-negative domain
that vanishes at them, and is constant if the domain vanishes. -/
theorem exists_domain_of_complexStructureDisc {D : BasedDiagram} {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    ∃ f : D.Surface → ℤ, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      (∀ m, f (D.w m) = 0) ∧ (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) ∧
      ((∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) → ∀ z, u z = x.1) := by
  obtain ⟨A⟩ := FarFloer.Based.nonempty_analyticData D
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le D
  obtain ⟨f, hf, hnn, hconst⟩ :=
    (hG A _ A.toNearlySymmetricData.isPath_complexStructurePath x y φ).1 u hu
  exact ⟨f, hf, fun m => ((hf _ (D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm, hnn, hconst⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- The slid circles are in the right outside and on the cores of the arc of the piece. -/
theorem circleSet_cappedSlid_subset (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    {ε η : ℝ} (hε : ε ≤ δ) (hη : η ≤ δ) {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hsum : IsBandSum G s j ψ u₀ w₀ ε η c) (i : Fin 2) :
    circleSet (cappedSelect c i) ⊆ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
      range (fun u => G (arcPlace L H i) (u, 0)) := by
  have hδ1 : δ < 1 := hS.path.lt.trans (by norm_num)
  have hfix : ∀ p, p ∉ fixedSide L H →
      p ∈ right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := not_not.1 hp
    exact ⟨y, notMem_disc H (fun h => hy (subset_closure h)) (ball_subset_ball (by norm_num)), rfl⟩
  have hcore : ∀ k : Fin H.genus, (range fun u => G (pieceLower L H i (.inr k)) (u, 0)) ⊆
      right L H '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
        range (fun u => G (arcPlace L H i) (u, 0)) := by
    intro k
    rcases hk : finSumFinEquiv.symm k with x | a
    · have : pieceLower L H i (.inr k) = arcPlace L H i :=
        congrArg (lowerIndex L H).symm
          (show cappedIndex L H i k = Sum.inr i by simp [cappedIndex, hk])
      rw [this]
      exact subset_union_right
    · rw [hS.bands.core]
      have : lowerIndex L H (pieceLower L H i (.inr k)) = Sum.inl (Sum.inr a) :=
        ((lowerIndex L H).apply_symm_apply _).trans
          (show cappedIndex L H i k = _ by simp [cappedIndex, hk])
      rw [this]
      exact ((range_inr_subset_rightOutside L H a).trans (image_mono (compl_subset_compl.2
        (image_mono ball_subset_closedBall)))).trans subset_union_left
  refine iUnion_subset fun k => ?_
  show range (c (pieceLower L H i (.inr k))) ⊆ _
  rcases eq_or_ne (pieceLower L H i (.inr k)) s with hks | hks
  · obtain ⟨g, -, -, -, hg, -, hslid⟩ := hsum.range_slid
    rw [hks, hslid]
    rintro p ((⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | hp)
    · exact hcore k ⟨u, hks ▸ rfl⟩
    · exact .inl (hfix _ (hS.band_off (u, η) (by
        rw [abs_of_pos hsum.pos.2]; linarith)))
    · refine .inl (hfix p fun hf => disjoint_left.1 hS.path_off ?_ (.inl hf))
      obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hp <;>
      · refine mem_image_of_mem ψ ⟨⟨?_, ?_⟩, hy.1, by linarith [hy.2, hsum.pos.2]⟩ <;>
          linarith [(hg y hy).1, (hg y hy).2]
  · rw [hsum.range_other _ hks]
    exact hcore k

/-- **The regions of left circles beyond a compact part of the left core** hold the basepoint,
for the small waves and for the slid circles. -/
theorem exists_leftBase (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) :
    ∃ C : Set (GluedSurface L H), IsCompact C ∧ C ⊆ interior (leftCore L H) ∧
      circleSet (leftUpper L H) ⊆ interior C ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H)),
      ∀ c ∈ ({bandCurve G (τ, 0), slidLower A hx} :
        Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      ∀ (i : Fin 2) (p : GluedSurface L H), p ∉ interior C →
        ∀ᶠ q in 𝓝 p, q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
          gluedBasepoint L H ∈
            connectedComponentIn (circleSet (leftSelect c i) ∪ circleSet (leftUpper L H))ᶜ q := by
  obtain ⟨C, hC, hCcore, hout, hup⟩ := exists_compact_leftOutside L H
  refine ⟨C, hC, hCcore, hup.trans hout, ?_⟩
  have hτ : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ (i : Fin 2), ∀ p ∉ interior C, ∀ᶠ q in 𝓝 p,
      q ∉ circleSet (leftSelect (bandCurve G (τ, 0)) i) ∪ circleSet (leftUpper L H) →
        gluedBasepoint L H ∈ connectedComponentIn
          (circleSet (leftSelect (bandCurve G (τ, 0)) i) ∪ circleSet (leftUpper L H))ᶜ q :=
    eventually_all.2 fun i =>
      (((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), (0 : ℝ)) rfl).eventually
        (hS.bands.eventually_basepoint_mem_nearby (i := i) hout hup))
  filter_upwards [hτ] with τ hτ A hx c hc i p hp
  rcases hc with rfl | rfl
  · exact hτ i p hp
  · obtain ⟨G', hG'⟩ := exists_isNeckBands L (Glue.alphaDiagram A hx) (K := ∅) isClosed_empty
      (empty_disjoint _)
    have h0 := (hG'.eventually_basepoint_mem_nearby (i := i) (C := C)
      (X := circleSet (leftUpper L H)) hout hup).self_of_nhds p hp
    have he : circleSet (fun l => bandCurve G' (0 : ℝ × ℝ)
        ((lowerIndex L (Glue.alphaDiagram A hx)).symm
          (lowerPlace L (Glue.alphaDiagram A hx) i (.inl l)))) =
        circleSet (leftSelect (slidLower A hx) i) := by
      refine iUnion_congr fun l => ?_
      rw [hG'.bands.range_bandCurve_zero, hG'.core]
      rfl
    simp only [he] at h0
    exact h0

/-- **Piece discs of the wave and the slid circles** have index at least zero. -/
theorem eventually_piece_index_waveSlid (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) (i : Fin 2) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      ∀ (h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx))
        (g g' : (h₁.piece i).Generator 0 1) (φ : (h₁.piece i).DiscClass g g'),
      IsWFree (range ∘ cappedSelect (bandCurve G (τ, 0)) i)
        (range ∘ cappedSelect (slidLower A hx) i) (h₁.piece i).w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
        (torus (range ∘ cappedSelect (bandCurve G (τ, 0)) i))
        (torus (range ∘ cappedSelect (slidLower A hx) i)) g.1 g'.1 φ,
      ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ cappedSelect (bandCurve G (τ, 0)) i)
        (range ∘ cappedSelect (slidLower A hx) i) φ ν := by
  let Gi : Fin H.genus → ℝ × ℝ → GluedSurface L H := fun k => G (pieceLower L H i (.inr k))
  have hinj : Injective fun k => pieceLower L H i (.inr k) :=
    (pieceLower L H i).injective.comp Sum.inr_injective
  have hGi : IsBandFamily (range (cappedBased L H i).w) Gi :=
    ⟨fun k => hS.bands.bands.isBand _,
      fun k l p q hp hq e => hinj (hS.bands.bands.eq_of_apply_eq _ _ p q hp hq e),
      fun k p hp h => hS.bands.bands.notMem _ p hp
        (range_subset_iff.2 (fun _ => mem_insert _ _) h)⟩
  by_cases hs : ∃ s', pieceLower L H i (.inr s') = s
  · -- the piece has the circle slid
    obtain ⟨s', e⟩ := hs
    obtain ⟨a, ha⟩ := hS.target
    obtain ⟨j', hj'⟩ : ∃ j', pieceLower L H i (.inr j') = j :=
      ⟨finSumFinEquiv (.inr a), (lowerIndex L H).symm_apply_eq.2 (by
        simp [ha, lowerPlace, cappedIndex])⟩
    have hψ := hS.path
    have hψi : IsBandPath Gi (∅ : Set (GluedSurface L H)) s' j' ψ u₀ w₀ δ :=
      { ne := fun h => hψ.ne
          (e.symm.trans ((congrArg (fun k => pieceLower L H i (.inr k)) h).trans hj'))
        positive := fun k => hψ.positive _
        pos := hψ.pos
        lt := hψ.lt
        start := hψ.start
        chart := hψ.chart
        apply_start := fun x y hx hy => by
          simp only [Gi, e]
          exact hψ.apply_start x y hx hy
        apply_end := fun x y hx hy => by
          simp only [Gi, hj']
          exact hψ.apply_end x y hx hy
        apply_between := fun x y hx hy hy' k => hψ.apply_between x y hx hy hy' _
        disjoint := disjoint_empty _
        gap := fun _ _ h => h.elim }
    have hψw : Disjoint (pathRect ψ δ 1) (range (cappedBased L H i).w) :=
      hS.path_off.mono_right ((range_w_subset_fixedSide (L := L) (H := H)).trans subset_union_left)
    filter_upwards [eventually_middle_index (D := cappedBased L H i) hGi hψi hψw] with ε hε
    filter_upwards [hε] with η hη A hx hsum _
    have hsumi : IsBandSum Gi s' j' ψ u₀ w₀ ε η (cappedSelect (slidLower A hx) i) :=
      { pos := hsum.pos
        isSmoothEmbedding := fun k => hsum.isSmoothEmbedding _
        disjointCircles := hsum.disjointCircles.comp_of_injective hinj
        range_other := fun k hk => hsum.range_other _ fun e' => hk (hinj (e'.trans e.symm))
        range_slid := by
          simp only [Gi, hj', e, cappedSelect]
          exact hsum.range_slid }
    have hcg : IsDiagramFamily (gluedBased L H) (slidLower A hx) :=
      let D' := gluedBased L (Glue.alphaDiagram A hx)
      ⟨(isDiagramFamily_lower D').isSmoothEmbedding, (isDiagramFamily_lower D').disjoint,
        (isDiagramFamily_lower D').w_notMem, (isDiagramFamily_lower D').component⟩
    filter_upwards [hη _ hsumi (isDiagramFamily_select hcg i).1] with τ hτ
    intro h₁ g g' φ hφ u hu
    let D := withCircles (h₁.capped_fst i) (h₁.capped_snd i) (h₁.capped_crosses i).1
    obtain ⟨ν, hν⟩ := (TR.existsUnique_isMaslovIndex (D := D) (x := ⟨g.1, g.2⟩)
      (y := ⟨g'.1, g'.2⟩) φ).exists
    obtain ⟨f, hf, hfw, hnn, -⟩ := exists_domain_of_complexStructureDisc (D := D)
      (x := ⟨g.1, g.2⟩) (y := ⟨g'.1, g'.2⟩) hφ hu
    exact ⟨ν, (hτ (h₁.capped_fst i) (h₁.capped_crosses i).1 ⟨g.1, g.2⟩ ⟨g'.1, g'.2⟩ φ f ν hf hfw
      hnn hν).1, hν⟩
  · -- the piece does not have it
    refine Eventually.of_forall fun ε => Eventually.of_forall fun η A hx hsum _ => ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    intro h₁ g g' φ hφ u hu
    let D := withCircles (h₁.capped_fst i) (h₁.capped_snd i) (h₁.capped_crosses i).1
    by_cases hne : ∃ z z', u z ≠ u z'
    · obtain ⟨G', hG', -⟩ := FarFloer.Based.Isotopy.exists_isBandPair_wave (D := D) hGi
        (v := (τ, 0)) (v' := (0, 0)) (by simpa [abs_of_pos hτ.1] using hτ.2) (by simp)
        (by simpa using hτ.1.ne') (fun k => rfl) (fun k =>
          (hsum.range_other _ fun e => hs ⟨k, e⟩).trans (hGi.range_bandCurve_zero k).symm)
      obtain ⟨ν, h1, hν⟩ := exists_one_le_index_of_isBandPair (x := ⟨g.1, g.2⟩)
        (y := ⟨g'.1, g'.2⟩) hG' hφ hu hne
      exact ⟨ν, by omega, hν⟩
    · push Not at hne
      have hW : IsWhitneyDisk _ _ g.1 g'.1 u := hu.2.choose
      have hall : ∀ z, u z = g.1 := fun z =>
        (hne z StripPath.bottomPoint).trans (hW.1 StripPath.bottomPoint rfl)
      refine ⟨0, le_rfl, ?_⟩
      obtain ⟨hW', hmk, -⟩ := hu.2
      exact hmk ▸ isMaslovIndex_zero_of_forall_eq (D := D) (x := ⟨g.1, g.2⟩) (y := ⟨g'.1, g'.2⟩)
        hW' hall

/-- **The pair data of the first half** of a slide, through the zeros at `π`. -/
theorem eventually_isLowerPairData_waveSlid (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    (hN : IsNiceBordered L) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      ∀ h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx),
        IsLowerPairData h₁ (fun k => G k (π, 0)) fun i => rightBandCore L H G i ρ κ := by
  obtain ⟨C, hC, hCcore, hupC, hbase⟩ := exists_leftBase hS
  have hw : IsBandFamily (range (gluedBased L H).w) G :=
    ⟨hS.bands.bands.isBand, hS.bands.bands.eq_of_apply_eq, fun k p hp h =>
      hS.bands.bands.notMem k p hp (range_subset_iff.2 (fun _ => mem_insert _ _) h)⟩
  have hψw : Disjoint (pathRect ψ δ 1) (range (gluedBased L H).w) :=
    hS.path_off.mono_right ((range_w_subset_fixedSide (L := L) (H := H)).trans subset_union_left)
  choose τ₁ hτ₁ hfree using fun i => hS.bands.exists_pieceFree_fst i
    (hS.path.positive (arcPlace L H i)) (ε := ρ) (δ := κ) hρ.le hκ
  filter_upwards [Ioo_mem_nhdsGT hS.path.pos,
    eventually_lowerGenerators_split hS (add_comm H.genus L.genus) hρ hκ,
    eventually_one_le_index_leftDiscs hS hN 0 (U := {gluedBasepoint L H}ᶜ) (V := ∅) (by simp),
    eventually_one_le_index_leftDiscs hS hN 1 (U := {gluedBasepoint L H}ᶜ) (V := ∅) (by simp),
    eventually_piece_index_waveSlid hS 0, eventually_piece_index_waveSlid hS 1,
    eventually_middle_index (D := gluedBased L H) hw hS.path hψw,
    eventually_middle_hatMatrix_eq_zero (D := gluedBased L H) hw hS.path hψw]
    with ε hε hsplit hleft₀ hleft₁ hpiece₀ hpiece₁ hmid hcyc
  filter_upwards [Ioo_mem_nhdsGT hS.path.pos, hsplit, hleft₀, hleft₁, hpiece₀, hpiece₁, hmid,
    hcyc] with η hη hsplit hleft₀ hleft₁ hpiece₀ hpiece₁ hmid hcyc
  intro A hx hsum hwit
  have hcg : IsDiagramFamily (gluedBased L H) (slidLower A hx) :=
    let D' := gluedBased L (Glue.alphaDiagram A hx)
    ⟨(isDiagramFamily_lower D').isSmoothEmbedding, (isDiagramFamily_lower D').disjoint,
      (isDiagramFamily_lower D').w_notMem, (isDiagramFamily_lower D').component⟩
  filter_upwards [hsplit A hx hsum hwit, hleft₀ A hx hsum hwit, hleft₁ A hx hsum hwit,
    hpiece₀ A hx hsum hwit, hpiece₁ A hx hsum hwit, hmid _ hsum hcg, hcyc _ hsum hcg,
    nhdsWithin_le_nhds hbase, eventually_all.2 fun i => Ioo_mem_nhdsGT (hτ₁ i)]
    with τ hsplit hleft₀ hleft₁ hpiece₀ hpiece₁ hmid hcyc hbase hτ
  intro h₁
  have hc : ∀ c ∈ ({bandCurve G (τ, 0), slidLower A hx} :
      Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      c ∈ ({slidLower A hx, bandCurve G (τ, 0), (gluedBased L H).lower} :
        Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)) := by
    rintro c (rfl | rfl)
    exacts [.inr (.inl rfl), .inl rfl]
  exact
    { theta_mem := fun k => by
        refine ⟨?_, ?_⟩
        · rw [hS.bands.bands.range_bandCurve]
          exact ⟨π, by simp [Isotopy.wave]⟩
        · rcases eq_or_ne k s with rfl | hks
          · obtain ⟨g, -, -, -, -, -, hslid⟩ := hsum.range_slid
            rw [hslid]
            obtain ⟨hs1, hs2⟩ := hS.path.start
            exact .inl (.inl ⟨π + 2 * π, ⟨by linarith [hε.2, Real.pi_pos],
              by linarith [hε.2]⟩, (hS.bands.bands.isBand k).periodic π 0⟩)
          · rw [hsum.range_other k hks]
            exact ⟨π, rfl⟩
      split := fun c hc' => hsplit.2 c (hc c hc')
      left_base := ⟨C, hC, hCcore, hupC, fun c hc' => hbase A hx c hc'⟩
      left_index := fun c hc' i g g' φ hg hg' hφ u hu hne => by
        have hz : ∀ q : GluedSurface L H, q ∉ ({gluedBasepoint L H}ᶜ ∪ ∅ : Set (GluedSurface L H)) →
            q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
            HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftSelect c i)
              (range ∘ leftUpper L H) q φ 0 := fun q hq _ => by
          simp only [union_empty, mem_compl_iff, mem_singleton_iff, not_not] at hq
          subst hq
          exact (hφ 0 0).2 rfl
        fin_cases i
        exacts [hleft₀ c (hc c hc') g g' φ hg hg' hz u hu hne,
          hleft₁ c (hc c hc') g g' φ hg hg' hz u hu hne]
      piece_index := fun i => by
        fin_cases i
        exacts [hpiece₀ h₁, hpiece₁ h₁]
      glued_index := fun g g' φ hφ u hu hne => by
        let D := withCircles h₁.fst h₁.snd h₁.crosses
        obtain ⟨ν, hν⟩ := (TR.existsUnique_isMaslovIndex (D := D) (x := ⟨g.1, g.2⟩)
          (y := ⟨g'.1, g'.2⟩) φ).exists
        obtain ⟨f, hf, hfw, hnn, hconst⟩ := exists_domain_of_complexStructureDisc (D := D)
          (x := ⟨g.1, g.2⟩) (y := ⟨g'.1, g'.2⟩) hφ hu
        obtain ⟨h0, htop⟩ := hmid h₁.fst h₁.crosses ⟨g.1, g.2⟩ ⟨g'.1, g'.2⟩ φ f ν hf hfw hnn hν
        refine ⟨ν, h0, fun hθ => not_lt.1 fun hlt => ?_, hν⟩
        have hall := hconst (htop hθ (by omega))
        obtain ⟨z, z', hzz⟩ := hne
        exact hzz ((hall z).trans (hall z').symm)
      cycle := hcyc h₁.fst h₁.crosses
      piece_free := fun i y v f _ hv hf hb hnn q hq hq' => by
        refine hfree i τ (hτ i) _ (fun l => (h₁.capped_snd i).isSmoothEmbedding l |>.contMDiff
          |>.continuous) (circleSet_cappedSlid_subset hS hε.2.le hη.2.le hsum i) y v f
          (fun p hp => ?_) hf hb hnn q hq hq'
        obtain ⟨t, ht, rfl⟩ := hv
        obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
        exact mem_iUnion.2 ⟨l, ht l⟩ }

end FloerTheory.BorderedUniqueness.Lower

end FurtherProofs.ImmersedCurves
