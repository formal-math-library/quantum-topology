/-
Lemmas only: the regions of the numbered pairs of the halves of a slide of lower circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.BandCores
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.GeneratorSplit
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftSlide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftTests
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.MapData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.NumberedPairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Regions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.WaveNumbering

/-!
# The regions of numbered pairs

A small window round each crossing of the glued diagram holds one crossing of a small wave with
the upper circles, with a region to it from the crossing of the band sum and one back to that of
the lower circles.  So the left points of each numbered pair of either half of a slide bound
disjoint regions in the left band core, whose third vertices are the left points of the numbered
pairs over the same left generator and arc on the other side.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_pairRegions`: the regions.
-/

open scoped Topology Real
open Set Filter Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve wave)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A left tuple on the torus of the left upper circles has its points on them, one on each. -/
private theorem exists_perm_mem_leftUpper {g : Fin L.genus → GluedSurface L H}
    (hg : SymmetricProductSpace.mk g ∈ torus (range ∘ leftUpper L H)) :
    ∃ σ : Equiv.Perm (Fin L.genus), ∀ l, g l ∈ range (leftUpper L H (σ l)) := by
  obtain ⟨u, hu, he⟩ := hg
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
  exact ⟨σ, fun l => hu (σ l)⟩

/-- The points of a left generator are crossings of the glued diagram. -/
private theorem left_image_subset_crossings (x : L.Generator) :
    left L H '' x.1 ⊆ circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper := by
  rintro _ ⟨y, hy, rfl⟩
  have hc := generator_subset L x hy
  have hd := notMem_disc L (crossings_notMem L hc)
    (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  exact ⟨(circleSet_comp (lowerCircle L H) (lowerIndex L H)).symm.subset
      ((left_mem_lower_iff L H hd).2 hc.1.1),
    (circleSet_comp (upperCircle L H) (upperIndex L H)).symm.subset
      ((left_mem_upper_iff L H (mem_piece L H hd)).2 hc.2)⟩

/-- A left upper circle is one of the glued diagram, inside the left core. -/
private theorem range_leftUpper_subset (m : Fin L.genus) :
    range (leftUpper L H m) = range ((gluedBased L H).upper (pieceUpper L H (.inl m))) ∧
      range (leftUpper L H m) ⊆ interior (leftCore L H) :=
  ⟨(congrArg range (upper_pieceUpper L H (.inl m))).symm,
    (congrArg range (upper_pieceUpper L H (.inl m)).symm).trans_subset
      ((isSplitPiece_cappedBased L H 0).upper_left m)⟩

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- A point of the strips of two bands has one band. -/
private theorem eq_of_mem_strips (hG : IsNeckBands L H Q G) {k k' : Fin (L.genus + H.genus)}
    {p : GluedSurface L H} (h : p ∈ G k '' (univ ×ˢ Ioo (-1) 1))
    (h' : p ∈ G k' '' (univ ×ˢ Ioo (-1) 1)) : k = k' := by
  obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := h
  obtain ⟨⟨t', y'⟩, ⟨-, hy'⟩, he⟩ := h'
  exact hG.bands.eq_of_apply_eq _ _ _ _ (abs_lt.2 hy) (abs_lt.2 hy') he.symm

/-- A small wave runs in the strip of its band. -/
private theorem range_wave_subset_strip (hG : IsNeckBands L H Q G) {τ : ℝ} (hτ : |τ| < 1)
    (k : Fin (L.genus + H.genus)) :
    range (bandCurve G (τ, 0) k) ⊆ G k '' (univ ×ˢ Ioo (-1) 1) := by
  rw [hG.bands.range_bandCurve]
  rintro _ ⟨t, rfl⟩
  refine ⟨(t, wave (τ, 0) t), ⟨mem_univ _, abs_lt.1 ?_⟩, rfl⟩
  simp only [wave, zero_mul, add_zero]
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg τ) (Real.abs_sin_le_one t)).trans_lt hτ

/-- **Windows at the crossings.**  For a narrow band sum and then a small wave the window of a
crossing meets the wave and the upper circles in one point, on the bands and circles of the
crossing, with regions between the two. -/
private theorem exists_crossingWindows (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ Un : GluedSurface L H → Set (GluedSurface L H),
    (∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper, Un p ∈ 𝓝 p) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ k m,
      ∀ p ∈ range ((gluedBased L H).lower k) ∩ range ((gluedBased L H).upper m),
      ∃ u ∈ Ioo 0 (2 * π), G k (u, 0) = p ∧ ∃ y,
        (∀ q ∈ Un p, ∀ k', q ∈ range (bandCurve G (τ, 0) k') →
          q ∈ circleSet (gluedBased L H).upper →
          k' = k ∧ q ∈ range ((gluedBased L H).upper m) ∧ q = y) ∧
        (∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet (gluedBased L H).upper)
            ((gluedBased L H).upper m) (bandCurve G (τ, 0) k) (c k) K E Φ Ψ φ ∧
          K ⊆ G k '' (Icc (min u π - ρ) (max u π + ρ) ×ˢ Icc (-(3 * τ)) (3 * τ)) ∧
          (∀ k', (K ∩ range (c k')).Nonempty → k' = k) ∧
          Ψ (-Complex.I) = y ∧ Ψ Complex.I = p ∧ Ψ (-1) = G k (π, 0)) ∧
        ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet (gluedBased L H).upper)
            ((gluedBased L H).upper m) ((gluedBased L H).lower k) (bandCurve G (τ, 0) k)
            K E Φ Ψ φ ∧
          K ⊆ G k '' ((if u < π then Icc (-ρ) (u + ρ) else Icc (u - ρ) (2 * π + ρ)) ×ˢ
            Icc (-(3 * τ)) (3 * τ)) ∧
          Ψ (-Complex.I) = p ∧ Ψ Complex.I = y ∧ Ψ (-1) = G k (0, 0) := by
  let X : Set (GluedSurface L H) :=
    circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper
  have hG := hS.bands.bands
  have hcore : ∀ k, range ((gluedBased L H).lower k) = range fun t => G k (t, 0) :=
    fun k => (hS.bands.core k).symm
  have hat : ∀ p : X, ∃ (k m : Fin (L.genus + H.genus)) (u : ℝ), u ∈ Ioo 0 (2 * π) ∧ u ≠ π ∧
      G k (u, 0) = (p : GluedSurface L H) ∧ G k (u, 0) ∈ range ((gluedBased L H).upper m) := fun p => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 p.2.1
    obtain ⟨m, hm⟩ := mem_iUnion.1 p.2.2
    obtain ⟨t, ht⟩ := (hcore k).subset hk
    obtain ⟨u, hu, he⟩ := Periodic.exists_mem_Ico₀ (f := fun t => G k (t, (0 : ℝ)))
      (fun t => (hG.isBand k).periodic t 0) Real.two_pi_pos t
    have hGu : G k (u, 0) = (p : GluedSurface L H) := he.symm.trans ht
    refine ⟨k, m, u, ⟨hu.1.lt_of_ne fun h0 => ?_, hu.2⟩, fun hπ => ?_, hGu, hGu ▸ hm⟩
    · subst h0
      exact (hS.zeros k).1 ((congrArg (· ∈ circleSet (gluedBased L H).upper) hGu).mpr p.2.2)
    · subst hπ
      exact (hS.zeros k).2 ((congrArg (· ∈ circleSet (gluedBased L H).upper) hGu).mpr p.2.2)
  choose kx mx ux hux huxπ hGx hmx using hat
  set W : X → Set (GluedSurface L H) := fun p =>
    G (kx p) '' (univ ×ˢ Ioo (-1) 1) ∩ (⋃ m' ∈ ({mx p}ᶜ : Set _), range ((gluedBased L H).upper m'))ᶜ with hWdef
  have hWn : ∀ p : X, W p ∈ 𝓝 (G (kx p) (ux p, 0)) := fun p => by
    refine inter_mem ((hG.isBand _).isOpen_image (isOpen_univ.prod isOpen_Ioo)
      (fun q hq => abs_lt.2 hq.2) |>.mem_nhds ⟨(ux p, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩)
      (((toFinite _).isClosed_biUnion fun m' _ =>
        (gluedBased L H).isCurveFamily_upper.isClosed_range m').isOpen_compl.mem_nhds fun h => ?_)
    obtain ⟨m', hm', h'⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 ((gluedBased L H).upper_disjoint hm') h' (hmx p)
  choose W₁ hW₁ hW₁sub hev using fun p : X => exists_slideRegions (D := gluedBased L H) hG hcore hS.path
    (kx p) (mx p) (hux p) (huxπ p) (hmx p) (hWn p) hρ
  have : Finite X :=
    (finite_curves_inter (gluedBased L H).isCurveFamily_lower (gluedBased L H).isCurveFamily_upper (gluedBased L H).crosses).to_subtype
  refine ⟨fun p => ⋃ h : p ∈ X, W₁ ⟨p, h⟩, fun p hp => ?_, ?_⟩
  · exact mem_of_superset
      ((congrArg (fun a => W₁ ⟨p, hp⟩ ∈ 𝓝 a) (hGx ⟨p, hp⟩)).mp (hW₁ ⟨p, hp⟩))
      (subset_iUnion_of_subset hp subset_rfl)
  filter_upwards [eventually_all.2 hev] with ε hε
  filter_upwards [eventually_all.2 hε] with η hη c hc
  filter_upwards [eventually_all.2 fun p => hη p c hc, Ioo_mem_nhdsGT one_pos]
    with τ hτ hτ1 k m p ⟨hpk, hpm⟩
  have hp : p ∈ X := ⟨mem_iUnion.2 ⟨k, hpk⟩, mem_iUnion.2 ⟨m, hpm⟩⟩
  set P : X := ⟨p, hp⟩
  have hP : G (kx P) (ux P, 0) = p := hGx P
  obtain rfl : kx P = k := by
    by_contra hne
    exact disjoint_left.1 ((gluedBased L H).lower_disjoint hne) ((hcore _).symm.subset ⟨ux P, hP⟩) hpk
  obtain rfl : mx P = m := by
    by_contra hne
    exact disjoint_left.1 ((gluedBased L H).upper_disjoint hne) (hP ▸ hmx P) hpm
  obtain ⟨y, -, hy, ⟨K, E, Φ, Ψ, φ, h₁, h₂, h₃, h₄, h₅, h₆⟩,
    K', E', Φ', Ψ', φ', g₁, g₂, g₃, g₄, g₅⟩ := hτ P
  refine ⟨ux P, hux P, hP, y, fun q hq k' hqk' hqu => ?_,
    ⟨K, E, Φ, Ψ, φ, h₁, h₂, h₃, h₄, h₅.trans hP, h₆⟩,
    K', E', Φ', Ψ', φ', g₁, g₂, g₃.trans hP, g₄, g₅⟩
  obtain ⟨_, hq⟩ := mem_iUnion.1 hq
  obtain ⟨hqs, hqo⟩ := hW₁sub P hq
  obtain rfl : k' = kx P := eq_of_mem_strips hS.bands
    (range_wave_subset_strip hS.bands (abs_lt.2 ⟨by linarith [hτ1.1], hτ1.2⟩) k' hqk') hqs
  obtain ⟨m', hm'⟩ := mem_iUnion.1 hqu
  obtain rfl : m' = mx P := by
    by_contra hne
    exact hqo (mem_iUnion₂.2 ⟨m', hne, hm'⟩)
  exact ⟨rfl, hm', hy.subset ⟨⟨hqk', hm'⟩, hq⟩⟩

/-- Small rectangles round a left circle, over the left half for the arc, are in the left band
core. -/
private theorem eventually_rect_mem_leftBandCore (hG : IsNeckBands L H Q G) (i : Fin 2)
    (l : Fin L.genus) (ρ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ t y : ℝ, y ∈ Icc (-(3 * τ)) (3 * τ) →
      (pieceLower L H i (.inl l) = arcPlace L H (Fin.rev i) → t ∈ Icc (-ρ) (π + ρ)) →
      G (pieceLower L H i (.inl l)) (t, y) ∈ leftBandCore L H G i ρ κ := by
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective l
  rcases z with z | a
  · have hk : pieceLower L H i (.inl (finSumFinEquiv (.inl z))) = arcPlace L H (Fin.rev i) := by
      simp [pieceLower, lowerPlace, arcPlace]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < κ / 3 by linarith))]
      with τ hτ t y hy ht
    rw [mem_Iio] at hτ
    exact .inr ⟨(t, y), ⟨ht hk, by linarith [hy.1], by linarith [hy.2]⟩, by rw [hk]⟩
  set k := pieceLower L H i (.inl (finSumFinEquiv (.inr a)))
  have hk : lowerIndex L H k = .inl (.inl a) := by simp [k, pieceLower, lowerPlace]
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * π), G k (t, y) ∈ interior (leftCore L H) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      ((hG.bands.isBand k).contMDiff.continuous.comp continuous_swap).continuousAt.eventually_mem
        (x := ((0 : ℝ), t)) (isOpen_interior.mem_nhds ?_)
    obtain ⟨v, hv⟩ := ((hG.core k).trans (congrArg (fun x => range (lowerCircle L H x)) hk)).subset
      ⟨t, rfl⟩
    show G k (t, 0) ∈ _
    rw [← show _ = G k (t, 0) from hv]
    exact left_mem_interior_leftCore L H
      (notMem_disc L (alpha_notMem L a v) (Metric.closedBall_subset_ball (by norm_num : (1 / 3 : ℝ) < 1)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < r / 3 by linarith))]
    with τ hτ t y hy _
  rw [mem_Iio] at hτ
  obtain ⟨t', ht', he⟩ := Periodic.exists_mem_Ico₀ (f := fun t => G k (t, y))
    (fun t => (hG.bands.isBand k).periodic t y) Real.two_pi_pos t
  refine .inl ?_
  rw [show G k (t, y) = G k (t', y) from he]
  refine interior_subset (hball ?_ t' (Ico_subset_Icc_self ht'))
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- On the arc of the left piece a crossing with the left upper circles is on the left half. -/
private theorem lt_pi_of_mem_leftCore (hG : IsNeckBands L H Q G) {i : Fin 2}
    {k : Fin (L.genus + H.genus)} (hk : k = arcPlace L H (Fin.rev i)) {u : ℝ}
    (hu : u ∈ Ioo 0 (2 * π)) (h : G k (u, 0) ∈ leftCore L H) : u < π := by
  subst hk
  exact lt_of_not_ge fun hle => hG.notMem_leftCore ⟨hle, hu.2.le⟩ (Fin.rev i) h

/-- **The regions of numbered pairs.**  Each numbered source pair of either half has regions, and
they end at the numbered target pairs over the same left generator and piece. -/
theorem eventually_pairRegions (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) (hN : IsNiceBordered L)
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ)
    {U V : Fin 2 → Set (GluedSurface L H)}
    (hUV : ∀ i, IsOpen (U i) ∧ IsOpen (V i) ∧ Disjoint (U i) (V i) ∧
      gluedBasepoint L H ∉ U i ∪ V i ∧ leftBandCore L H G i ρ κ ⊆ U i ∧
      rightBandCore L H G i ρ κ ⊆ V i)
    {ι : Type} {eL : ι → L.Generator} (heL : Injective eL) :
    ∃ Un : GluedSurface L H → Set (GluedSurface L H),
    (∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper, Un p ∈ 𝓝 p) ∧
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      ∀ (hM : IsDiagramFamily (gluedBased L H) (bandCurve G (τ, 0)))
        (hMu : CurveFamily.Crosses (bandCurve G (τ, 0)) (gluedBased L H).upper)
        (r₁ : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
        (e₁ : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
          (withCircles hM (isDiagramFamily_upper (gluedBased L H)) hMu).Generator),
      IsWaveNumbering Un eL r₁ e₁ →
      (∀ (h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx))
          (r₀ : MatchedGenerator L (Glue.alphaDiagram A hx) eL →
            Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
          (e₀ : {p : ι × MatchedGenerator L (Glue.alphaDiagram A hx) eL //
            chosenIdem L eL p.1 = matchedIdem L (Glue.alphaDiagram A hx) p.2} →
            h₁.source.Generator),
        (∀ y, (r₀ y).1 ∈ (Glue.alphaDiagram A hx).occupied y.1 ∧
          ∀ t, SymmetricProductSpace.mk t = (r₀ y).2 → range t = right L H '' y.1.1) →
        (∀ p, IsGluedPair L (Glue.alphaDiagram A hx) (e₀ p) (eL p.1.1) p.1.2.1) →
        ∀ p, ∃ yL vL : Fin L.genus → GluedSurface L H,
          HasLeftRegions h₁ (fun k => G k (π, 0)) (r₀ p.1.2).1 (U (r₀ p.1.2).1)
            (leftBandCore L H G (r₀ p.1.2).1 ρ κ) (rightBandCore L H G (r₀ p.1.2).1 ρ κ) yL vL ∧
          (e₀ p).1 = pieceGlue (r₀ p.1.2).2 (SymmetricProductSpace.mk yL) ∧
          ∀ q, (r₁ q.1.2).1 = (r₀ p.1.2).1 → q.1.1 = p.1.1 →
            (e₁ q).1 = pieceGlue (r₁ q.1.2).2 (SymmetricProductSpace.mk vL)) ∧
      ∀ (h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0)))
          (r₂ : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
          (e₂ : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
            h₂.target.Generator),
        (∀ y, (r₂ y).1 ∈ H.occupied y.1 ∧
          ∀ t, SymmetricProductSpace.mk t = (r₂ y).2 → range t = right L H '' y.1.1) →
        (∀ p, IsGluedPair L H (e₂ p) (eL p.1.1) p.1.2.1) →
        ∀ p, ∃ yL vL : Fin L.genus → GluedSurface L H,
          HasLeftRegions h₂ (fun k => G k (0, 0)) (r₁ p.1.2).1 (U (r₁ p.1.2).1)
            (leftBandCore L H G (r₁ p.1.2).1 ρ κ) (rightBandCore L H G (r₁ p.1.2).1 ρ κ) yL vL ∧
          (e₁ p).1 = pieceGlue (r₁ p.1.2).2 (SymmetricProductSpace.mk yL) ∧
          ∀ q, (r₂ q.1.2).1 = (r₁ p.1.2).1 → q.1.1 = p.1.1 →
            (e₂ q).1 = pieceGlue (r₂ q.1.2).2 (SymmetricProductSpace.mk vL) := by
  classical
  obtain ⟨Un, hUn, hwin⟩ := exists_crossingWindows hS hρ
  refine ⟨Un, hUn, ?_⟩
  have htests := fun i => eventually_exists_leftTests hS hN i hρ hκ (hUV i).1 (hUV i).2.1
    (hUV i).2.2.1 (hUV i).2.2.2.2.1 (hUV i).2.2.2.2.2 (hUV i).2.2.2.1
  have hD := (gluedBased L H).lower_disjoint
  have hleft := circleSet_leftUpper_subset (L := L) (H := H)
  have hupc : IsClosed (circleSet (leftUpper L H)) := isClosed_iUnion_of_finite fun m => by
    rw [(range_leftUpper_subset m).1]
    exact (gluedBased L H).isCurveFamily_upper.isClosed_range _
  filter_upwards [hwin, eventually_all.2 htests, Ioo_mem_nhdsGT hS.path.pos] with ε hεw hεt hεδ
  filter_upwards [hεw, eventually_all.2 hεt, Ioo_mem_nhdsGT hS.path.pos] with η hηw hηt hηδ
    A hx hs hw
  filter_upwards [hηw _ hs, eventually_all.2 fun i => hηt i A hx hs hw,
    eventually_all.2 fun i => eventually_all.2 fun l =>
      eventually_rect_mem_leftBandCore hS.bands i l ρ hκ,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)]
    with τ hτw htest hrect hτ hM hMu r₁ e₁ he₁
  have hτ1 : |τ| < 1 := abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hlow : ∀ k, range ((gluedBased L H).lower k) ⊆ G k '' (univ ×ˢ Ioo (-1) 1) := fun k =>
    (hS.bands.core k).symm.trans_subset
      (range_subset_iff.2 fun t => ⟨(t, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩)
  have hinj : ∀ (i : Fin 2) {l l' : Fin L.genus},
      pieceLower L H i (.inl l) = pieceLower L H i (.inl l') → l = l' :=
    fun i _ _ h => Sum.inl_injective ((pieceLower L H i).injective h)
  -- the regions at the points make the regions of a pair
  have assemble : ∀ (b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H) (z₀ : ℝ),
      (b = bandCurve G (τ, 0) ∧ b' = slidLower A hx ∧ z₀ = π ∨
        b = (gluedBased L H).lower ∧ b' = bandCurve G (τ, 0) ∧ z₀ = 0) →
      ∀ (h : IsLowerTriple b b') (i : Fin 2) (σ : Equiv.Perm (Fin L.genus))
        (yL vL : Fin L.genus → GluedSurface L H),
      (∀ l, ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet (gluedBased L H).upper)
          ((gluedBased L H).upper (pieceUpper L H (.inl (σ l)))) (b (pieceLower L H i (.inl l)))
          (b' (pieceLower L H i (.inl l))) K E Φ Ψ φ ∧
        K ⊆ leftBandCore L H G i ρ κ ∧
        K ⊆ G (pieceLower L H i (.inl l)) '' (univ ×ˢ Ioo (-1) 1) ∧
        (∀ a ∈ K, ∀ k', a ∈ range (b k') ∪ range (b' k') → k' = pieceLower L H i (.inl l)) ∧
        Ψ (-1) = G (pieceLower L H i (.inl l)) (z₀, 0) ∧ Ψ Complex.I = yL l ∧
        Ψ (-Complex.I) = vL l) →
      HasLeftRegions h (fun k => G k (z₀, 0)) i (U i) (leftBandCore L H G i ρ κ)
        (rightBandCore L H G i ρ κ) yL vL := by
    intro b b' z₀ hb h i σ yL vL hl
    choose S E Φ Ψ φ hreg hSK hstrip hoth hv₁ hy hv using hl
    have hdisj : Pairwise (onFun Disjoint S) := fun l l' hne => disjoint_left.2 fun a ha ha' =>
      hne (hinj i (eq_of_mem_strips hS.bands (hstrip l ha) (hstrip l' ha')))
    have hreg' : ∀ l, HS.IsTranslateRegion (S := (gluedBased L H).Surface)
        (circleSet (leftUpper L H)) (leftUpper L H (σ l)) (leftSelect b i l) (leftSelect b' i l)
        (S l) (E l) (Φ l) (Ψ l) (φ l) := fun l =>
      have e : (gluedBased L H).upper (pieceUpper L H (.inl (σ l))) = leftUpper L H (σ l) :=
        upper_pieceUpper L H (.inl (σ l))
      e ▸ isTranslateRegion_subset (hreg l) hleft hupc
    have hoth' : ∀ l, ∀ a ∈ S l, a ∈ circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) →
        a ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l) := by
      intro l a ha
      rintro (h' | h') <;> obtain ⟨l', hl'⟩ := mem_iUnion.1 h'
      · obtain rfl := hinj i (hoth l a ha _ (.inl hl'))
        exact .inl hl'
      · obtain rfl := hinj i (hoth l a ha _ (.inr hl'))
        exact .inr hl'
    refine ⟨σ, S, E, Φ, Ψ, φ, hreg', hdisj, hSK, hoth', hv₁, hy, hv, fun X hX => ?_⟩
    obtain ⟨O, hO, hOU, hSO, hOd, hclass, hdisc⟩ :=
      htest i b b' z₀ hb h σ S E Φ Ψ φ hreg' hdisj hSK hoth' hv₁ hX
    have hx' : (fun l => Ψ l (-1)) = leftSelect (fun k => G k (z₀, 0)) i := funext hv₁
    have hy' : (fun l => Ψ l Complex.I) = yL := funext hy
    rw [hx', hy'] at hclass
    have hout : ∀ {q}, q ∉ U i ∪ V i →
        q ∉ leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ := fun hq hq' =>
      hq (hq'.imp (fun h => (hUV i).2.2.2.2.1 h) fun h => (hUV i).2.2.2.2.2 h)
    exact ⟨O, hO, hOU, hSO, hOd,
      fun v χ ν hμ hν hpos hzero => (hclass v χ ν hμ hν hpos fun q hq => hzero q (hout hq)).2,
      fun k P P' hP g g' hg hg' φ' hzero =>
        hdisc k P P' hP g g' hg hg' φ' fun q hq => hzero q (hq.imp id hout)⟩
  refine ⟨fun h₁ r₀ e₀ hr₀ he₀ p => ?_, fun h₂ r₂ e₂ hr₂ he₂ p => ?_⟩
  · obtain ⟨-, -, -, hpairs⟩ := numberedPairs heL hr₀ he₀
    obtain ⟨gL, hgb, hgu, hgint, hgr, hge⟩ := hpairs p
    obtain ⟨σ, hσ⟩ := exists_perm_mem_leftUpper (L := L) (H := H) hgu
    set i := (r₀ p.1.2).1
    have hcross : ∀ l, gL l ∈ range ((gluedBased L H).lower (pieceLower L H i (.inl l))) ∩
        range ((gluedBased L H).upper (pieceUpper L H (.inl (σ l)))) := fun l => by
      refine ⟨(hS.bands.core _).subset ((mem_range_slid_iff hS hεδ.2 hηδ.2 hs
        (mem_fixedSide_of_notMem_interior fun h => disjoint_left.1 (disjoint_cores (L := L) (H := H))
          (interior_subset (hgint l)) (interior_subset h)) _).1 (hgb l)),
        (range_leftUpper_subset (σ l)).1.subset (hσ l)⟩
    choose u hu hGu y huniq h₁r h₂r using fun l => hτw _ _ _ (hcross l)
    refine ⟨gL, y, assemble _ _ π (.inl ⟨rfl, rfl, rfl⟩) h₁ i σ gL y fun l => ?_, hge,
      fun q hqi hqa => ?_⟩
    · obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hc, hv, hy, hv₁⟩ := h₁r l
      have hKs : K ⊆ G (pieceLower L H i (.inl l)) '' (univ ×ˢ Ioo (-1) 1) := hK.trans
        (image_mono (prod_mono (subset_univ _) fun b hb =>
          ⟨by linarith [hb.1, hτ.2], by linarith [hb.2, hτ.2]⟩))
      refine ⟨K, E, Φ, Ψ, φ, hR, hK.trans ?_, hKs, fun a ha k' => ?_, hv₁, hy, hv⟩
      · rintro _ ⟨⟨t, b⟩, ⟨ht, hb⟩, rfl⟩
        refine hrect i l t b hb fun hk => ?_
        have hlt := lt_pi_of_mem_leftCore hS.bands hk (hu l)
          ((hGu l).symm ▸ interior_subset (hgint l))
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at ht
        exact ⟨by linarith [ht.1, (hu l).1], ht.2⟩
      · rintro (hb | hb)
        · exact eq_of_mem_strips hS.bands (range_wave_subset_strip hS.bands hτ1 k' hb) (hKs ha)
        · exact hc k' ⟨a, ha, hb⟩
    · obtain ⟨g', hg'b, hg'u, hg'int, -, hq⟩ := he₁.left_spec q
      obtain ⟨σ', hσ'⟩ := exists_perm_mem_leftUpper hg'u
      have hval : g' = y := funext fun l => by
        obtain ⟨-, q', hq', hqU⟩ := hg'int l
        obtain ⟨l', rfl⟩ : q' ∈ range gL := by rw [hqa] at hq'; exact hgr.superset hq'
        have hb : g' l ∈ range (bandCurve G (τ, 0) (pieceLower L H i (.inl l))) := hqi ▸ hg'b l
        obtain ⟨hk, -, he⟩ := huniq l' _ hqU _ hb (hleft (mem_iUnion.2 ⟨_, hσ' l⟩))
        obtain rfl := hinj i hk
        exact he
      rw [hq, hval]
  · obtain ⟨gL, hgb, hgu, hgint, -, hge⟩ := he₁.left_spec p
    obtain ⟨σ, hσ⟩ := exists_perm_mem_leftUpper hgu
    set i := (r₁ p.1.2).1
    choose v hv hvU using fun l => (hgint l).2
    have hnear : ∀ l k m, v l ∈ range ((gluedBased L H).lower k) →
        v l ∈ range ((gluedBased L H).upper m) →
        k = pieceLower L H i (.inl l) ∧ m = pieceUpper L H (.inl (σ l)) := fun l k m hk hm => by
      obtain ⟨u, -, -, y, huniq, -⟩ := hτw k m _ ⟨hk, hm⟩
      obtain ⟨he, hm', -⟩ := huniq _ (hvU l) _ (hgb l) (hleft (mem_iUnion.2 ⟨_, hσ l⟩))
      refine ⟨he.symm, by_contra fun hne => ?_⟩
      exact disjoint_left.1 ((gluedBased L H).upper_disjoint hne) hm'
        ((range_leftUpper_subset (σ l)).1.subset (hσ l))
    have hcross : ∀ l, v l ∈ range ((gluedBased L H).lower (pieceLower L H i (.inl l))) ∩
        range ((gluedBased L H).upper (pieceUpper L H (.inl (σ l)))) := fun l => by
      obtain ⟨h', h''⟩ := left_image_subset_crossings _ (hv l)
      obtain ⟨k, hk⟩ := mem_iUnion.1 h'
      obtain ⟨m, hm⟩ := mem_iUnion.1 h''
      obtain ⟨rfl, rfl⟩ := hnear l k m hk hm
      exact ⟨hk, hm⟩
    choose u hu hGu y huniq h₁r h₂r using fun l => hτw _ _ _ (hcross l)
    have hyg : y = gL := funext fun l =>
      (huniq l _ (hvU l) _ (hgb l) (hleft (mem_iUnion.2 ⟨_, hσ l⟩))).2.2.symm
    refine ⟨gL, v, assemble _ _ 0 (.inr ⟨rfl, rfl, rfl⟩) h₂ i σ gL v fun l => ?_, hge,
      fun q hqi hqa => ?_⟩
    · obtain ⟨K, E, Φ, Ψ, φ, hR, hK, hvv, hy, hv₁⟩ := h₂r l
      have hKs : K ⊆ G (pieceLower L H i (.inl l)) '' (univ ×ˢ Ioo (-1) 1) := hK.trans
        (image_mono (prod_mono (subset_univ _) fun b hb =>
          ⟨by linarith [hb.1, hτ.2], by linarith [hb.2, hτ.2]⟩))
      refine ⟨K, E, Φ, Ψ, φ, hR, hK.trans ?_, hKs,
        fun a ha k' hb => eq_of_mem_strips hS.bands ?_ (hKs ha), hv₁,
        hy.trans (congrFun hyg l), hvv⟩
      · rintro _ ⟨⟨t, b⟩, ⟨ht, hb⟩, rfl⟩
        refine hrect i l t b hb fun hk => ?_
        have hlt := lt_pi_of_mem_leftCore hS.bands hk (hu l) (by
          rw [hGu l]
          exact interior_subset ((range_leftUpper_subset (σ l)).2
            ((range_leftUpper_subset (σ l)).1.superset (hcross l).2)))
        rw [if_pos hlt] at ht
        exact ⟨ht.1, by linarith [ht.2]⟩
      · exact hb.elim (fun h => hlow k' h) fun h => range_wave_subset_strip hS.bands hτ1 k' h
    · obtain ⟨-, -, -, hpairs⟩ := numberedPairs heL hr₂ he₂
      obtain ⟨g', hg'b, -, -, hg'r, hq⟩ := hpairs q
      have hval : g' = v := funext fun l => by
        obtain ⟨l', hl'⟩ : v l ∈ range g' := hg'r.superset (hqa ▸ hv l)
        have hb : v l ∈ range ((gluedBased L H).lower (pieceLower L H i (.inl l'))) := by
          rw [← hl', ← hqi]
          exact hg'b l'
        obtain rfl : l' = l := hinj i (by_contra fun hne =>
          disjoint_left.1 (hD hne) hb (hcross l).1)
        exact hl'
      rw [hq, hval]

end FloerTheory.BorderedUniqueness.Lower

end
