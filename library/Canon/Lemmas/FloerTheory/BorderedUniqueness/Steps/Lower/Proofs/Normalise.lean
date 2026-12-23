/-
Slides of the lower circles reduce to band slides.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.CarriedCrossing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.ClearingData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.FootBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Picture
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.PlaneFamily
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.PlanePath
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.PlaneSum
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.RotatedBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Statement
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlidPosition

/-!
# The normal form of a slide of lower circles

A slide of an α-circle or arc over an α-circle is one of the plane picture, whose bridge is a band
path of neck bands adjusted to it.  The β-circles are cleared off the path by an isotopy, the
bands of circles rotated, and an isotopy in the picture carries the slid curves to a small band
sum along the path.  So a property that follows band slides follows the slides.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isLowerSlideInvariant_of_bandSlide`: the reduction.
-/

open Set Function Filter HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness AmbientIsotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {P : AnalyticBorderedDiagram W → Prop}

/-- **The position of a small band sum.**  In the picture of a slide whose bridge is a band path
of neck bands off the upper circles, the slid curves are isotopic to a small band sum along it,
from which `P` passes back. -/
theorem exists_bandSum_position {H : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L H)}
    (h : IsBandSlideInvariant L P) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (gluedBased L H).upper)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    {a q : ℝ → ℝ} {m r r₁ : ℝ} {O C : Set ℂ} (hP : IsSlidePlane a q m r r₁ O C)
    {χ : ℂ → H.Surface} (hχ : BP.IsDisc χ O) (hav : Disjoint (χ '' O) (avoidSet L H Q))
    {s₀ : Fin H.alphaCount ⊕ Fin (2 * 1)} {j₀ : Fin H.alphaCount} {R' : Set H.Surface}
    (hsphO : Metric.sphere (m : ℂ) r ⊆ O)
    (hsph : χ '' Metric.sphere (m : ℂ) r = range (H.alpha j₀))
    (hothers : ∀ k, k ≠ s₀ → k ≠ .inl j₀ →
      Disjoint (χ '' O) (range (Sum.elim H.alpha H.arc k)))
    (hdiff : range (Sum.elim H.alpha H.arc s₀) \ χ '' O = R' \ χ '' O)
    (hcurve : ∀ z ∈ O, χ z ∈ range (Sum.elim H.alpha H.arc s₀) ↔ z.im ^ 2 = a z.re)
    (hnew : ∀ z ∈ O, χ z ∈ R' ↔ z.im ^ 2 = q z.re) {A : AlphaCurves H 1}
    (harcA : ∀ i, range (A.arc i) = if Sum.inr i = s₀ then R' else range (H.arc i))
    (halphaA : range (range ∘ A.alpha) =
      range fun i => if Sum.inl i = s₀ then R' else range (H.alpha i))
    {s j : Fin (L.genus + H.genus)} (hs : lowerIndex L H s = curveIndex s₀)
    (hj : lowerIndex L H j = curveIndex (.inl j₀))
    {F : ℝ → ℝ} {k κ c γ ζ : ℝ} (hB : IsBridge a F m r r₁ k κ c γ ζ)
    {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H} (hG : IsNeckBands L H Q G)
    {θ : ℝ}
    (hGj : ∀ p : ℝ × ℝ, roundLevel m r κ (p.1 + θ, p.2) ∈ O ∧
      G j p = right L H (χ (roundLevel m r κ (p.1 + θ, p.2))))
    {u₀ w₀ δ : ℝ}
    (hψ : IsBandPath G (circleSet (gluedBased L H).upper) s j
      (right L H ∘ χ ∘ bridge F c m r κ k) u₀ w₀ δ)
    (hψK : Disjoint (pathRect (right L H ∘ χ ∘ bridge F c m r κ k) δ 1) (fixedSide L H ∪ Q))
    (hrect : ∀ x y : ℝ, |x| ≤ δ → y ∈ Icc 0 1 → bridge F c m r κ k (x, y) ∈ O)
    (hzero : ∀ i, G i (0, 0) ∉ circleSet (gluedBased L H).upper ∧
      G i (π, 0) ∉ circleSet (gluedBased L H).upper) :
    ∃ (A' : AlphaCurves H 1) (hx : A'.Crosses (BetaCurves.self H))
      (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (avoidSet L H Q)),
      (∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i)) ∧
      range (range ∘ fun i => Φ.map 1 ∘ A.alpha i) = range (range ∘ A'.alpha) ∧
      (P (alphaDiagram A' hx) → P H) := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  set χG : ℂ → GluedSurface L H := right L H ∘ χ
  have hcl : Disjoint (χ '' O) (closure H.endChart.source) := hav.mono_right subset_union_left
  have hsrc : MapsTo χ O (right L H).source := fun z hz =>
    mem_source_of_notMem_closure L H (disjoint_left.1 hcl (mem_image_of_mem χ hz))
  have hinj : InjOn χG O := fun z hz w hw he =>
    hχ.injOn hz hw ((right L H).injOn (hsrc hz) (hsrc hw) he)
  set ψ := right L H ∘ χ ∘ bridge F c m r κ k
  have hjfix : ∀ p : ℝ × ℝ, |p.2| < 1 → G j p ∉ fixedSide L H := fun p _ => by
    rw [(hGj p).2]
    exact right_notMem_fixedSide (disjoint_left.1 hcl (mem_image_of_mem χ (hGj p).1))
  have hsfix : ∀ x ∈ Icc (-δ) δ, G s (u₀ + x, 0) ∉ fixedSide L H := fun x hx' => by
    rw [← hψ.apply_start x 0 (abs_le.2 hx') (by simp [hψ.pos.le])]
    exact fun h' => disjoint_left.1 hψK
      ⟨(x, 0), ⟨hx', le_rfl, zero_le_one⟩, rfl⟩ (Or.inl h')
  -- small sizes
  have hslid := h H Q G hQ hwit hG hβ hzero s j j₀
    (fun b hb => by
      have hb' : curveIndex s₀ = .inl (.inl b) := hs.symm.trans hb
      rcases s₀ with i | i <;> simp [curveIndex] at hb')
    hj ψ u₀ w₀ δ hψ hψK hsfix hjfix
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε0, hεδ⟩ := ((hslid.and
    ((eventually_exists_slidPosition hQ hwit hG hψ hψK hjfix).and
      (hP.eventually_exists_family hB))).and (Ioo_mem_nhdsGT hψ.pos)).exists
  obtain ⟨η, ⟨hη1, ⟨A₀, hxA₀, hsum₀, -⟩, g, Θ, hgc, hg0, hgη, hgb, hgd, hΘ, hiff⟩, hη0, hηδ⟩ :=
    ((hε1.and (hε2.and hε3)).and (Ioo_mem_nhdsGT hψ.pos)).exists
  have hη1' : |η| < 1 := abs_lt.2 ⟨by linarith, by linarith [hψ.lt]⟩
  have hg : ∀ y ∈ Icc 0 (1 - η), |g y| ≤ ε := fun y hy => by
    rw [abs_of_pos (hgb y hy).1]
    exact (hgb y hy).2
  -- the carried curves
  obtain ⟨A', Φ, hΦarc, hΦα, hranges⟩ := exists_carriedCurves (Q := Q) (A := A) hχ hav
    (U := O \ Metric.sphere (m : ℂ) r) hsph hsphO subset_rfl hothers hdiff hΘ
    (T := planeSumSet a F g c m r κ k ε η) (fun z hz => (hnew z hz).trans (hiff z))
    harcA halphaA
  have hsum : (range (fun u => G s (u, 0)) \ χG '' O) ∪
      χG '' (O ∩ planeSumSet a F g c m r κ k ε η) =
      (fun u => G s (u, 0)) '' Icc (u₀ + ε) (u₀ + 2 * π - ε) ∪
        (fun u => G j (u, η)) '' Icc (w₀ + ε) (w₀ + 2 * π - ε) ∪
        ((fun y => ψ (g y, y)) '' Icc 0 (1 - η) ∪ (fun y => ψ (-g y, y)) '' Icc 0 (1 - η)) := by
    refine image_planeSumSet (hG.bands.isBand s) (hG.bands.isBand j) hinj
      (fun z hz => ?_) ?_ (fun u => by simpa using (hGj (u - θ, η)).1)
      (by linarith [hψ.lt, Real.two_le_pi]) hη1' hη0.le hg
      (fun x y hx' hy => hrect x y (hx'.trans hεδ.le) hy)
      (fun x hx' => hψ.apply_start x 0 (hx'.trans hεδ.le) (by simp [hψ.pos.le]))
      (fun x hx' => hψ.apply_end x η (hx'.trans hεδ.le) (by rw [abs_of_pos hη0]; exact hηδ.le))
    · rw [hG.core, hs]
      exact (right_mem_lowerCircle_iff (disjoint_left.1 hcl (mem_image_of_mem χ hz)) s₀).trans
        (hcurve z hz)
    · simp only [(hGj _).2]
      rw [← range_comp]
      exact (Equiv.addRight θ).surjective.range_comp fun u => χG (roundLevel m r κ (u, η))
  have hx₂ : A'.Crosses (BetaCurves.self H) :=
    crosses_carried hG hβ hs hψ hεδ.le hη0.le hcl hranges hg hsum hxA₀ hsum₀
  have hlower : ∀ i, range (slidLower (L := L) A' hx₂ i) =
      if i = s then (range (fun u => G s (u, 0)) \ χG '' O) ∪
        χG '' (O ∩ planeSumSet a F g c m r κ k ε η)
      else range fun u => G i (u, 0) := fun i => by
    refine (range_slidLower_of_ranges hx₂ hcl hranges i).trans ?_
    simp only [hG.core, ← hs, (lowerIndex L H).injective.eq_iff]
    split_ifs with h₁
    · subst h₁; rfl
    · rfl
  have hbs : IsBandSum G s j ψ u₀ w₀ ε η (slidLower (L := L) A' hx₂) :=
    { pos := ⟨hε0, hη0⟩
      isSmoothEmbedding := fun i => (lowerCircle_spec L (alphaDiagram A' hx₂)).1 _
      disjointCircles := fun i l hil => (lowerCircle_spec L (alphaDiagram A' hx₂)).2
        ((lowerIndex L H).injective.ne hil)
      range_other := fun i hi => (hlower i).trans (if_neg hi)
      range_slid := ⟨g, hgc, hg0, hgη, hgb, hgd, ((hlower s).trans (if_pos rfl)).trans hsum⟩ }
  have hw₂ : IsCircleWitness (range (gluedBased L H).w) Q
      (gluedBased L (alphaDiagram A' hx₂)).lower (gluedBased L H).upper := by
    have hw : range (gluedBased L H).w ∪ Q ⊆ insert (gluedBasepoint L H) Q :=
      union_subset (range_subset_iff.2 fun _ => mem_insert _ _) (subset_insert _ _)
    exact hbs.isCircleWitness (a := (gluedBased L H).lower) hψ hεδ hηδ (finite_range _) hQ
      ⟨hG.bands.isBand, hG.bands.eq_of_apply_eq,
        fun i p hp h' => hG.bands.notMem i p hp (hw h')⟩
      (fun i => (hG.core i).symm) hwit
      (disjoint_left.2 fun p hp hpr => disjoint_left.1 hψK hpr
        (hp.imp (fun h' => range_w_subset_fixedSide h') id))
  exact ⟨A', hx₂, Φ, hΦarc, hΦα, hη1 A' hx₂ hbs hw₂⟩

/-- **Slides of lower circles reduce to band slides.** -/
theorem isLowerSlideInvariant_of_bandSlide (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P)
    (h : IsBandSlideInvariant L P) : IsLowerSlideInvariant L P := by
  intro H Q A hx hQ hwit _ hβ harc hslide
  classical
  have : CompactSpace H.Surface := H.compactSpace
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  -- the picture
  obtain ⟨s₀, j₀, R', a, q, m, r, r₁, O, C, χ, hsj, hP, hχ, hav, hsphO, hsph, hothers, hcurve,
      hnew, hdiff, harcA, halphaA⟩ :=
    exists_slidePlane (avoid := avoidSet L H Q)
      (isClosed_closure.union ((hQ.subset sdiff_subset).image _).isClosed)
      (fun i => (H.circle_spec.2.1 i).1.contMDiff.continuous)
      (fun i => (H.arc_spec.1 i).1.continuous) hslide
  have hcl : ∀ z ∈ O, χ z ∉ closure H.endChart.source := fun z hz h =>
    disjoint_left.1 hav (mem_image_of_mem χ hz) (Or.inl h)
  set χG : ℂ → GluedSurface L H := right L H ∘ χ
  have hχG : BP.IsDisc χG O := by
    obtain ⟨he, he'⟩ := mdifferentiableOn_right L H
    exact isDisc_comp hχ he he' fun z hz => mem_source_of_notMem_closure L H (hcl z hz)
  have hχK : Disjoint (χG '' O) (fixedSide L H ∪ Q) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ (h | h)
    · exact right_notMem_fixedSide (hcl z hz) h
    · exact disjoint_left.1 hav (mem_image_of_mem χ hz) (Or.inr ⟨_, ⟨h,
        right_notMem_fixedSide (hcl z hz)⟩,
        (right L H).left_inv (mem_source_of_notMem_closure L H (hcl z hz))⟩)
  set place : Fin H.alphaCount ⊕ Fin (2 * 1) → Fin (L.genus + H.genus) :=
    fun i => (lowerIndex L H).symm (curveIndex i)
  have hplace : ∀ i, lowerIndex L H (place i) = curveIndex i :=
    fun i => (lowerIndex L H).apply_symm_apply _
  have hplace' : Injective place :=
    (lowerIndex L H).symm.injective.comp (Sum.map_injective.2 ⟨Sum.inr_injective, injective_id⟩)
  set s := place s₀
  set j := place (.inl j₀)
  have hmem : ∀ i, ∀ z ∈ O, χG z ∈ range (lowerCircle L H (lowerIndex L H (place i))) ↔
      χ z ∈ range (Sum.elim H.alpha H.arc i) := fun i z hz => by
    rw [hplace]
    exact right_mem_lowerCircle_iff (hcl z hz) i
  have hothersG : ∀ k, k ≠ s → k ≠ j →
      Disjoint (χG '' O) (range (lowerCircle L H (lowerIndex L H k))) := by
    intro k hks hkj
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hk
    rcases hp : lowerIndex L H k with (b | b) | b
    · rw [hp] at hk
      obtain ⟨t, ht⟩ := hk
      have hl : lowerCircle L H (.inl (.inl b)) t ∈ fixedSide L H :=
        left_mem_fixedSide L H (alpha_notMem L b t)
      exact right_notMem_fixedSide (hcl z hz) (ht ▸ hl)
    all_goals
      obtain ⟨i, rfl⟩ : ∃ i, place i = k := by
        first
          | exact ⟨.inl b, (lowerIndex L H).symm_apply_eq.2 hp.symm⟩
          | exact ⟨.inr b, (lowerIndex L H).symm_apply_eq.2 hp.symm⟩
      exact disjoint_left.1 (hothers i (fun he => hks (he ▸ rfl)) fun he => hkj (he ▸ rfl))
        (mem_image_of_mem χ hz) ((hmem i z hz).1 hk)
  -- bands and path
  have hQd : Disjoint Q (circleSet (lowerCircle L H)) := by
    have h' := hwit.1.mono subset_union_right subset_union_left
    rwa [show circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) from
      circleSet_comp _ (lowerIndex L H)] at h'
  have hr₁ : (r₁ : ℂ) ∈ O := by
    have hq := hP.new_pos r₁ ⟨le_rfl, by linarith [hP.lt, hP.pos]⟩
    refine hP.subset ((hP.mem_region r₁ ?_ ?_ ?_).resolve_right ?_)
    · simp [hP.left_root]
    · simp only [Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hP.lt, hP.pos]
    · simpa using hq.le
    · simpa [hP.left_root] using hq.ne'
  have hcurveG : ∀ z ∈ O, χG z ∈ range (lowerCircle L H (lowerIndex L H s)) ↔
      z.im ^ 2 = a z.re := fun z hz => (hmem s₀ z hz).trans (hcurve z hz)
  obtain ⟨G₀, hG₀, hpos₀, u₀, k, hu₀, hk, hfoot, hspeed⟩ := exists_foot hQ.isClosed hQd hχG
    (hχK.mono_right subset_union_left) hP.contDiff_left hP.left_root hP.left_deriv hr₁ hcurveG
  have hjarc : ∀ l, j ≠ arcPlace L H l := fun l he => by
    have := congrArg (lowerIndex L H) he
    rw [hplace, arcPlace, Equiv.apply_symm_apply] at this
    exact absurd this (by simp [curveIndex])
  obtain ⟨G₁, F, κ, c, γ, ζ, δ, hB, hG₁, hG₁j, hlevO, hψ, hrectO⟩ :=
    exists_planePath hG₀ hpos₀ hχG hP (hplace'.ne hsj) hjarc
      (fun z hz => by rw [hG₀.core]; exact hcurveG z hz) hsphO
      (by
        rw [hG₀.core, hplace, image_comp, hsph, ← range_comp]
        rfl)
      (fun i his hij => by rw [hG₀.core]; exact hothersG i his hij) hu₀ hk hfoot hspeed
  set ψ := χG ∘ bridge F c m r κ k
  have hψO : ∀ {δ' : ℝ}, δ' ≤ δ → pathRect ψ δ' 1 ⊆ χG '' O := by
    rintro δ' hle _ ⟨⟨x, y⟩, ⟨hx', hy⟩, rfl⟩
    exact mem_image_of_mem χG (hrectO x y ((abs_le.2 hx').trans hle) hy).1
  -- the β-circles are cleared
  obtain ⟨δ₀, u₁, u₂, hδ₀, hδ₀δ, hu₁, hu₂, hu₂π, harc₂, hoff, hfree⟩ :=
    exists_clearingAngles hβ harc hG₁ hψ (hχK.mono_left (hψO le_rfl))
  obtain ⟨U, hU, hsub, -, hinj, hloc⟩ := hψ.chart
  obtain ⟨B, hB', δ₁, hδ₁, hδ₁₀, hβB, hiso, hwitB, hclear⟩ := exists_cleared_betas hQ hwit hβ
    (hG₁.bands.isBand s) hU hδ₀
    ((prod_mono_left (Icc_subset_Icc (neg_le_neg hδ₀δ) hδ₀δ)).trans hsub) hinj hloc hu₁ hu₂
    (by linarith [hψ.lt, Real.two_le_pi])
    (fun x y hx' hy => hψ.apply_start x y (hx'.trans hδ₀δ) (hy.trans hδ₀δ))
    (fun x y hx' hy0 hy1 => (hrectO x y (hx'.trans hδ₀δ) ⟨hy0.le, hy1⟩).2 hy0) hoff
    (hχK.mono_left (hψO hδ₀δ)) hfree
  set H₂ := curvesDiagram (AlphaCurves.self H) B hB'
  have : CompactSpace (GluedSurface L H₂) := (isOfType_gluedSurface L H₂).compactSpace
  have hG₁' : IsNeckBands L H₂ Q G₁ := isNeckBands_curves hB' hG₁
  -- the bands are rotated
  obtain ⟨G₂, θ, δ₂, hδ₂, hδ₂₁, hG₂, hG₂eq, hψ₂, hzero⟩ :
      ∃ (G₂ : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H)
        (θ : Fin (L.genus + H.genus) → ℝ) (δ₂ : ℝ), 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧
        IsNeckBands L H₂ Q G₂ ∧ (∀ i p, G₂ i p = G₁ i (p.1 + θ i, p.2)) ∧
        IsBandPath G₂ (circleSet (gluedBased L H₂).upper) s j ψ (u₀ - θ s) (π - θ j) δ₂ ∧
        ∀ i, G₂ i (0, 0) ∉ circleSet (gluedBased L H₂).upper ∧
          G₂ i (π, 0) ∉ circleSet (gluedBased L H₂).upper :=
    exists_rotated_bands (H := H₂) hG₁' hψ hδ₁ (hδ₁₀.trans hδ₀δ)
      (show u₀ + δ₁ ≤ u₂ by linarith) harc₂ (hclear.mono_right subset_union_right).symm
      (fun u hu => disjoint_right.1 hclear (Or.inl (mem_image_of_mem _ hu)))
  have hδ₂δ : δ₂ ≤ δ := hδ₂₁.trans (hδ₁₀.trans hδ₀δ)
  let A₂ : AlphaCurves H₂ 1 := ⟨A.alpha, A.arc, A.circle_spec, A.arc_spec, A.arc_rays, A.connected⟩
  obtain ⟨A', hx', Φ, hΦarc, hΦα, hPA⟩ := exists_bandSum_position (H := H₂) h hQ hwitB hβB hP hχ
    hav hsphO hsph hothers hdiff hcurve hnew (A := A₂) harcA halphaA (hplace s₀) (hplace _) hB
    hG₂ (θ := θ j) (fun p => ⟨hlevO _, (hG₂eq j p).trans (congrFun hG₁j _)⟩) hψ₂
    (hχK.mono_left (hψO hδ₂δ))
    (fun x y hx' hy => (hrectO x y (hx'.trans hδ₂δ) hy).1) hzero
  exact ⟨⟨A'.alpha, A'.arc, A'.circle_spec, A'.arc_spec, A'.arc_rays, A'.connected⟩, B, hx', Φ,
    hΦarc, hΦα, hβB, hiso, fun hP' => of_betaIsotopy hm htr hfi hQ hwit hβ hB' hβB hiso (hPA hP')⟩

end FloerTheory.BorderedUniqueness.Lower

end
