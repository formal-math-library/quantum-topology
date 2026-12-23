/-
Neck bands whose core runs down through the foot of a slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.NeckBands
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.RightSystems
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.StripBands
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation

/-!
# Bands at the foot of a slide

Neck bands can be made positive by turning their heights over, and reflecting all of them about
the angle `π / 2` keeps them positive neck bands with the other direction along the cores.  The
core of a circle can also be turned.  So one of them passes the foot, a point where the curve in
the plane of a disc crosses the axis squarely, at an angle between `π` and `2π` and downwards.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_foot`: the bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsPositiveAt flipBand reverseBand)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Band

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : Type*}

/-- Maps with values in the strips of disjoint bands off a set are disjoint bands off it, if they
are bands. -/
theorem isBandFamily_of_forall {K : Set S} {G G' : n → ℝ × ℝ → S} (hG : IsBandFamily K G)
    (hb : ∀ k, IsBand (G' k))
    (hmem : ∀ k (p : ℝ × ℝ), |p.2| < 1 → ∃ p' : ℝ × ℝ, |p'.2| < 1 ∧ G' k p = G k p') :
    IsBandFamily K G' where
  isBand := hb
  eq_of_apply_eq i j p q hp hq he := by
    obtain ⟨p', hp', hi⟩ := hmem i p hp
    obtain ⟨q', hq', hj⟩ := hmem j q hq
    exact hG.eq_of_apply_eq i j p' q' hp' hq' (hi ▸ hj ▸ he)
  notMem k p hp := by
    obtain ⟨p', hp', hk⟩ := hmem k p hp
    exact hk ▸ hG.notMem k p' hp'

variable [RiemannSurface S]

/-- Moving the angles of a band keeps the orientation. -/
theorem isPositiveAt_shift {G : ℝ × ℝ → S} (hG : IsBand G) (c : ℝ) :
    IsPositiveAt (fun p => G (p.1 + c, p.2)) 0 ↔ IsPositiveAt G 0 := by
  rw [hG.isPositiveAt_iff 0 c]
  have e : ∀ r : ℝ × ℝ, ((r.1 + c, r.2) : ℝ × ℝ) = r + (c, 0) := fun r => by ext <;> simp
  simp only [IsPositiveAt, HS.bandArea, zero_add]
  simp only [e, fderiv_comp_add_right (f := fun r => chartAt ℂ (G (c, 0)) (G r)) ((c, 0) : ℝ × ℝ)]
  simp

omit [RiemannSurface S] in
/-- The velocity of the core of a band is not zero. -/
theorem curveVelocity_core_ne_zero {G : ℝ × ℝ → S} (hG : IsBand G) (u : ℝ) :
    curveVelocity (fun t => G (t, 0)) u ≠ 0 := by
  intro h
  replace h := (hG.curveVelocity_eq (γ := fun t => G (t, 0)) (q := fun t => (t, 0))
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u 0)) EventuallyEq.rfl).symm.trans h
  have := hG.bandDeriv_injective (p := (u, 0)) (by simp) (h.trans (map_zero _).symm)
  simp at this

omit [RiemannSurface S] in
/-- The velocity of the core run affinely. -/
theorem curveVelocity_core_affine {G : ℝ × ℝ → S} (hG : IsBand G) (c σ u : ℝ) :
    curveVelocity (fun t => G (c + σ * t, 0)) u =
      σ • curveVelocity (fun t => G (t, 0)) (c + σ * u) := by
  refine (hG.curveVelocity_eq (γ := fun t => G (c + σ * t, 0)) (q := fun t => (c + σ * t, 0))
    ((((hasDerivAt_id u).const_mul σ).const_add c).prodMk (hasDerivAt_const u 0))
    EventuallyEq.rfl).trans ?_
  rw [show ((σ * 1, 0) : ℝ × ℝ) = σ • (1, 0) by simp, map_smul]
  exact congrArg (σ • ·) (hG.curveVelocity_eq (γ := fun t => G (t, 0)) (q := fun t => (t, 0))
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ 0)) EventuallyEq.rfl).symm

/-- A curve in the image of the zero set of `Y ^ 2 - a X` under a disc passes a square crossing
`r₁` of the axis with a vertical velocity. -/
theorem exists_vertical_velocity {χ : ℂ → S} {O : Set ℂ} (hχ : BP.IsDisc χ O) {a : ℝ → ℝ}
    {r₁ : ℝ} (ha : ContDiff ℝ ∞ a) (hder : deriv a r₁ ≠ 0) (hr₁ : (r₁ : ℂ) ∈ O)
    {γ : ℝ → S} {v : ℝ} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ)
    (hv : γ v = χ r₁) (hne : curveVelocity γ v ≠ 0)
    (hcurve : ∀ z ∈ O, χ z ∈ range γ → z.im ^ 2 = a z.re) :
    ∃ κ : ℝ, κ ≠ 0 ∧
      curveVelocity γ v =
        curveVelocity (fun x : ℝ => χ ((r₁ : ℂ) - (κ * x : ℝ) * Complex.I)) 0 := by
  have hloc := hχ.isLocalDiffeomorphAt hr₁
  set ζ : ℝ → ℂ := hloc.localInverse ∘ γ with hζ
  have hζv : ζ v = r₁ := by
    rw [hζ, comp_apply, hv, hloc.localInverse_left_inv hloc.localInverse_mem_target]
  have hsrc : ∀ᶠ u in 𝓝 v, γ u ∈ hloc.localInverse.source :=
    hγ.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds (hv ▸ hloc.localInverse_mem_source))
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ζ v := by
    have h := hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp)
    rw [← hv] at h
    exact h.comp v (hγ.mdifferentiableAt (by simp))
  have hD := (mdifferentiableAt_iff_differentiableAt.1 hd).hasDerivAt
  have hchi : γ =ᶠ[𝓝 v] χ ∘ ζ := by
    filter_upwards [hsrc] with u hu using (hloc.localInverse_right_inv hu).symm
  have heq : (fun u => (ζ u).im ^ 2) =ᶠ[𝓝 v] fun u => a (ζ u).re := by
    filter_upwards [hchi,
      hD.continuousAt.preimage_mem_nhds (hχ.isOpen.mem_nhds (hζv.symm ▸ hr₁))] with u hu hO
    exact hcurve _ hO ⟨u, hu⟩
  have hre : (deriv ζ v).re = 0 := by
    have hl := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt v hD).pow 2
    have hR := (ha.differentiable (by simp) _).hasDerivAt.comp v
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v hD)
    have := (hl.congr_of_eventuallyEq heq.symm).unique hR
    simpa [hζv, hder] using this
  obtain ⟨D, hDχ⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (r₁ : ℂ) := ⟨_, rfl⟩
  have hcomp : ∀ {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}, g t = r₁ → HasDerivAt g g' t →
      curveVelocity (χ ∘ g) t = D g' := fun {g g' t} ht hg => by
    refine (BP.curveVelocity_comp (ht ▸ hχ.mdifferentiableAt hr₁) hg).trans ?_
    rw [ht, hDχ]
    rfl
  have hvel : curveVelocity γ v = D (deriv ζ v) :=
    (BP.curveVelocity_congr hchi).trans (hcomp hζv hD)
  refine ⟨-(deriv ζ v).im, neg_ne_zero.2 fun h0 => hne ?_, ?_⟩
  · rw [hvel, show deriv ζ v = 0 from Complex.ext hre h0, map_zero]
  · set g : ℝ → ℂ := fun x => (r₁ : ℂ) - (-(deriv ζ v).im * x : ℝ) * Complex.I
    have hg : HasDerivAt g (deriv ζ v) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_mul (-(deriv ζ v).im)).ofReal_comp).mul_const
        Complex.I |>.const_sub (r₁ : ℂ)).congr_deriv ?_
      apply Complex.ext <;> simp [hre]
    exact hvel.trans (hcomp (g := g) (by simp [g]) hg).symm

end Band

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {K : Set (GluedSurface L H)}
  {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- Neck bands can be made positive without moving their cores. -/
theorem exists_positive_neckBands (h : IsNeckBands L H K G) :
    ∃ G', IsNeckBands L H K G' ∧ ∀ k, IsPositiveAt (G' k) 0 := by
  classical
  refine ⟨fun k => if IsPositiveAt (G k) 0 then G k else fun p => flipBand (G k) (p.1 + -π, p.2),
    ?_, fun k => ?_⟩
  · have hk := h.bands.isBand
    have hcore : ∀ k u, (if IsPositiveAt (G k) 0 then G k
        else fun p => flipBand (G k) (p.1 + -π, p.2)) (u, 0) = G k (u, 0) := fun k u => by
      split_ifs <;> simp [Isotopy.flipBand]
    refine ⟨isBandFamily_of_forall h.bands (fun k => ?_) fun k p hp => ?_, fun k => ?_,
      fun l => ?_, fun l u hu => ?_, fun l u hu => ?_⟩
    · split_ifs
      exacts [hk k, isBand_angle_add (hk k).flipBand _]
    · split_ifs
      exacts [⟨p, hp, rfl⟩, ⟨(p.1, -p.2), by simpa using hp, by simp [Isotopy.flipBand]⟩]
    · simpa only [hcore] using h.core k
    · simpa only [hcore] using h.crossing l
    · simpa only [hcore] using h.mem_leftPart l u hu
    · simpa only [hcore] using h.mem_rightPart l u hu
  · dsimp only
    split_ifs with hp
    · exact hp
    · exact (isPositiveAt_shift (h.bands.isBand k).flipBand _).2
        ((h.bands.isBand k).isPositive_flipBand.2 hp)

/-- All neck bands reflected about the angle `π / 2`, heights turned over. -/
theorem isNeckBands_reflect (h : IsNeckBands L H K G) :
    IsNeckBands L H K fun k p => reverseBand (G k) (p.1 + -π, p.2) := by
  have hcore : ∀ k u, reverseBand (G k) (u + -π, 0) = G k (π - u, 0) := fun k u => by
    simp [Isotopy.reverseBand]
    ring_nf
  refine ⟨isBandFamily_of_forall h.bands
    (fun k => isBand_angle_add (h.bands.isBand k).reverseBand _)
    fun k p hp => ⟨-(p.1 + -π, p.2), by simpa using hp, rfl⟩, fun k => ?_, fun l => ?_,
    fun l u hu => ?_, fun l u hu => ?_⟩
  · simp only [hcore]
    rw [← h.core k]
    exact (Equiv.subLeft π).surjective.range_comp fun u => G k (u, 0)
  · obtain ⟨q, hq, h0, hπ⟩ := h.crossing l
    refine ⟨W.reverse.partner q, by rw [W.reverse.matching_partner, hq], ?_, ?_⟩
    · simp only [hcore, sub_zero, hπ]
    · simp only [hcore, sub_self, h0, W.reverse.partner_partner]
  · simp only [hcore]
    exact h.mem_leftPart l _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · simp only [hcore]
    rw [← (h.bands.isBand (arcPlace L H l)).periodic]
    exact h.mem_rightPart l _ ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- The band of a circle may be turned. -/
theorem isNeckBands_turn (h : IsNeckBands L H K G) {s : Fin (L.genus + H.genus)}
    (hs : ∀ l, arcPlace L H l ≠ s) (c : ℝ) :
    IsNeckBands L H K (update G s fun p => G s (p.1 + c, p.2)) := by
  refine ⟨isBandFamily_of_forall h.bands (fun k => ?_) fun k p hp => ?_, fun k => ?_,
    fun l => ?_, fun l u hu => ?_, fun l u hu => ?_⟩
  · rcases eq_or_ne k s with rfl | hk
    · simpa using isBand_angle_add (h.bands.isBand k) c
    · simpa [hk] using h.bands.isBand k
  · rcases eq_or_ne k s with rfl | hk
    · exact ⟨(p.1 + c, p.2), hp, by simp⟩
    · exact ⟨p, hp, by simp [hk]⟩
  · rw [← h.core k]
    rcases eq_or_ne k s with rfl | hk
    · simpa [comp_def] using (Equiv.addRight c).surjective.range_comp fun u => G k (u, 0)
    · simp [hk]
  · simpa [update_of_ne (hs l)] using h.crossing l
  · simpa [update_of_ne (hs l)] using h.mem_leftPart l u hu
  · simpa [update_of_ne (hs l)] using h.mem_rightPart l u hu

/-- The point off the fixed side is on the right of the neck. -/
theorem mem_rightPart_of_notMem_fixedSide {x : GluedSurface L H} (hx : x ∉ fixedSide L H) :
    x ∈ rightPart L H := by
  obtain ⟨y, hy, rfl⟩ := not_not.1 hx
  refine mem_image_of_mem _ fun hy' => hy (subset_closure ?_)
  obtain ⟨z, hz, rfl⟩ := hy'
  exact H.endChart.map_target (mem_endChart_target H
    ((mem_closedBall_zero_iff.1 hz).trans_lt (by norm_num)))

/-- The core of an arc is on the right only between `π` and `2π`. -/
theorem exists_angle_of_mem_rightPart (h : IsNeckBands L H K G) {l : Fin (2 * 1)} {v : ℝ}
    (hv : G (arcPlace L H l) (v, 0) ∈ rightPart L H) :
    ∃ i : ℤ, v - i * (2 * π) ∈ Ioo π (2 * π) := by
  obtain ⟨q, -, h0, hπ⟩ := h.crossing l
  have hw := toIcoMod_mem_Ico Real.two_pi_pos 0 v
  rw [zero_add] at hw
  refine ⟨toIcoDiv Real.two_pi_pos 0 v, ?_⟩
  rw [show v - (toIcoDiv Real.two_pi_pos 0 v : ℝ) * (2 * π) = toIcoMod Real.two_pi_pos 0 v by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]]
  rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 v, zsmul_eq_mul,
    (h.bands.isBand _).periodic_int] at hv
  set w := toIcoMod Real.two_pi_pos 0 v
  refine ⟨lt_of_not_ge fun hle => ?_, hw.2⟩
  rcases hw.1.eq_or_lt with hw0 | hw0
  · rw [← hw0, h0] at hv
    exact (neckPoint_notMem_parts L H q).2 hv
  rcases hle.eq_or_lt with hwπ | hwπ
  · rw [hwπ, hπ] at hv
    exact (neckPoint_notMem_parts L H _).2 hv
  · exact disjoint_left.1 (disjoint_leftPart_rightPart L H) (h.mem_leftPart l w ⟨hw0, hwπ⟩) hv

/-- **The bands at the foot.** -/
theorem exists_foot {Q : Set (GluedSurface L H)} (hQ : IsClosed Q)
    (hQd : Disjoint Q (circleSet (lowerCircle L H))) {χ : ℂ → GluedSurface L H} {O : Set ℂ}
    (hχ : BP.IsDisc χ O) (hfix : Disjoint (χ '' O) (fixedSide L H)) {a : ℝ → ℝ} {r₁ : ℝ}
    (ha : ContDiff ℝ ∞ a) (hroot : a r₁ = 0) (hder : deriv a r₁ < 0) (hr₁ : (r₁ : ℂ) ∈ O)
    {s : Fin (L.genus + H.genus)}
    (hcurve : ∀ z ∈ O, χ z ∈ range (lowerCircle L H (lowerIndex L H s)) ↔ z.im ^ 2 = a z.re) :
    ∃ G, IsNeckBands L H Q G ∧ (∀ k, IsPositiveAt (G k) 0) ∧
      ∃ u₀ k : ℝ, u₀ ∈ Ioo π (2 * π) ∧ 0 < k ∧ G s (u₀, 0) = χ r₁ ∧
        curveVelocity (fun u => G s (u, 0)) u₀ =
          curveVelocity (fun x : ℝ => χ ((r₁ : ℂ) - (k * x : ℝ) * Complex.I)) 0 := by
  set e : ℝ → ℂ := fun k => curveVelocity (fun x : ℝ => χ ((r₁ : ℂ) - (k * x : ℝ) * Complex.I)) 0
  have he : ∀ k, e (-k) = -e k := fun k => by
    obtain ⟨D, hDχ⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) χ (r₁ : ℂ) := ⟨_, rfl⟩
    have hval : ∀ k' : ℝ, e k' = D (-((k' : ℂ) * Complex.I)) := fun k' => by
      set g : ℝ → ℂ := fun x => (r₁ : ℂ) - (k' * x : ℝ) * Complex.I
      have hg : HasDerivAt g (-((k' : ℂ) * Complex.I)) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).const_mul k').ofReal_comp).mul_const Complex.I |>.const_sub
          (r₁ : ℂ)).congr_deriv (by simp)
      have hg0 : g 0 = r₁ := by simp [g]
      refine (BP.curveVelocity_comp (hg0 ▸ hχ.mdifferentiableAt hr₁) hg).trans ?_
      rw [hg0, hDχ]
      rfl
    rw [hval, hval, ← map_neg]
    simp
  obtain ⟨G₀, hG₀⟩ := exists_isNeckBands L H hQ hQd
  obtain ⟨G₁, hG₁, hpos₁⟩ := exists_positive_neckBands hG₀
  -- a direction
  obtain ⟨G₂, v, k, hG₂, hpos₂, hk, hv, hspeed⟩ : ∃ G₂ v k, IsNeckBands L H Q G₂ ∧
      (∀ j, IsPositiveAt (G₂ j) 0) ∧ 0 < k ∧ G₂ s (v, 0) = χ r₁ ∧
        curveVelocity (fun u => G₂ s (u, 0)) v = e k := by
    obtain ⟨v, hv⟩ : χ r₁ ∈ range fun u => G₁ s (u, 0) := by
      rw [hG₁.core]
      exact (hcurve _ hr₁).2 (by simp [hroot])
    obtain ⟨κ, hκ, hspeed⟩ := exists_vertical_velocity (γ := fun u => G₁ s (u, 0)) hχ ha hder.ne
      hr₁ ((hG₁.bands.isBand s).contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff) hv
      (curveVelocity_core_ne_zero (hG₁.bands.isBand s) v) fun z hz hm =>
        (hcurve z hz).1 (hG₁.core s ▸ hm)
    rcases lt_or_gt_of_ne hκ with hκ' | hκ'
    swap
    · exact ⟨G₁, v, κ, hG₁, hpos₁, hκ', hv, hspeed⟩
    refine ⟨_, π - v, -κ, isNeckBands_reflect hG₁,
      fun j => (isPositiveAt_shift (hG₁.bands.isBand j).reverseBand _).2
        ((hG₁.bands.isBand j).isPositive_reverseBand.2 (hpos₁ j)), neg_pos.2 hκ', ?_, ?_⟩
    · simp [Isotopy.reverseBand, hv]
    · have hfun : (fun u => reverseBand (G₁ s) (u + -π, 0)) = fun u => G₁ s (π + -1 * u, 0) :=
        funext fun u => by simp [Isotopy.reverseBand]
      rw [show (fun u => (fun k (p : ℝ × ℝ) => reverseBand (G₁ k) (p.1 + -π, p.2)) s (u, 0)) =
          fun u => G₁ s (π + -1 * u, 0) from hfun,
        curveVelocity_core_affine (hG₁.bands.isBand s),
        show π + -1 * (π - v) = v by ring, hspeed, he]
      simp [e]
  -- the angle
  rcases hl : lowerIndex L H s with b | l
  · have hs : ∀ l, arcPlace L H l ≠ s := fun l h' => by
      rw [← h', arcPlace, Equiv.apply_symm_apply] at hl
      simp at hl
    refine ⟨_, isNeckBands_turn hG₂ hs (v - 3 * π / 2), fun j => ?_, 3 * π / 2, k,
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hk, by simp [hv], ?_⟩
    · rcases eq_or_ne j s with rfl | hj
      · simpa using (isPositiveAt_shift (hG₂.bands.isBand j) _).2 (hpos₂ j)
      · simpa [hj] using hpos₂ j
    · have hfun : (fun u => update G₂ s (fun p => G₂ s (p.1 + (v - 3 * π / 2), p.2)) s (u, 0)) =
          fun u => G₂ s (v - 3 * π / 2 + 1 * u, 0) := funext fun u => by simp [add_comm]
      rw [hfun, curveVelocity_core_affine (hG₂.bands.isBand s), one_smul,
        show v - 3 * π / 2 + 1 * (3 * π / 2) = v by ring]
      exact hspeed
  · obtain rfl : arcPlace L H l = s := by rw [arcPlace, ← hl, Equiv.symm_apply_apply]
    obtain ⟨i, hi⟩ := exists_angle_of_mem_rightPart hG₂ (v := v) (by
      rw [hv]
      exact mem_rightPart_of_notMem_fixedSide
        (disjoint_left.1 hfix (mem_image_of_mem χ hr₁)))
    set b := G₂ (arcPlace L H l)
    have hB : IsBand b := hG₂.bands.isBand _
    have hper : ∀ u, b (u + i * (2 * π), 0) = b (u, 0) := fun u => hB.periodic_int i u 0
    refine ⟨G₂, hG₂, hpos₂, v - i * (2 * π), k, hi, hk, ?_, ?_⟩
    · show b (v - i * (2 * π), 0) = χ r₁
      rw [← hper, sub_add_cancel]
      exact hv
    · have hfun : (fun u => b (u, 0)) = fun u => b ((i : ℝ) * (2 * π) + 1 * u, 0) := funext fun u =>
        by rw [one_mul, add_comm, hper]
      show curveVelocity (fun u => b (u, 0)) (v - i * (2 * π)) = e k
      rw [hfun, curveVelocity_core_affine hB, one_smul,
        show (i : ℝ) * (2 * π) + 1 * (v - i * (2 * π)) = v by ring]
      exact hspeed

end FloerTheory.BorderedUniqueness.Lower

end
