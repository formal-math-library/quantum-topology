import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Discs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateCrossing
import Canon.Lemmas.FloerAnalysis.SpinPairing.PeriodicJumps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.NullDomains

/-!
# The null domains are supported in the bands

A periodic domain of the triple of the lower circles, the meridian system and the middle family
without jump across the last middle circle is, off the circles, a value on the upper lens of each
band, the opposite value on the lower one, and zero elsewhere.  For it differs from the domain of
a class of the first top with suitable values by a domain without jump across the middle family.
In particular it vanishes if it is nonnegative at a point of every lens.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_periodicBoundary_of_loop`: the
  domain of a loop of discs.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_lensValues_of_null`: the values on
  the lenses.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.eq_zero_of_null_of_nonneg`: nonnegative
  null domains vanish. -/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S]

/-- **The domain of a loop of discs** of the last two families that vanishes at the basepoint is
periodic, without jump across the first family. -/
theorem exists_periodicBoundary_of_loop {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
    {θ : SymmetricProductSpace S d} (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ} {f : S → ℤ}
    (hf : IsDomain (range ∘ b) (range ∘ c) φ f) (hz : f z = 0) :
    ∃ jb jc : Fin d → ℤ, HasPeriodicBoundary a b c z f 0 jb jc := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hjb, hjc⟩ := exists_boundary_jumps hb hc hf
  choose jb hjb' using SpinPairing.exists_turns hb hs ht
  choose jc hjc' using SpinPairing.exists_turns hc hs' ht'
  exact ⟨jb, jc, hasPeriodicBoundary_of_isDomain hb hc hf hz
    (fun k u h => hjb' k u ▸ hjb k u h) fun k u h => hjc' k u ▸ hjc k u h⟩

omit [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- A function constant near a point of a curve does not jump there. -/
theorem hasJump_zero_of_eventually {c : Circle → S} {θ : ℝ} {g : S → ℤ} {C : ℤ} {P : S → Prop}
    (hP : ∀ᶠ r : ℝ in 𝓝[>] 0, P (sidePoint c θ r) ∧ P (sidePoint c θ (-r)))
    (hg : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), P y → g y = C) : HasJump g c θ 0 := by
  have h := (tendsto_sidePoint c θ).eventually hg
  filter_upwards [hP, nhdsWithin_le_nhds h,
    nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h)]
    with r hr h₁ h₂
  rw [h₁ hr.1, h₂ hr.2, sub_self]

variable {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ}
  {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The null domains of a frame are supported in the bands.**  Without jump across the last
middle circle a periodic domain is, off the circles, `n i` on the upper lens of the band `i`,
`-n i` on the lower one and zero elsewhere. -/
theorem exists_lensValues_of_null (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε16 : ε < 1 / 16) (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hab : (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.meridianSystem j)).det ≠ 0)
    {R : S → ℤ} {ja jb jc : Fin (t + 1) → ℤ}
    (hR : HasPeriodicBoundary F.lower F.meridianSystem (F.middleSystem hε hε') F.base R ja jb jc)
    (hl : jc (Fin.last t) = 0) :
    ∃ n : Fin t → ℤ, ∀ p ∈ offTriple F.lower F.meridianSystem (F.middleSystem hε hε'),
      (∀ i u y, |y| < 1 → F.band i (u, y) = p → R p =
        if 0 < y ∧ y < ε * Real.sin u then n i
        else if ε * Real.sin u < y ∧ y < 0 then -n i else 0) ∧
      ((∀ i (p' : ℝ × ℝ), |p'.2| < 1 → F.band i p' ≠ p) → R p = 0) := by
  classical
  have hT := isPointedTriple_frame hs hS hc
  have hA := hT.2.1.isCurveFamily
  have hB := hT.2.2.1.isCurveFamily
  have hC := hT.2.2.2.1.isCurveFamily
  set c := F.middleSystem hε hε' with hc_def
  set others := otherCircles c (circleSet F.lower ∪ circleSet F.meridianSystem) with hothers
  have hset : ∀ {g : Fin (t + 1) → Circle → S}, IsCurveFamily g → IsClosed (circleSet g) :=
    fun hg => isClosed_iUnion_of_finite fun j => (isCompact_range (hg.continuous j)).isClosed
  have hO : ∀ i, IsClosed (others i) := fun i => ((hset hA).union (hset hB)).union
    ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (hC.continuous j)).isClosed)
  -- every circle of the middle family has a point off the others
  have hfree : ∀ i, ∃ θ : ℝ, c i (Circle.exp θ) ∉ others i := fun i => by
    obtain ⟨s, hs', -⟩ := (hasFreeSides_of_isPointedTriple hT).2 i
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact ⟨θ, hs'⟩
  choose θ hθ using hfree
  have hoff : ∀ {i} {y : S}, y ∉ range (c i) → y ∉ others i →
      y ∈ offTriple F.lower F.meridianSystem c := fun {i y} hy ho h => by
    rcases h with h | h
    · exact ho (Or.inl h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i with rfl | hne
      exacts [hy hj, ho (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩))]
  -- near such a point in a band the domain is a class of the first top and a constant
  have key : ∀ i : Fin t, ∃ (n C : ℤ), ∀ (w : Fin t → ℤ) (f : S → ℤ), w i = n →
      (∀ i u y, |y| < 1 → f (F.band i (u, y)) = if 0 < y ∧ y < ε * Real.sin u then w i
        else if ε * Real.sin u < y ∧ y < 0 then -w i else 0) →
      ∀ᶠ y in 𝓝 (c i.castSucc (Circle.exp (θ i.castSucc))), y ∉ range (c i.castSucc) →
        R y - f y = C := by
    intro i
    set u := θ i.castSucc
    have hper : Periodic (fun s => F.band i (s, ε * Real.sin s)) (2 * π) := fun s => by
      simp only [Real.sin_add_two_pi]
      exact (F.isBand i).periodic _ _
    have hexp : ∀ v : ℝ, c i.castSucc (Circle.exp v) = F.band i (v, ε * Real.sin v) := fun v => by
      simp only [hc_def, middleSystem, Fin.snoc_castSucc, graphCircle]
      exact circleDescent_exp hper v
    have hsin : ε * Real.sin u ≠ 0 := fun h0 => hθ i.castSucc <| Or.inl <| Or.inr <|
      mem_iUnion.2 ⟨i.castSucc, Circle.exp u, by
        simp only [meridianSystem, Fin.snoc_castSucc, graphCircle]
        rw [hexp, h0]
        exact circleDescent_exp (γ := fun s => F.band i (s, 0))
          (fun s => (F.isBand i).periodic s 0) u⟩
    -- coordinates straightening the middle circle
    have hΦ : Continuous fun p : ℝ × ℝ => F.band i (p.1, ε * Real.sin p.1 + p.2) :=
      (F.isBand i).contMDiff.continuous.comp (by fun_prop)
    have hW : IsOpen {p : ℝ × ℝ | (|ε * Real.sin p.1 + p.2| < 1 ∧
        0 < ε * Real.sin p.1 * (ε * Real.sin u) ∧ |p.2| < |ε * Real.sin p.1|) ∧
        F.band i (p.1, ε * Real.sin p.1 + p.2) ∉ others i.castSucc} := by
      simp only [ofPred_and]
      exact ((isOpen_Iio.preimage (by fun_prop : Continuous fun p : ℝ × ℝ =>
          |ε * Real.sin p.1 + p.2|)).inter ((isOpen_Ioi.preimage (by fun_prop : Continuous
          fun p : ℝ × ℝ => ε * Real.sin p.1 * (ε * Real.sin u))).inter (isOpen_lt
          (by fun_prop : Continuous fun p : ℝ × ℝ => |p.2|)
          (by fun_prop : Continuous fun p : ℝ × ℝ => |ε * Real.sin p.1|)))).inter
        ((hO _).isOpen_compl.preimage hΦ)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW (u, 0) ⟨⟨by
        rw [add_zero, abs_mul, abs_of_pos hε]
        nlinarith [Real.abs_sin_le_one u, abs_nonneg (Real.sin u)],
      mul_self_pos.2 hsin, by simpa using abs_pos.2 hsin⟩,
      by simpa [← hexp u] using hθ i.castSucc⟩
    have hmid : ∀ v h : ℝ, |ε * Real.sin v + h| < 1 →
        F.band i (v, ε * Real.sin v + h) ∈ range (c i.castSucc) → h = 0 := by
      rintro v h hh ⟨s, hs'⟩
      obtain ⟨r, rfl⟩ := Circle.exp_surjective s
      rw [hexp] at hs'
      obtain ⟨h2, m, hm⟩ := (F.isBand i).injective (r, ε * Real.sin r) (v, ε * Real.sin v + h)
        (show |ε * Real.sin r| < 1 by
          rw [abs_mul, abs_of_pos hε]; nlinarith [Real.abs_sin_le_one r, abs_nonneg (Real.sin r)])
        hh hs'
      simp only at h2 hm
      rw [show r = v + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi] at h2
      linarith
    -- each side is in one region
    have hside : ∀ σ : ℝ, ∀ p ∈ Metric.ball ((u, 0) : ℝ × ℝ) δ, ∀ p' ∈ Metric.ball (u, 0) δ,
        0 < σ * p.2 → 0 < σ * p'.2 →
        R (F.band i (p.1, ε * Real.sin p.1 + p.2)) =
          R (F.band i (p'.1, ε * Real.sin p'.1 + p'.2)) := by
      intro σ p hp p' hp' hσ hσ'
      set U := Metric.ball ((u, 0) : ℝ × ℝ) δ ∩ {p | 0 < σ * p.2}
      have hU : IsPreconnected ((fun p : ℝ × ℝ => F.band i (p.1, ε * Real.sin p.1 + p.2)) '' U) :=
        ((convex_ball _ _).inter (convex_halfSpace_gt
          (σ • LinearMap.snd ℝ ℝ ℝ).isLinear 0)).isPreconnected.image _ hΦ.continuousOn
      refine (hR.1 _ (hoff ?_ (hball hp).2) _ (hU.subset_connectedComponentIn ⟨p, ⟨hp, hσ⟩, rfl⟩
        ?_ ⟨p', ⟨hp', hσ'⟩, rfl⟩)).symm
      · exact fun h => by simp [hmid _ _ (hball hp).1.1 h] at hσ
      · rintro _ ⟨r, ⟨hr, hr'⟩, rfl⟩
        exact hoff (fun h => by simp [hmid _ _ (hball hr).1.1 h] at hr') (hball hr).2
    set A := R (F.band i (u, ε * Real.sin u + δ / 2))
    set B := R (F.band i (u, ε * Real.sin u + -(δ / 2)))
    have hu : ∀ σ : ℝ, |σ| < δ → ((u, σ) : ℝ × ℝ) ∈ Metric.ball (u, (0 : ℝ)) δ := fun σ hσ => by
      simpa [Prod.dist_eq, Real.dist_eq] using hσ
    refine ⟨B - A, if 0 < ε * Real.sin u then A else B, fun w f hw hf => ?_⟩
    have hN : F.band i '' {p | |p.2| < 1 ∧
        (p.1, p.2 - ε * Real.sin p.1) ∈ Metric.ball ((u, 0) : ℝ × ℝ) δ} ∈
        𝓝 (c i.castSucc (Circle.exp u)) := by
      refine (isOpen_image_band (F.isBand i) (isOpen_strip.inter
        (Metric.isOpen_ball.preimage (by fun_prop))) fun p hp => hp.1).mem_nhds ?_
      rw [hexp]
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ofPred_eq, abs_mul, abs_of_pos hε]
        nlinarith [Real.abs_sin_le_one u, abs_nonneg (Real.sin u)]
      · simpa using hu 0 (by simpa using hδ)
    filter_upwards [hN] with y hy hyc
    obtain ⟨⟨v, r⟩, ⟨hr, hvr⟩, rfl⟩ := hy
    obtain ⟨h, rfl⟩ : ∃ h, r = ε * Real.sin v + h := ⟨r - ε * Real.sin v, by ring⟩
    simp only [add_sub_cancel_left] at hr hvr
    obtain ⟨⟨-, hs1, hs2⟩, -⟩ := hball hvr
    simp only at hs1 hs2
    rw [hf i _ _ hr, hw]
    rcases lt_trichotomy h 0 with hh | rfl | hh
    · have e : R (F.band i (v, ε * Real.sin v + h)) = B :=
        hside (-1) _ hvr _ (hu _ (by rw [abs_neg, abs_of_pos (half_pos hδ)]; linarith))
          (by simpa using hh) (by simpa using hδ)
      rw [e]
      rcases lt_or_gt_of_ne hsin with h0 | h0
      · have hv : ε * Real.sin v < 0 := by nlinarith
        rw [if_neg (fun h1 => by linarith [h1.1]), if_neg (fun h1 => by linarith [h1.1]),
          if_neg h0.not_gt, sub_zero]
      · have hv : 0 < ε * Real.sin v := by nlinarith
        rw [abs_of_neg hh, abs_of_pos hv] at hs2
        rw [if_pos ⟨by linarith, by linarith⟩, if_pos h0]
        ring
    · exact absurd ⟨Circle.exp v, by rw [hexp, add_zero]⟩ hyc
    · have e : R (F.band i (v, ε * Real.sin v + h)) = A :=
        hside 1 _ hvr _ (hu _ (by rw [abs_of_pos (half_pos hδ)]; linarith))
          (by simpa using hh) (by simpa using hδ)
      rw [e]
      rcases lt_or_gt_of_ne hsin with h0 | h0
      · have hv : ε * Real.sin v < 0 := by nlinarith
        rw [abs_of_pos hh, abs_of_neg hv] at hs2
        rw [if_neg (fun h1 => by linarith [h1.1]), if_pos ⟨by linarith, by linarith⟩,
          if_neg h0.not_gt]
        ring
      · have hv : 0 < ε * Real.sin v := by nlinarith
        rw [if_neg (fun h1 => by linarith [h1.2]), if_neg (fun h1 => by linarith [h1.2]),
          if_pos h0, sub_zero]
  choose n C hn using key
  obtain ⟨φ, f, hdom, -, hz, hband, hout⟩ :=
    hs.exists_periodicClass_topFirst hε16 hεr hS hc n
  obtain ⟨fb, fc, hf⟩ := exists_periodicBoundary_of_loop (a := F.lower) hB hC hdom hz
  -- no jump across the last circle
  have hlast : fc (Fin.last t) = 0 := by
    refine (Translates.hasJump_of_hasCircleJump (hf.2.2.2.2 _) (hθ _)).unique
      (hasJump_zero_of_eventually (P := fun _ => True) (C := 0) (Eventually.of_forall fun _ =>
        ⟨trivial, trivial⟩) ?_)
    set x := c (Fin.last t) (Circle.exp (θ (Fin.last t))) with hx
    have hK : IsClosed (⋃ i, F.band i '' (Icc 0 (2 * π) ×ˢ Icc (-ε) ε)) :=
      isClosed_iUnion_of_finite fun i => ((isCompact_Icc.prod isCompact_Icc).image
        (F.isBand i).contMDiff.continuous).isClosed
    have hxK : x ∉ ⋃ i, F.band i '' (Icc 0 (2 * π) ×ˢ Icc (-ε) ε) := by
      simp only [mem_iUnion, not_exists]
      rintro i ⟨p, ⟨-, hp⟩, e⟩
      rw [hx] at e
      simp only [hc_def, middleSystem, Fin.snoc_last, graphCircle, circleDescent] at e
      exact F.band_ne_torus i p
        (abs_lt.2 ⟨by linarith [hp.1, hs.lt_half], by linarith [hp.2, hs.lt_half]⟩) _
        (diagonalHeight_mem_cross (by norm_num) (by norm_num) hε hε' (by norm_num) (by norm_num)
          hs.le_radius _) e
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy _
    by_cases hyb : ∃ i, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band i p = y
    · obtain ⟨i, ⟨v, r⟩, hr, rfl⟩ := hyb
      have hr' : ε < |r| := by
        by_contra! h
        refine hy (mem_iUnion.2 ⟨i, (toIcoMod Real.two_pi_pos 0 v, r), ⟨?_, abs_le.1 h⟩, ?_⟩)
        · have := toIcoMod_mem_Ico Real.two_pi_pos 0 v
          rw [zero_add] at this
          exact Ico_subset_Icc_self this
        · have e := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 v
          rw [zsmul_eq_mul] at e
          conv_rhs => rw [← e]
          exact ((F.isBand i).periodic_int _ _ _).symm
      rw [hband i v r hr]
      have h1 : |ε * Real.sin v| ≤ ε := by
        rw [abs_mul, abs_of_pos hε]
        nlinarith [Real.abs_sin_le_one v]
      rw [if_neg fun h => by rw [abs_of_pos h.1] at hr'; linarith [(abs_le.1 h1).2, h.2],
        if_neg fun h => by rw [abs_of_neg h.2] at hr'; linarith [(abs_le.1 h1).1, h.1]]
    · simp only [not_exists, not_and] at hyb
      exact hout y hyb
  -- none across the middle circles of the bands
  have hcast : ∀ i : Fin t, jc i.castSucc - fc i.castSucc = 0 := fun i => by
    have h := ((Translates.hasJump_of_hasCircleJump (hR.2.2.2.2 _) (hθ i.castSucc)).sub
      (Translates.hasJump_of_hasCircleJump (hf.2.2.2.2 _) (hθ i.castSucc)))
    refine h.unique (hasJump_zero_of_eventually (P := fun y => y ∉ range (c i.castSucc))
      (C := C i) ?_ (hn i n f rfl hband))
    filter_upwards [eventually_sidePoint_notMem (hC.injective _) (hC.contMDiff _)
      (hC.velocity_ne_zero _) (hO i.castSucc) (hθ i.castSucc)] with r hr
    exact ⟨fun h => hr.1 (Or.inl h), fun h => hr.2 (Or.inl h)⟩
  have hg := hR.combination 1 (-1) hf
  rw [show (1 : ℤ) • jc + (-1 : ℤ) • fc = 0 from funext fun j => by
    induction j using Fin.lastCases with
    | last => simp [hl, hlast]
    | cast i => simpa [← sub_eq_add_neg] using hcast i] at hg
  have he : ∀ p ∈ offTriple F.lower F.meridianSystem c, R p = f p := fun p hp => by
    have h := eqOn_zero_of_boundary_third hT hab hg p hp
    exact sub_eq_zero.1 (by simpa [← sub_eq_add_neg] using h)
  refine ⟨n, fun p hp => ⟨fun i u y hy e => ?_, fun h => (he p hp).trans (hout p h)⟩⟩
  subst e
  rw [he _ hp, hband i u y hy]

/-- **Nonnegative null domains vanish**: it is enough to have a point off the circles on each
lens at which the domain is nonnegative. -/
theorem eq_zero_of_null_of_nonneg (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (hε16 : ε < 1 / 16) (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hab : (Matrix.of fun i j => algebraicIntersection (F.lower i) (F.meridianSystem j)).det ≠ 0)
    {R : S → ℤ} {ja jb jc : Fin (t + 1) → ℤ}
    (hR : HasPeriodicBoundary F.lower F.meridianSystem (F.middleSystem hε hε') F.base R ja jb jc)
    (hl : jc (Fin.last t) = 0)
    (hupper : ∀ i, ∃ u y, 0 < y ∧ y < ε * Real.sin u ∧
      F.band i (u, y) ∈ offTriple F.lower F.meridianSystem (F.middleSystem hε hε') ∧
      0 ≤ R (F.band i (u, y)))
    (hlower : ∀ i, ∃ u y, ε * Real.sin u < y ∧ y < 0 ∧
      F.band i (u, y) ∈ offTriple F.lower F.meridianSystem (F.middleSystem hε hε') ∧
      0 ≤ R (F.band i (u, y))) :
    ∀ p ∈ offTriple F.lower F.meridianSystem (F.middleSystem hε hε'), R p = 0 := by
  obtain ⟨n, hn⟩ := exists_lensValues_of_null hs hε16 hεr hS hc hab hR hl
  have hsmall : ∀ v, |ε * Real.sin v| < 1 := fun v => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [Real.abs_sin_le_one v, abs_nonneg (Real.sin v)]
  have hn0 : ∀ i, n i = 0 := fun i => by
    obtain ⟨u, y, h1, h2, hp, h⟩ := hupper i
    obtain ⟨u', y', h1', h2', hp', h'⟩ := hlower i
    rw [(hn _ hp).1 i u y (abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 (hsmall u)).2]⟩) rfl,
      if_pos ⟨h1, h2⟩] at h
    rw [(hn _ hp').1 i u' y' (abs_lt.2 ⟨by linarith [(abs_lt.1 (hsmall u')).1], by linarith⟩) rfl,
      if_neg fun h0 => by linarith [h0.1], if_pos ⟨h1', h2'⟩] at h'
    linarith
  intro p hp
  by_cases h : ∃ i, ∃ q : ℝ × ℝ, |q.2| < 1 ∧ F.band i q = p
  · obtain ⟨i, ⟨u, y⟩, hy, e⟩ := h
    rw [(hn p hp).1 i u y hy e, hn0]
    split_ifs <;> simp
  · simp only [not_exists, not_and] at h
    exact (hn p hp).2 h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
