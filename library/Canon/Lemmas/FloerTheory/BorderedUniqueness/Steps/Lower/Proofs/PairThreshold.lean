/-
Lemmas only: only numbered pairs of the halves of a slide reach numbered pairs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Numbering
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Threshold
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.WaveNumbering

/-!
# Thresholds at numbered pairs

The middle generators numbered by pairs meet the windows of their left generators, so triangles of
the halves that end over numbered pairs start over numbered pairs and vanish outside band cores.
Back to the lower circles the pairs of both ends occupy the same arc: otherwise the jumps across
the wave next to the two crossings of the arc with the middle of the neck, between which is one
vertex, would both be zero.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.mem_points_pieceGlue`: the points of a pair of tuples.
* `FloerTheory.BorderedUniqueness.Lower.exists_eventually_side_eq`: equal sides at both ends.
* `FloerTheory.BorderedUniqueness.Lower.eventually_pairThreshold`: the threshold of the pairs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve wave)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_upper)
open FloerTheory.BorderedPairing (mem_crossings_iff)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The points of a pair of tuples are those of both. -/
theorem mem_points_pieceGlue {R : SymmetricProductSpace (GluedSurface L H) H.genus}
    {Lt : SymmetricProductSpace (GluedSurface L H) L.genus} {a : GluedSurface L H} :
    a ∈ points (pieceGlue R Lt) ↔ a ∈ points R ∨ a ∈ points Lt := by
  refine (iff_of_eq (congrArg (a ∈ ·) (points_castTuple _ _))).trans ?_
  rw [points_gluePair, Multiset.mem_add]
  simp

/-- A set that follows the points of a pair meets the windows of its left generator. -/
private theorem windows_iff {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
      ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (U p) → p' = p)
    {Un : GluedSurface L H → Set (GluedSurface L H)}
    (hUn : ∀ c a, a ∈ Un c → ∀ p ∈ L.alphaSet ∩ L.betaSet, a ∈ U p ↔ c ∈ U p)
    {x : L.Generator} {y : H.Generator} {P : Set (GluedSurface L H)}
    (h1 : ∀ a ∈ P, ∃ c ∈ left L H '' x.1 ∪ right L H '' y.1, a ∈ Un c)
    (h2 : ∀ c ∈ left L H '' x.1, ∃ a ∈ P, a ∈ Un c) {p : L.Surface}
    (hp : p ∈ L.alphaSet ∩ L.betaSet) : (∃ a ∈ P, a ∈ U p) ↔ p ∈ x.1 := by
  refine ⟨fun ⟨a, ha, haU⟩ => ?_, fun hpx => ?_⟩
  · obtain ⟨c, hc, hac⟩ := h1 a ha
    have hcU := (hUn c a hac p hp).1 haU
    rcases hc with ⟨p', hp', rfl⟩ | ⟨b, hb, rfl⟩
    · exact (hU p hp).2.2.2 p' (mem_crossings_iff.1 (generator_subset L x hp'))
        (subset_closure hcU) ▸ hp'
    · exact absurd ((disjoint_leftPart_rightPart L H).le_bot
        ⟨image_mono (compl_subset_compl.2 (image_mono (closedBall_subset_ball (by norm_num))))
          ((hU p hp).2.2.1 hcU),
          b, notMem_disc H (crossings_notMem H (generator_subset H y hb))
            (closedBall_subset_ball (by norm_num)), rfl⟩) id
  · obtain ⟨a, ha, hac⟩ := h2 _ ⟨p, hpx, rfl⟩
    exact ⟨a, ha, (hUn _ a hac p hp).2 (hU p hp).2.1⟩

/-- The points of a tuple of the torus of a family are on it. -/
private theorem mem_circleSet_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} {z : SymmetricProductSpace S d} (hz : z ∈ torus (range ∘ c))
    {q : S} (hq : q ∈ points z) : q ∈ circleSet c := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
  exact mem_iUnion.2 ⟨k, ht k⟩

/-- The floor of an angle in turns. -/
private theorem floor_div_two_pi {v : ℝ} {m : ℤ} (h1 : m * (2 * π) ≤ v)
    (h2 : v < (m + 1) * (2 * π)) : ⌊v / (2 * π)⌋ = m :=
  Int.floor_eq_iff.2 ⟨(le_div_iff₀ Real.two_pi_pos).2 h1, (div_lt_iff₀ Real.two_pi_pos).2 h2⟩

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- **Equal sides.**  A triangle back to the lower circles that vanishes outside narrow band cores
of an arc starts at a tuple with the point on the wave of that arc on the right. -/
theorem exists_eventually_side_eq (hG : IsNeckBands L H Q G)
    (hpos : ∀ k, Isotopy.IsPositiveAt (G k) 0) :
    ∃ r > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (i l : Fin 2)
      (x z : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)
      (f : GluedSurface L H → ℤ),
      HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
        (bandCurve G (τ, 0)) (gluedBased L H).upper
        (SymmetricProductSpace.mk fun k => G k (0, 0)) x z f →
      (∀ q ∉ leftBandCore L H G i r r ∪ rightBandCore L H G i r r,
        q ∉ circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
          circleSet (gluedBased L H).upper → f q = 0) →
      (∀ a ∈ points x, a ∈ range (bandCurve G (τ, 0) (arcPlace L H l)) → a ∈ rightCore L H) →
      l = i := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  obtain ⟨r₁, hr₁, hd₁⟩ := hG.exists_disjoint_bandCores 0
  obtain ⟨r₂, hr₂, hd₂⟩ := hG.exists_disjoint_bandCores 1
  set r₀ := min (min r₁ r₂) (1 / 2) with hr₀def
  have hr₀ : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 / 2 := min_le_right _ _
  have hdisj : ∀ l : Fin 2,
      Disjoint (rightBandCore L H G l r₀ r₀) (leftBandCore L H G l r₀ r₀) := fun l => by
    fin_cases l
    · exact hd₁ _ _ ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_left _ _))
    · exact hd₂ _ _ ((min_le_left _ _).trans (min_le_right _ _))
        ((min_le_left _ _).trans (min_le_right _ _))
  have hB := hG.bands.isBandSystem
  -- the two ends of the halves are off the cores
  have hnR : ∀ (l : Fin 2) t u, t ∈ Icc (-r₀) (π + r₀) → |u| ≤ r₀ →
      G (arcPlace L H l) (t, u) ∉ rightCore L H := fun l t u ht hu h =>
    disjoint_left.1 (hdisj (Fin.rev l)) (.inl h)
      (.inr ⟨(t, u), ⟨ht, abs_le.1 hu⟩, by rw [Fin.rev_rev]⟩)
  have hnR' : ∀ (l : Fin 2) t u, t ∈ Icc (2 * π - r₀) (2 * π) → |u| ≤ r₀ →
      G (arcPlace L H l) (t, u) ∉ rightCore L H := fun l t u ht hu => by
    rw [← show G (arcPlace L H l) (t - 2 * π, u) = G (arcPlace L H l) (t, u) from
      (hB.periodic (arcPlace L H l) u).sub_eq t]
    exact hnR l _ u ⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩ hu
  have hnL : ∀ (l : Fin 2) t u, t ∈ Icc (π - r₀) (2 * π + r₀) → |u| ≤ r₀ →
      G (arcPlace L H l) (t, u) ∉ leftCore L H := fun l t u ht hu h =>
    disjoint_left.1 (hdisj l) (.inr ⟨(t, u), ⟨ht, abs_le.1 hu⟩, rfl⟩) (.inl h)
  have hup : circleSet (gluedBased L H).upper ⊆ leftCore L H ∪ rightCore L H := by
    have hP := isSplitPiece_cappedBased L H 0
    refine (circleSet_comp (upperCircle L H) (upperIndex L H)).le.trans
      (iUnion_subset fun a => ?_)
    rcases a with a | a
    · exact ((congrArg range (upper_pieceUpper L H (.inl a))).symm.trans_subset
        (hP.upper_left a)).trans (interior_subset.trans subset_union_left)
    · exact (hP.upper_subset a).trans (interior_subset.trans subset_union_right)
  refine ⟨r₀ / 2, half_pos hr₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r₀ / 4 by positivity)]
    with τ hτ i l x z f hf hzero hxR
  by_contra hli
  obtain rfl : l = Fin.rev i := by
    revert hli
    fin_cases l <;> fin_cases i <;> simp
  set k := arcPlace L H (Fin.rev i)
  have hτ0 : 0 < τ := hτ.1
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by
    simp only [abs_of_pos hτ0, abs_zero, add_zero]
    linarith [hτ.2]
  have hMf := hG.bands.isCurveFamily_bandCurve hv
  have hw : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ0]
    exact mul_le_of_le_one_right hτ0.le (Real.abs_sin_le_one t)
  have hMt : ∀ k' t, bandCurve G (τ, 0) k' (Circle.exp t) = G k' (t, τ * Real.sin t) :=
    fun k' t => by simp [hG.bands.bandCurve_exp hv, wave]
  set C := circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
    circleSet (gluedBased L H).upper with hCdef
  have hcl : ∀ {d : ℕ} {e : Fin d → Circle → GluedSurface L H}, CurveFamily.IsCurveFamily e →
      IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun l => (isCompact_range (he.continuous l)).isClosed
  have hC : IsClosed C := ((hcl (gluedBased L H).isCurveFamily_lower).union (hcl hMf)).union
    (hcl (gluedBased L H).isCurveFamily_upper)
  have hlow : ∀ t u, |u| < 1 → u ≠ 0 → G k (t, u) ∉ circleSet (gluedBased L H).lower := by
    intro t u hu hu0 h
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    obtain ⟨s', hs'⟩ := (hG.core k').superset hk'
    exact hu0 (hB.eq_of_apply_eq k' k (s', 0) (t, u) ⟨mem_univ _, by norm_num⟩
      ⟨mem_univ _, abs_lt.1 hu⟩ hs').2.1.symm
  -- no jump across the wave next to the two ends of the right half
  have hjump : ∀ t, (t = π + r₀ ∨ t = 2 * π - r₀) → ∀ n,
      HasJump f (bandCurve G (τ, 0) k) t n → n = 0 := by
    intro t ht n hn
    have htI : t ∈ Icc (π + r₀) (2 * π - r₀) := by
      have := Real.pi_gt_three
      rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hsin : Real.sin t < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < t - π by linarith [htI.1])
        (show t - π < π by linarith [htI.2])
      rw [Real.sin_sub_pi] at this
      linarith
    set w := τ * Real.sin t with hwdef
    have hw0 : w < 0 := mul_neg_of_pos_of_neg hτ0 hsin
    have hwτ := abs_le.1 (hw t)
    have hN : ∀ u, |u| ≤ r₀ → G k (t, u) ∉ leftCore L H ∪ rightCore L H := by
      rintro u hu (h | h)
      · exact hnL _ t u ⟨by linarith [htI.1], by linarith [htI.2]⟩ hu h
      · rcases ht with rfl | rfl
        · exact hnR _ _ u ⟨by linarith [Real.pi_pos], le_rfl⟩ hu h
        · exact hnR' _ _ u ⟨le_rfl, by linarith⟩ hu h
    have hcores : ∀ u, |u| ≤ r₀ →
        G k (t, u) ∉ leftBandCore L H G i (r₀ / 2) (r₀ / 2) ∪
          rightBandCore L H G i (r₀ / 2) (r₀ / 2) := by
      rintro u hu ((h | ⟨⟨s, u'⟩, ⟨hs, hu'⟩, he⟩) | (h | ⟨⟨s, u'⟩, ⟨-, hu'⟩, he⟩))
      · exact hN u hu (.inl h)
      · obtain ⟨-, -, m, hm⟩ := hB.eq_of_apply_eq k k (s, u') (t, u)
          ⟨mem_univ _, by linarith [hu'.1], by linarith [hu'.2]⟩
          ⟨mem_univ _, abs_lt.1 (hu.trans_lt (by linarith))⟩ he
        simp only at hm
        have h1 : (-1 : ℝ) < m := by
          by_contra hm1
          nlinarith [hs.1, htI.2, Real.two_pi_pos]
        have h2 : (m : ℝ) < 0 := by
          by_contra hm2
          nlinarith [hs.2, htI.1, Real.two_pi_pos]
        have h1' : -1 < m := by exact_mod_cast h1
        have h2' : m < 0 := by exact_mod_cast h2
        omega
      · exact hN u hu (.inr h)
      · obtain ⟨hk, -⟩ := hB.eq_of_apply_eq _ k (s, u') (t, u)
          ⟨mem_univ _, by linarith [hu'.1], by linarith [hu'.2]⟩
          ⟨mem_univ _, abs_lt.1 (hu.trans_lt (by linarith))⟩ he
        exact hli (arcPlace_injective L H hk).symm
    have hoff : ∀ v ∈ Icc (-(-w / 2)) (-w / 2), v ≠ 0 → G k (t, w + v) ∉ C := by
      intro v hv' hv0
      have hu : |w + v| ≤ r₀ := by
        rw [abs_le]
        constructor <;> linarith [hv'.1, hv'.2, hτ.2]
      rintro ((h | h) | h)
      · exact hlow t _ (hu.trans_lt (by linarith)) (by linarith [hv'.2]) h
      · obtain ⟨k', hk'⟩ := mem_iUnion.1 h
        obtain ⟨σ, hσ⟩ := hk'
        obtain ⟨s', rfl⟩ := Circle.exp_surjective σ
        replace hσ := (hMt k' s').symm.trans hσ
        obtain ⟨-, he, m, hm⟩ := hB.eq_of_apply_eq k' k (s', τ * Real.sin s') (t, w + v)
          ⟨mem_univ _, abs_lt.1 ((hw s').trans_lt (by linarith [hτ.2]))⟩
          ⟨mem_univ _, abs_lt.1 (hu.trans_lt (by linarith))⟩ hσ
        simp only at hm he
        refine hv0 ?_
        rw [show s' = t + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi] at he
        linarith
      · exact hN _ hu (hup h)
    have hwC : bandCurve G (τ, 0) k (Circle.exp t) ∉
        circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper ∪
          ⋃ k', ⋃ _ : k' ≠ k, range (bandCurve G (τ, 0) k') := by
      rintro ((h | h) | h)
      · exact hlow t w ((hw t).trans_lt (by linarith [hτ.2])) hw0.ne (hMt k t ▸ h)
      · exact hN w ((hw t).trans (by linarith [hτ.2])) (hMt k t ▸ hup h)
      · obtain ⟨k', hk', hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hMf.disjoint hk') hm (mem_range_self _)
    have hloc : ∀ᶠ q in 𝓝 (bandCurve G (τ, 0) k (Circle.exp t)),
        q ∈ C → q ∈ range (bandCurve G (τ, 0) k) := by
      filter_upwards [(((hcl (gluedBased L H).isCurveFamily_lower).union
        (hcl (gluedBased L H).isCurveFamily_upper)).union (isClosed_iUnion_of_finite fun k' =>
          isClosed_iUnion_of_finite fun _ =>
            (isCompact_range (hMf.continuous k')).isClosed)).isOpen_compl.mem_nhds hwC]
        with q hq hqC
      rcases hqC with (h | h) | h
      · exact absurd (.inl (.inl h)) hq
      · obtain ⟨k', hk'⟩ := mem_iUnion.1 h
        by_cases hkl : k' = k
        · exact (congrArg (fun k => range (bandCurve G (τ, 0) k)) hkl).subset hk'
        · exact absurd (.inr (mem_iUnion₂.2 ⟨k', hkl, hk'⟩)) hq
      · exact absurd (.inl (.inr h)) hq
    have hconst : ∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u :=
      (congrArg (fun C => ∀ u ∈ C, ∀ u' ∈ connectedComponentIn C u, f u' = f u)
        (show (univ \ (circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)))) \
            circleSet (gluedBased L H).upper = Cᶜ by
          rw [Set.sdiff_sdiff, ← compl_eq_univ_sdiff])).mp hf.const
    have h := sub_eq_of_band_column (hG.bands.isBand k) (hpos k) hC hconst (hMf.injective _)
      (hMf.contMDiff _) (hMf.velocity_ne_zero _) (h := fun t => τ * Real.sin t)
      ((Real.hasDerivAt_sin t).const_mul τ) (Eventually.of_forall (hMt k))
      ((hw t).trans_lt (by linarith [hτ.2])) hn hloc (r := -w / 2) (by linarith) hoff
    rw [hzero _ (hcores _ ?_) (hoff _ ⟨by linarith, le_rfl⟩ (by linarith)),
      hzero _ (hcores _ ?_) ?_, sub_zero] at h
    · exact h.symm
    · rw [abs_le]
      constructor <;> linarith [hτ.2]
    · rw [sub_eq_add_neg]
      exact hoff _ ⟨le_rfl, by linarith⟩ (by linarith)
    · rw [abs_le]
      constructor <;> linarith [hτ.2]
  -- the vertex on the wave is between them
  obtain ⟨sx, sθ, hsx, hsθ, hedge⟩ := hf.upper
  have hθ : Circle.exp (sθ k) = Circle.exp 0 := by
    have h : bandCurve G (τ, 0) k (Circle.exp (sθ k)) ∈
        points (SymmetricProductSpace.mk fun k => G k (0, 0)) :=
      hsθ ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := SymmetricProductSpace.mem_points_mk.1 h
    have h0 : bandCurve G (τ, 0) k' (Circle.exp 0) = G k' (0, 0) :=
      (hMt k' 0).trans (by simp)
    by_cases hkk : k' = k
    · subst hkk
      exact hMf.injective _ (hk'.symm.trans h0.symm)
    · exact absurd (mem_range_self _) (disjoint_left.1 (hMf.disjoint hkk)
        ⟨_, h0.trans hk'⟩)
  obtain ⟨m', hm'⟩ := Circle.exp_eq_exp.1 hθ
  obtain ⟨a, ha, haeq⟩ : ∃ a ∈ Ico 0 (2 * π), Circle.exp (sx k) = Circle.exp a := by
    obtain ⟨a, ha, he⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (sx k)
    exact ⟨a, ha, he⟩
  have haR : G k (a, τ * Real.sin a) ∈ rightCore L H := by
    rw [← hMt, ← haeq]
    exact hxR _ (hsx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩) (mem_range_self _)
  have hu : |τ * Real.sin a| ≤ r₀ := (hw a).trans (by linarith [hτ.2])
  have ha1 : π + r₀ < a := not_le.1 fun h => hnR _ a _ ⟨by linarith [ha.1], h⟩ hu haR
  have ha2 : a < 2 * π - r₀ := not_le.1 fun h => hnR' _ a _ ⟨h, ha.2.le⟩ hu haR
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 haeq
  have hπ3 := Real.pi_gt_three
  have key : ∀ t, (t = π + r₀ ∨ t = 2 * π - r₀) → crossCount t (sx k) (sθ k) = 0 := fun t ht =>
    hjump t ht _ (hedge k t fun hC => by
      have htI : t ∈ Icc (π + r₀) (2 * π - r₀) := by
        rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      have hsin : Real.sin t < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (show 0 < t - π by linarith [htI.1])
          (show t - π < π by linarith [htI.2])
        rw [Real.sin_sub_pi] at this
        linarith
      have hu' : |τ * Real.sin t| ≤ r₀ := (hw t).trans (by linarith [hτ.2])
      have hC' : G k (t, τ * Real.sin t) ∈
          circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper :=
        (congrArg (· ∈ _) (hMt k t)).mp hC
      rcases hC' with h | h
      · exact hlow t _ (hu'.trans_lt (by linarith)) (mul_neg_of_pos_of_neg hτ0 hsin).ne h
      · rcases hup h with h | h
        · exact hnL _ t _ ⟨by linarith [htI.1], by linarith [htI.2]⟩ hu' h
        · rcases ht with rfl | rfl
          · exact hnR _ _ _ ⟨by linarith [Real.pi_pos], le_rfl⟩ hu' h
          · exact hnR' _ _ _ ⟨le_rfl, by linarith⟩ hu' h)
  have k₁ := key _ (.inl rfl)
  have k₂ := key _ (.inr rfl)
  simp only [crossCount, hm, hm', zero_add] at k₁ k₂
  rw [floor_div_two_pi (m := m' - 1) (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi (m := m) (by linarith) (by linarith)] at k₁
  rw [floor_div_two_pi (m := m' - 1) (by push_cast; linarith) (by push_cast; linarith),
    floor_div_two_pi (m := m - 1) (by push_cast; linarith) (by push_cast; linarith)] at k₂
  omega

variable {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **The thresholds of numbered pairs.**  Only numbered pairs of either half reach numbered
pairs, by triangles in the band cores. -/
theorem eventually_pairThreshold (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 < κ) {ι : Type} {eL : ι → L.Generator} (hsh : IsShielded L eL) :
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
        ∀ (x : h₁.source.Generator)
          (q : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2})
          (f : GluedSurface L H → ℤ),
          HS.IsTriangleDomain (S := (gluedBased L H).Surface) (bandCurve G (τ, 0))
            (slidLower A hx) (gluedBased L H).upper
            (SymmetricProductSpace.mk fun k => G k (π, 0)) x.1 (e₁ q).1 f →
          (∀ a ∉ circleSet (bandCurve G (τ, 0)) ∪ circleSet (slidLower A hx) ∪
            circleSet (gluedBased L H).upper, 0 ≤ f a) →
          f (gluedBasepoint L H) = 0 →
          x ∈ range e₀ ∧ ∀ p, x = e₀ p →
            ∀ a ∉ leftBandCore L H G (r₀ p.1.2).1 ρ κ ∪ rightBandCore L H G (r₀ p.1.2).1 ρ κ,
            a ∉ circleSet (bandCurve G (τ, 0)) ∪ circleSet (slidLower A hx) ∪
              circleSet (gluedBased L H).upper → f a = 0) ∧
      ∀ (h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0)))
          (r₂ : MatchedGenerator L H eL → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
          (e₂ : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
            h₂.target.Generator),
        (∀ y, (r₂ y).1 ∈ H.occupied y.1 ∧
          ∀ t, SymmetricProductSpace.mk t = (r₂ y).2 → range t = right L H '' y.1.1) →
        (∀ p, IsGluedPair L H (e₂ p) (eL p.1.1) p.1.2.1) →
        ∀ (x : h₂.source.Generator)
          (q : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2})
          (f : GluedSurface L H → ℤ),
          HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
            (bandCurve G (τ, 0)) (gluedBased L H).upper
            (SymmetricProductSpace.mk fun k => G k (0, 0)) x.1 (e₂ q).1 f →
          (∀ a ∉ circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
            circleSet (gluedBased L H).upper, 0 ≤ f a) →
          f (gluedBasepoint L H) = 0 →
          x ∈ range e₁ ∧ ∀ p, x = e₁ p →
            ∀ a ∉ leftBandCore L H G (r₁ p.1.2).1 ρ κ ∪ rightBandCore L H G (r₁ p.1.2).1 ρ κ,
            a ∉ circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
              circleSet (gluedBased L H).upper → f a = 0 := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  have hG := hS.bands
  obtain ⟨r, hr, hside⟩ := exists_eventually_side_eq hG hS.path.positive
  obtain ⟨U, hU, hthr⟩ :=
    eventually_lowerThreshold hS hsh (lt_min hρ hr) (lt_min hκ hr)
  have hmono : ∀ {ρ' κ' : ℝ} (i : Fin 2), min ρ r ≤ ρ' → min κ r ≤ κ' →
      leftBandCore L H G i (min ρ r) (min κ r) ∪ rightBandCore L H G i (min ρ r) (min κ r) ⊆
        leftBandCore L H G i ρ' κ' ∪ rightBandCore L H G i ρ' κ' := fun i h h' =>
    union_subset_union
      (union_subset_union_right _ (image_mono (prod_mono
        (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) h'))))
      (union_subset_union_right _ (image_mono (prod_mono
        (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) h'))))
  set D := gluedBased L H with hD
  set X := circleSet D.lower ∩ circleSet D.upper with hXdef
  have hX : X.Finite := finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  obtain ⟨N, hN, hNd⟩ := hX.t2_separation
  set Un : GluedSurface L H → Set (GluedSurface L H) := fun c =>
    N c ∩ ⋂ p ∈ L.alphaSet ∩ L.betaSet, if c ∈ U p then U p else (closure (U p))ᶜ with hUndef
  have hUnmem : ∀ c ∈ X, Un c ∈ 𝓝 c := fun c hc => by
    refine IsOpen.mem_nhds ((hN c).2.inter ((BorderedFloer.finite_crossings L).isOpen_biInter
      fun p hp => ?_)) ⟨(hN c).1, mem_iInter₂.2 fun p hp => ?_⟩
    · split_ifs
      exacts [(hU p hp).1, isClosed_closure.isOpen_compl]
    · split_ifs with h
      · exact h
      · intro hcl
        refine h ?_
        rw [eq_left_of_mem_closure_window (hU p hp).2.2.1 (hU p hp).2.2.2
          ((circleSet_comp (lowerCircle L H) (lowerIndex L H)).le hc.1)
          ((circleSet_comp (upperCircle L H) (upperIndex L H)).le hc.2) hcl]
        exact (hU p hp).2.1
  have hUn : ∀ c a, a ∈ Un c → ∀ p ∈ L.alphaSet ∩ L.betaSet, a ∈ U p ↔ c ∈ U p := by
    intro c a ha p hp
    have h := mem_iInter₂.1 ha.2 p hp
    split_ifs at h with hc
    · exact iff_of_true h hc
    · exact iff_of_false (fun h' => h (subset_closure h')) hc
  refine ⟨Un, hUnmem, ?_⟩
  filter_upwards [hthr] with ε hε
  filter_upwards [hε] with η hη A hx hsum hwit
  filter_upwards [hη A hx hsum hwit, hside, self_mem_nhdsWithin,
    exists_waveCopy (D := gluedBased L H) hG.bands (fun k => (hG.core k).symm) hUnmem,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))]
    with τ hthrτ hsideτ hτ0 hcopy hτ1 hM hMu r₁ e₁ hnum
  have hτ0' : 0 < τ := hτ0
  have hMf := hG.bands.isCurveFamily_bandCurve (v := (τ, 0))
    (by simpa [abs_of_pos hτ0'] using hτ1)
  -- the numbered generators follow the points of their pairs
  have hpts : ∀ q, ∀ a ∈ points (e₁ q).1,
      ∃ c ∈ left L H '' (eL q.1.1).1 ∪ right L H '' q.1.2.1.1, a ∈ Un c := by
    intro q a ha
    obtain ⟨gL, -, -, hgL, -, he⟩ := hnum.left_spec q
    obtain ⟨-, -, t, ht, htk, -⟩ := hnum.right_spec q.1.2
    rw [he] at ha
    rcases mem_points_pieceGlue.1 ha with h | h
    · rw [← ht] at h
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
      obtain ⟨c, hc, hac⟩ := (htk k).2
      exact ⟨c, .inr hc, hac⟩
    · obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
      obtain ⟨c, hc, hac⟩ := (hgL l).2
      exact ⟨c, .inl hc, hac⟩
  have hwin : ∀ q, ∀ p ∈ L.alphaSet ∩ L.betaSet,
      (∃ a ∈ points (e₁ q).1, a ∈ U p) ↔ p ∈ (eL q.1.1).1 := fun q p hp => by
    refine windows_iff hU hUn (hpts q) (fun c hc => ?_) hp
    obtain ⟨gL, -, -, -, hgL, he⟩ := hnum.left_spec q
    obtain ⟨l, hl⟩ := hgL c hc
    refine ⟨gL l, ?_, hl⟩
    show gL l ∈ points (e₁ q).1
    rw [he]
    exact mem_points_pieceGlue.2 (.inr (SymmetricProductSpace.mem_points_mk.2 ⟨l, rfl⟩))
  refine ⟨fun h₁ r₀ e₀ hr₀ he₀ x q f hf hpos hbase => ?_,
    fun h₂ r₂ e₂ hr₂ he₂ x q f hf hpos hbase => ?_⟩
  · let z : (gluedBased L (Glue.alphaDiagram A hx)).Generator := ⟨x.1, x.2⟩
    obtain ⟨x₀, y, hz, hidem⟩ := exists_isGluedPair z
    obtain ⟨⟨a, rfl⟩, -⟩ :=
      hthrτ.2 z x₀ y hz _ f hf (e₁ q).2 hpos hbase q.1.1 (hwin q)
    refine ⟨⟨⟨(a, ⟨y, a, hidem⟩), hidem⟩,
      Subtype.ext (congrArg Subtype.val ((he₀ _).eq hz))⟩, ?_⟩
    rintro p rfl b hb hbC
    exact (hthrτ.2 z _ p.1.2.1 (he₀ p) _ f hf (e₁ q).2 hpos hbase q.1.1 (hwin q)).2 _
      (hr₀ p.1.2).1 b (fun h => hb (hmono _ (min_le_left _ _) (min_le_left _ _) h)) hbC
  let z : (gluedBased L H).Generator := ⟨(e₂ q).1, (e₂ q).2⟩
  obtain ⟨hstart, hzero⟩ :=
    hthrτ.1 z q.1.1 q.1.2.1 (he₂ q) _ (hr₂ q.1.2).1 x.1 f hf x.2 hpos hbase
  -- the start is the copy of a generator
  obtain ⟨T, hT, hTU⟩ := hcopy hMf
  have hinv : ∀ a ∈ circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper,
      invFunOn T X a ∈ X ∧ T (invFunOn T X a) = a := fun a ha =>
    ⟨invFunOn_mem (hT.surjOn ha), invFunOn_eq (hT.surjOn ha)⟩
  set g := invFunOn T X with hg
  obtain ⟨t, ht, htx⟩ := x.2.1
  obtain ⟨t', ht', ht'x⟩ := x.2.2
  have hon : ∀ a ∈ points x.1, a ∈ circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper :=
    fun a ha => ⟨mem_circleSet_of_mem_torus x.2.1 ha, mem_circleSet_of_mem_torus x.2.2 ha⟩
  have htmem : ∀ k, t k ∈ points x.1 := fun k =>
    htx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
  have ht'mem : ∀ k, t' k ∈ points x.1 := fun k =>
    ht'x ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
  have hlow : ∀ k, g (t k) ∈ range (D.lower k) := fun k => by
    obtain ⟨hgX, hgT⟩ := hinv _ (hon _ (htmem k))
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hgX.1
    have h := ((hTU _ hgX).2 k').1 hk'
    rw [hgT] at h
    obtain rfl : k' = k := by_contra fun hne => disjoint_left.1 (hMf.disjoint hne) h (ht k)
    exact hk'
  have hupp : ∀ k, g (t' k) ∈ range (D.upper k) := fun k => by
    obtain ⟨hgX, hgT⟩ := hinv _ (hon _ (ht'mem k))
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hgX.2
    have h := ((hTU _ hgX).2 k').2 hk'
    rw [hgT] at h
    obtain rfl : k' = k :=
      by_contra fun hne => disjoint_left.1 (D.isCurveFamily_upper.disjoint hne) h (ht' k)
    exact hk'
  have hmk : SymmetricProductSpace.mk (g ∘ t) = SymmetricProductSpace.mk (g ∘ t') := by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff t t').1 (htx.trans ht'x.symm)
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, by rw [hσ]; rfl⟩
  let z' : D.Generator :=
    ⟨SymmetricProductSpace.mk (g ∘ t), ⟨g ∘ t, hlow, rfl⟩, ⟨g ∘ t', hupp, hmk.symm⟩⟩
  obtain ⟨x₀, y', hz', hidem⟩ := exists_isGluedPair z'
  have hrange := hz' (g ∘ t) rfl
  have htUn : ∀ k, t k ∈ Un (g (t k)) := fun k => by
    obtain ⟨hgX, hgT⟩ := hinv _ (hon _ (htmem k))
    have h := (hTU _ hgX).1
    rwa [hgT] at h
  obtain ⟨a, rfl⟩ := hstart x₀ fun p hp => by
    refine windows_iff hU hUn (P := {a | a ∈ points x.1}) (y := y') (fun a ha => ?_)
      (fun c hc => ?_) hp
    · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1
        (show a ∈ points (SymmetricProductSpace.mk t) by rw [htx]; exact ha)
      exact ⟨_, hrange.le (mem_range_self k), htUn k⟩
    · obtain ⟨k, rfl⟩ := hrange.ge (.inl hc)
      exact ⟨t k, htmem k, htUn k⟩
  -- it is the numbered one of that pair
  have hp : x = e₁ ⟨(a, ⟨y', a, hidem⟩), hidem⟩ := by
    set p : {p : ι × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} :=
      ⟨(a, ⟨y', a, hidem⟩), hidem⟩
    obtain ⟨u, hu, hup⟩ := (e₁ p).2.1
    refine Subtype.ext (htx.symm.trans
      ((congrArg SymmetricProductSpace.mk (funext fun k => ?_)).trans hup))
    have huk : u k ∈ points (e₁ p).1 :=
      hup ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
    obtain ⟨c, hc, huc⟩ := hpts p _ huk
    obtain ⟨l, rfl⟩ := hrange.ge hc
    obtain ⟨hgX, hgT⟩ := hinv (u k)
      ⟨mem_iUnion.2 ⟨k, hu k⟩, mem_circleSet_of_mem_torus (e₁ p).2.2 huk⟩
    obtain ⟨hlX, hlT⟩ := hinv _ (hon _ (htmem l))
    have hcc : g (u k) = g (t l) :=
      hNd.elim_set hgX hlX (u k) ((congrArg (· ∈ N (g (u k))) hgT).mp (hTU _ hgX).1.1) huc.1
    have hkl : u k = t l := by rw [← hgT, ← hlT, hcc]
    obtain rfl : l = k := by_contra fun hne =>
      disjoint_left.1 (hMf.disjoint hne) (ht l) (hkl ▸ hu k)
    exact hkl.symm
  refine ⟨⟨_, hp.symm⟩, fun p' hp' b hb hbC => hzero b (fun hbm => hb ?_) hbC⟩
  have hi : (r₁ p'.1.2).1 = (r₂ q.1.2).1 := by
    refine hsideτ _ _ x.1 _ f hf (fun b hb hbC => hzero b
      (fun h => hb (hmono _ (min_le_right _ _) (min_le_right _ _) h)) hbC) fun c hc hcw => ?_
    obtain ⟨gL, hgL, -, -, -, he⟩ := hnum.left_spec p'
    obtain ⟨-, -, u, hu, huk, -⟩ := hnum.right_spec p'.1.2
    rw [hp', he] at hc
    rcases mem_points_pieceGlue.1 hc with h | h
    · rw [← hu] at h
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
      exact interior_subset (huk k).1
    · obtain ⟨l, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 h
      have harc : arcPlace L H (r₁ p'.1.2).1 =
          pieceLower L H (r₁ p'.1.2).1 (.inr (finSumFinEquiv (.inl 0))) := by
        simp [arcPlace, pieceLower, lowerPlace, cappedIndex]
      have hne : pieceLower L H (r₁ p'.1.2).1 (.inl l) ≠ arcPlace L H (r₁ p'.1.2).1 := fun h =>
        Sum.inl_ne_inr ((pieceLower L H _).injective (h.trans harc))
      exact absurd hcw (disjoint_left.1 (hMf.disjoint hne) (hgL l))
  rw [hi]
  exact hmono _ (min_le_left _ _) (min_le_left _ _) hbm

end FloerTheory.BorderedUniqueness.Lower

end
