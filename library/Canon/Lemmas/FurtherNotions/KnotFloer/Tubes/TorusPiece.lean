/-
Coordinates near two circles of a torus on a surface.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Basic

/-!
# Pieces of tori on a surface

A neighbourhood of the two coordinate circles of a torus is a torus with one hole.  A meridian does
not cut it.

## Main results

* `FurtherNotions.KnotFloer.IsTorusPiece.isOpen_image`: the coordinates are open.
* `FurtherNotions.KnotFloer.IsTorusPiece.isPreconnected_sdiff_meridian`: a meridian does not cut.
* `FurtherNotions.KnotFloer.IsTorusPiece.isSmoothEmbedding_meridian`: the meridians are circles.
-/

open Set Function Filter FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

/-- Near the coordinate circles is open. -/
theorem isOpen_cross (ε : ℝ) : IsOpen (cross ε) :=
  (isOpen_lt continuous_const (Real.continuous_cos.comp continuous_fst)).union
    (isOpen_lt continuous_const (Real.continuous_cos.comp continuous_snd))

/-- Every angle has a value in each period. -/
theorem exists_angle_mem_Ico (a θ : ℝ) : ∃ θ' ∈ Ico a (a + 2 * π), Circle.exp θ' = Circle.exp θ :=
  ⟨_, toIcoMod_mem_Ico Real.two_pi_pos a θ, Circle.exp_eq_exp.2
    ⟨-toIcoDiv Real.two_pi_pos a θ, by
      rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos a θ, zsmul_eq_mul]; push_cast; ring⟩⟩

/-- Two angles less than a period apart are equal when their points are. -/
theorem eq_of_circleExp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hst : |s - t| < 2 * π) :
    s = t := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hst
    rwa [one_mul]
  have h2 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  rw [hm, Int.abs_lt_one_iff.1 (by exact_mod_cast h2 : |m| < 1), Int.cast_zero, zero_mul, add_zero]

/-- The cosines of equal points of the circle. -/
theorem cos_eq_of_circleExp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) :
    Real.cos s = Real.cos t := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
  exact Real.cos_add_int_mul_two_pi t m

/-- Small angles by their cosines. -/
theorem cos_lt_cos_iff_abs {ε t : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ht : |t| ≤ π) :
    Real.cos ε < Real.cos t ↔ |t| < ε := by
  rw [← Real.cos_abs t]
  exact Real.strictAntiOn_cos.lt_iff_gt ⟨hε.le, by linarith [Real.pi_gt_three]⟩ ⟨abs_nonneg t, ht⟩

/-- The points near the second coordinate circle. -/
theorem mem_cross_of_fst {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {p : ℝ × ℝ} (hp : |p.1| < ε) :
    p ∈ cross ε :=
  Or.inl ((cos_lt_cos_iff_abs hε hε' (by linarith [Real.pi_gt_three])).2 hp)

/-- The points near the first coordinate circle. -/
theorem mem_cross_of_snd {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {p : ℝ × ℝ} (hp : |p.2| < ε) :
    p ∈ cross ε :=
  Or.inr ((cos_lt_cos_iff_abs hε hε' (by linarith [Real.pi_gt_three])).2 hp)

namespace IsTorusPiece

variable {D : PointedDiagram} {w z : D.Surface} {ε : ℝ} {G : ℝ × ℝ → D.Surface}
  (hG : IsTorusPiece D w z ε G)
include hG

/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt {p : ℝ × ℝ} (hp : p ∈ cross ε) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem ((isOpen_cross ε).mem_nhds hp) fun q hq =>
      hG.contMDiffOn.contMDiffAt ((isOpen_cross ε).mem_nhds hq)) (hG.bijective_mfderiv p hp)

/-- The coordinates are open. -/
theorem isOpen_image {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOc : O ⊆ cross ε) : IsOpen (G '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hpΦ, hΦ⟩ := hG.isLocalDiffeomorphAt (hOc hp)
  have ho := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (hO.inter Φ.open_source) inter_subset_right
  refine mem_of_superset (ho.mem_nhds ⟨p, ⟨hp, hpΦ⟩, (hΦ hpΦ).symm⟩) ?_
  rintro _ ⟨x, ⟨hx, hxΦ⟩, rfl⟩
  exact ⟨x, hx, hΦ hxΦ⟩

/-- The piece is not cut by a meridian. -/
theorem isPreconnected_sdiff_meridian (hε : 0 < ε) (hε' : ε < 1) {a : ℝ} (ha : |a| < ε) :
    IsPreconnected (G '' cross ε \ range fun t => G (a, t)) := by
  have hπ := Real.pi_gt_three
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  -- the band along the second circle, and the two ends of the band along the first
  set X : Set (ℝ × ℝ) := Ioo a (a + 2 * π) ×ˢ Ioo (-ε) ε
  set Y : Set (ℝ × ℝ) := Ioo a ε ×ˢ univ
  set Z : Set (ℝ × ℝ) := Ioo (2 * π - ε) (a + 2 * π) ×ˢ univ
  have hXc : X ⊆ cross ε := fun p hp => mem_cross_of_snd hε hε' (abs_lt.2 hp.2)
  have hYc : Y ⊆ cross ε := fun p hp => mem_cross_of_fst hε hε'
    (abs_lt.2 ⟨ha1.trans hp.1.1, hp.1.2⟩)
  have hZc : Z ⊆ cross ε := fun p hp => by
    refine Or.inl ?_
    rw [← Real.cos_sub_two_pi p.1]
    exact (cos_lt_cos_iff_abs hε hε' (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)).2
      (abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
  have hconn : IsPreconnected (X ∪ Y ∪ Z) := by
    refine IsPreconnected.union ((a + 2 * π + (2 * π - ε)) / 2, 0) ?_ ?_
      (IsPreconnected.union ((a + ε) / 2, 0) ?_ ?_
        ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
        ((convex_Ioo _ _).prod convex_univ).isPreconnected)
      ((convex_Ioo _ _).prod convex_univ).isPreconnected
    · exact Or.inl ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simpa using hε⟩
    · exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, trivial⟩
    · exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simpa using hε⟩
    · exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, trivial⟩
  have hsub : X ∪ Y ∪ Z ⊆ cross ε := union_subset (union_subset hXc hYc) hZc
  have hper : ∀ p ∈ X ∪ Y ∪ Z, a < p.1 ∧ p.1 < a + 2 * π := by
    rintro p ((hp | hp) | hp)
    · exact hp.1
    · exact ⟨hp.1.1, by linarith [hp.1.2]⟩
    · exact ⟨by linarith [hp.1.1], hp.1.2⟩
  have e : G '' cross ε \ range (fun t => G (a, t)) = G '' (X ∪ Y ∪ Z) := by
    apply Subset.antisymm
    · rintro _ ⟨⟨q, hq, rfl⟩, hqa⟩
      obtain ⟨s, hs, hsq⟩ := exists_angle_mem_Ico a q.1
      obtain ⟨t, ht, htq⟩ := exists_angle_mem_Ico (-π) q.2
      have hc : (s, t) ∈ cross ε := by
        simpa only [cross, mem_ofPred_eq, cos_eq_of_circleExp_eq hsq, cos_eq_of_circleExp_eq htq]
          using hq
      have hG' : G (s, t) = G q := (hG.eq_iff _ hc _ hq).2 ⟨hsq, htq⟩
      have hsa : a < s := lt_of_le_of_ne hs.1 fun h => hqa ⟨t, by simp only [h, hG']⟩
      refine ⟨(s, t), ?_, hG'⟩
      have ht' : |t| ≤ π := abs_le.2 ⟨ht.1, by linarith [ht.2]⟩
      rcases hc with h | h
      · rcases le_or_gt s π with hsπ | hsπ
        · exact Or.inl (Or.inr ⟨⟨hsa, (abs_lt.1 ((cos_lt_cos_iff_abs hε hε'
            (abs_le.2 ⟨by linarith, hsπ⟩)).1 h)).2⟩, trivial⟩)
        · refine Or.inr ⟨⟨?_, hs.2⟩, trivial⟩
          rw [← Real.cos_sub_two_pi (s, t).1] at h
          have := (abs_lt.1 ((cos_lt_cos_iff_abs hε hε'
            (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩)).1 h)).1
          simp only
          linarith
      · exact Or.inl (Or.inl ⟨⟨hsa, hs.2⟩, abs_lt.1 ((cos_lt_cos_iff_abs hε hε' ht').1 h)⟩)
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨⟨p, hsub hp, rfl⟩, ?_⟩
      rintro ⟨t, ht⟩
      have h := ((hG.eq_iff _ (mem_cross_of_fst hε hε' ha) _ (hsub hp)).1 ht).1
      have h1 := eq_of_circleExp_eq h (abs_lt.2 ⟨by linarith [(hper p hp).2],
        by linarith [(hper p hp).1]⟩)
      exact (hper p hp).1.ne h1
  rw [e]
  exact hconn.image _ (hG.contMDiffOn.continuousOn.mono hsub)

/-- The meridians are periodic. -/
theorem periodic_meridian (hε : 0 < ε) (hε' : ε < 1) {a : ℝ} (ha : |a| < ε) :
    Periodic (fun t => G (a, t)) (2 * π) := fun t =>
  (hG.eq_iff _ (mem_cross_of_fst hε hε' ha) _ (mem_cross_of_fst hε hε' ha)).2
    ⟨rfl, Circle.periodic_exp t⟩

/-- The meridians are embedded circles. -/
theorem isSmoothEmbedding_meridian (hε : 0 < ε) (hε' : ε < 1) {a : ℝ} (ha : |a| < ε) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Manifold.circleDescent fun t => G (a, t)) := by
  have hc : ∀ t, (a, t) ∈ cross ε := fun t => mem_cross_of_fst hε hε' ha
  have hat : ∀ t, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (a, t) := fun t =>
    hG.contMDiffOn.contMDiffAt ((isOpen_cross ε).mem_nhds (hc t))
  have hl : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (a, t) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  refine Manifold.isSmoothEmbedding_circleDescent (by simp) (fun t => (hat t).comp t (hl t))
    (hG.periodic_meridian hε hε' ha) (fun t h => ?_) fun s t h => ?_
  · have h1 := mfderiv_comp t ((hat t).mdifferentiableAt (by simp))
      ((hl t).mdifferentiableAt (by simp))
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (a, t)) t (1 : ℝ) = ((0, 1) : ℝ × ℝ) := by
      rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right a t).fderiv]
      rfl
    have h3 := congrArg (fun L => L (1 : ℝ)) (h1.symm.trans h)
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (a, t) ((0, 1) : ℝ × ℝ) = 0 := h2 ▸ h3
    have h5 := (hG.bijective_mfderiv _ (hc t)).1 (h4.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.snd h5)
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hG.eq_iff _ (hc s) _ (hc t)).1 h).2
    exact ⟨k, sub_eq_iff_eq_add'.2 hk⟩

/-- The first coordinate near zero is determined. -/
theorem fst_eq (hε : 0 < ε) (hε' : ε < 1) {p q : ℝ × ℝ} (h : G p = G q) (hp : p ∈ cross ε)
    (hq : |q.1| < ε) (hp' : |p.1| ≤ π) : p.1 = q.1 := by
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hp'
  obtain ⟨h3, h4⟩ := abs_lt.1 hq
  exact eq_of_circleExp_eq ((hG.eq_iff _ hp _ (mem_cross_of_fst hε hε' hq)).1 h).1
    (abs_lt.2 ⟨by linarith, by linarith⟩)

end IsTorusPiece

end FurtherNotions.KnotFloer
