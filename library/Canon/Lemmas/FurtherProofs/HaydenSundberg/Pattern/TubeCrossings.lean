/-
The crossings of the curves on the tubes of a knot with its rings.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.CocycleLoop
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.CrossingWord
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.RingWord
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistFilling

/-!
# Crossings of meridians and parallels

A knot and its rings have disjoint tubes.  The meridian of a ring passes its flat disc once, from
above.  The parallel of a ring does not meet the discs.  The meridian of the knot contracts in its
tube, and its parallel has the crossings of the knot.

## Main results

* `FurtherProofs.HaydenSundberg.IsTwistTubes.hasCrossings_meridian`
* `FurtherProofs.HaydenSundberg.IsTwistTubes.hasCrossings_parallel`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- The meridian of the tube about the circle, in coordinates. -/
theorem exists_radialShrink_circle {s : ℝ} (hs : 0 ≤ s) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ u : Circle,
    (Knot.radialShrink s u).re = ρ * (u : ℂ).re ∧ (Knot.radialShrink s u).im = ρ * (u : ℂ).im := by
  refine ⟨(√(1 + s))⁻¹, inv_pos.2 (Real.sqrt_pos.2 (by linarith)), fun u => ?_⟩
  rw [Knot.radialShrink, Circle.normSq_coe, mul_one, Complex.real_smul]
  exact ⟨Complex.re_ofReal_mul _ _, Complex.im_ofReal_mul _ _⟩

variable {N : Type*} {r : ℕ} {κ : Fin r → ℂ × ℝ → N} {μ : Circle × ℂ → N} {s : ℝ}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

namespace IsTwistTubes

variable (h : IsTwistTubes κ μ s)
include h

/-- A point of the tube about a ring lies on a disc only if it lies on that of the ring. -/
theorem rimTube_mem_siteDisc {i j : Fin r} {q : Circle × ℂ}
    (hq : κ i (rimTube s q) ∈ siteDisc κ j) : j = i ∧ rimTube s q ∈ flatDisc := by
  by_cases hj : j = i
  · subst hj
    exact ⟨rfl, (h.isTwistSites.injective j).mem_set_image.1 hq⟩
  · exact absurd (image_mono flatDisc_subset_twistCylinder hq) (h.notMem i j hj q)

/-- The parallel of a ring does not meet the discs. -/
theorem hasCrossings_parallel (i : Fin r) (a b : ℝ) :
    HasCrossings κ (fun t => κ i (rimTube s (Circle.exp t, 1))) a b [] := by
  refine .off fun t _ ht => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 ht
  have h1 := mem_closedBall_zero_iff.1 (h.rimTube_mem_siteDisc hj).2.1
  obtain ⟨ρ, hρ, hu⟩ := exists_radialShrink_circle h.nonneg
  rw [norm_rimTube_fst, Real.exp_le_one_iff] at h1
  have h2 := (hu 1).1
  rw [Circle.coe_one] at h2
  simp only [h2, Complex.one_re, mul_one] at h1
  exact hρ.not_ge h1

/-- The meridian of a ring passes its disc once, from above. -/
theorem hasCrossings_meridian (i : Fin r) :
    HasCrossings κ (fun t => κ i (rimTube s (1, Circle.exp t))) 0 (0 + 2 * Real.pi)
      [(i, false)] := by
  obtain ⟨ρ, hρ, hu⟩ := exists_radialShrink_circle h.nonneg
  have hπ := Real.pi_pos
  have hre : ∀ t : ℝ, ‖(rimTube s (1, Circle.exp t)).1‖ = Real.exp (ρ * Real.cos t) := fun t => by
    rw [norm_rimTube_fst, (hu _).1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ t : ℝ, (rimTube s (1, Circle.exp t)).2 = ρ * Real.sin t := fun t => by
    rw [← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp]
    exact (hu _).2
  -- only in the middle does the meridian reach a disc
  have hoff : ∀ t, (Real.sin t = 0 → 0 < Real.cos t) →
      κ i (rimTube s (1, Circle.exp t)) ∉ ⋃ j, siteDisc κ j := fun t ht hmem => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
    obtain ⟨h1, h2⟩ := (h.rimTube_mem_siteDisc hj).2
    have h3 : ρ * Real.sin t = 0 := (him t).symm.trans h2
    have h4 := mem_closedBall_zero_iff.1 h1
    rw [hre, Real.exp_le_one_iff] at h4
    exact (mul_pos hρ (ht ((mul_eq_zero.1 h3).resolve_left hρ.ne'))).not_ge h4
  have hin : ∀ t ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4),
      κ i (rimTube s (1, Circle.exp t)) ∈ crossingRegion κ i := fun t ht => by
    refine ⟨⟨_, ⟨mem_ball_zero_iff.2 ?_, trivial⟩, rfl⟩, fun hmem => ?_⟩
    · rw [hre, Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg hρ (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1])
        (by linarith [ht.2]))
    · obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hmem
      exact hj (h.rimTube_mem_siteDisc hj').1
  have h1 : HasCrossings κ (fun t => κ i (rimTube s (1, Circle.exp t))) 0 (3 * Real.pi / 4) [] :=
    .off fun t ht => hoff t fun h0 => by
      rcases ht.1.eq_or_lt with rfl | h1
      · simp
      · exact absurd h0 (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [ht.2])).ne'
  have h2 : HasCrossings κ (fun t => κ i (rimTube s (1, Circle.exp t))) (3 * Real.pi / 4)
      (5 * Real.pi / 4) [(i, false)] := by
    refine .down i hin ⟨_, show 0 < (rimTube s (1, Circle.exp _)).2 from ?_, rfl⟩
      ⟨_, show (rimTube s (1, Circle.exp _)).2 ≤ 0 from ?_, rfl⟩
    · rw [him]
      exact mul_pos hρ (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    · rw [him, ← Real.sin_sub_two_pi]
      exact mul_nonpos_of_nonneg_of_nonpos hρ.le
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).le
  have h3 : HasCrossings κ (fun t => κ i (rimTube s (1, Circle.exp t))) (5 * Real.pi / 4)
      (0 + 2 * Real.pi) [] := .off fun t ht => hoff t fun h0 => by
    rw [← Real.sin_sub_two_pi] at h0
    rcases ht.2.eq_or_lt with rfl | h1
    · simp
    · exact absurd h0 (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [ht.1])).ne
  exact .append (by linarith) (by linarith) h1 (.append (by linarith) (by linarith) h2 h3)

/-- The tube of the knot avoids the rings. -/
theorem notMem_twistCircles (q : Circle × ℂ) : μ q ∉ twistCircles κ := fun hq => by
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hq
  obtain ⟨a, -, rfl⟩ := image_rimTube_core (s := s) |>.symm.subset hp
  exact Fin.succ_ne_zero i (congrArg Prod.fst
    (h.injective (show twistTubes κ μ s (i.succ, a) = twistTubes κ μ s (0, q) from e)))

/-- The tube of a ring avoids the rings, except for its core. -/
theorem rimTube_notMem_twistCircles (i : Fin r) {q : Circle × ℂ} (hq : q.2 ≠ 0) :
    κ i (rimTube s q) ∉ twistCircles κ := fun hq' => by
  obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hq'
  obtain ⟨a, ha, rfl⟩ := image_rimTube_core (s := s) |>.symm.subset hp
  have h1 := h.injective (show twistTubes κ μ s (j.succ, a) = twistTubes κ μ s (i.succ, q) from e)
  exact hq ((Prod.ext_iff.1 (Prod.ext_iff.1 h1).2).2.symm.trans ha)

variable {H : Type*} [Group H] {x : Fin r → H} {Ψ : ∀ a b : N, Path a b → H}
  (hΨ : IsCrossingCocycle κ x Ψ)
include hΨ

/-- The value on the meridian of a ring. -/
theorem segOn_meridian_ring (i : Fin r) :
    VanKampen.segOn Ψ (fun t => κ i (rimTube s (1, Circle.exp t))) 0 (2 * Real.pi) = (x i)⁻¹ := by
  have h1 := hΨ.segOn_eq h.isTwistSites.isDiscSites
    ((h.isTwistSites.isLocalDiffeomorph i).contMDiff.continuous.comp
      ((continuous_rimTube h.nonneg).comp (by fun_prop)))
    (fun t => h.rimTube_notMem_twistCircles i (Circle.exp t).coe_ne_zero)
    (h.hasCrossings_meridian i) (by linarith [Real.pi_pos])
  rw [zero_add] at h1
  exact h1.trans (by simp)

/-- The value on the parallel of a ring. -/
theorem segOn_parallel_ring (i : Fin r) :
    VanKampen.segOn Ψ (fun t => κ i (rimTube s (Circle.exp t, 1))) 0 (2 * Real.pi) = 1 := by
  have h1 := hΨ.segOn_eq h.isTwistSites.isDiscSites
    ((h.isTwistSites.isLocalDiffeomorph i).contMDiff.continuous.comp
      ((continuous_rimTube h.nonneg).comp (by fun_prop)))
    (fun t => h.rimTube_notMem_twistCircles i one_ne_zero)
    (h.hasCrossings_parallel i 0 (2 * Real.pi)) (by linarith [Real.pi_pos])
  exact h1.trans (by simp)

/-- The value on the meridian of the knot. -/
theorem segOn_meridian_knot :
    VanKampen.segOn Ψ (fun t => μ (1, Circle.exp t)) 0 (2 * Real.pi) = 1 := by
  have h1 := hΨ.isCocycleOn.isConj_segOn_of_family
    (G := fun p => μ (1, ((1 - p.1 : ℝ) : ℂ) * Circle.exp p.2)) (P := 2 * Real.pi)
    (h.continuous.comp (by fun_prop)) (fun u t => by simp only [Circle.periodic_exp t])
    (fun p => h.notMem_twistCircles _) 0 1 0 0
  have h2 : VanKampen.segOn Ψ (fun _ => μ (1, 0)) 0 (2 * Real.pi) = 1 := by
    rw [VanKampen.segOn_eq Ψ continuousOn_const]
    exact hΨ.isCocycleOn.of_forall_eq_const (h.notMem_twistCircles (1, 0)) _ fun _ => rfl
  simp only [sub_zero, Complex.ofReal_one, one_mul, sub_self, Complex.ofReal_zero, zero_mul,
    zero_add, h2] at h1
  exact isConj_one_left.1 h1

/-- The value on the parallel of the knot, up to conjugation. -/
theorem isConj_segOn_parallel_knot {a : ℝ} {w : List (Fin r × Bool)}
    (hw : HasCrossings κ (fun t => μ (Circle.exp t, 0)) a (a + 2 * Real.pi) w) :
    IsConj (VanKampen.segOn Ψ (fun t => μ (Circle.exp t, 1)) 0 (2 * Real.pi))
      (FreeGroup.lift x (FreeGroup.mk w)) := by
  have h1 := hΨ.isCocycleOn.isConj_segOn_of_family
    (G := fun p => μ (Circle.exp p.2, ((1 - p.1 : ℝ) : ℂ))) (P := 2 * Real.pi)
    (h.continuous.comp (by fun_prop)) (fun u t => by simp only [Circle.periodic_exp t])
    (fun p => h.notMem_twistCircles _) 0 1 0 a
  simp only [sub_zero, Complex.ofReal_one, sub_self, Complex.ofReal_zero, zero_add] at h1
  have hc : Continuous fun t => μ (Circle.exp t, 0) := h.continuous.comp (by fun_prop)
  rwa [hΨ.segOn_eq h.isTwistSites.isDiscSites hc (fun t => h.notMem_twistCircles _) hw
    (by linarith [Real.pi_pos])] at h1

end IsTwistTubes

end FurtherProofs.HaydenSundberg

end
