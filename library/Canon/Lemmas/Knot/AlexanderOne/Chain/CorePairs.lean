/-
The pairs of common core points of a system of chains.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Branches
import Canon.Lemmas.Knot.AlexanderOne.Chain.SphereSign

/-!
# Pairs of common core points

The point of a branch at a time and an angle is a point of the sphere of its chain.  The common
core points of two chains at different points of the spheres are exactly the crossings of their
branches read in this way.

## Main definitions

* `Knot.AlexanderOne.Chain.ChainSystem.branchPoint`

## Main results

* `Knot.AlexanderOne.Chain.ChainSystem.exists_crossing_of_point_eq`
* `Knot.AlexanderOne.Chain.ChainSystem.point_eq_of_crossing`
* `Knot.AlexanderOne.Chain.ChainSystem.branchPoint_inj`
* `Knot.AlexanderOne.Chain.ChainSystem.HasNoTriple.encard_core_le_two`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- A point given by height and angle lies on the unit sphere. -/
theorem norm_sphereAngle {z : ℝ} (hz : |z| ≤ 1) (t : ℝ) : ‖sphereAngle z t‖ = 1 := by
  have hp : 0 ≤ 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [sphereAngle, Real.norm_eq_abs, sq_abs, mul_pow, sq_sqrt hp]
  linear_combination (1 - z ^ 2) * sin_sq_add_cos_sq t

/-- The horizontal part of such a point. -/
theorem planePart_sphereAngle (z t : ℝ) :
    planePart (sphereAngle z t) = polarPoint (√(1 - z ^ 2)) t := by
  rw [planePart_apply]
  simp [sphereAngle, polarPoint]

/-- Its angle. -/
theorem arg_planePart_sphereAngle {z : ℝ} (hz : |z| < 1) (t : ℝ) :
    ((toComplex (planePart (sphereAngle z t))).arg : Real.Angle) = t := by
  have hp : 0 < 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  rw [planePart_sphereAngle, toComplex_polarPoint]
  simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle (sqrt_pos.2 hp) (t : Real.Angle)

/-- Off the poles a point of the unit sphere is given by height and angle. -/
theorem sphereAngle_arg {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : planePart (u : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    sphereAngle ((u : EuclideanSpace ℝ (Fin 3)) 2)
      (toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg =
        (u : EuclideanSpace ℝ (Fin 3)) := by
  have h := exists_polarPoint_eq hu
  rw [norm_planePart (norm_eq_of_mem_sphere u), planePart_apply] at h
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simpa [sphereAngle, polarPoint, planePart_apply] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  · simpa [sphereAngle, polarPoint, planePart_apply] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  · simp [sphereAngle]

namespace ChainSystem

variable (S : ChainSystem)

/-- The third coordinate of the point of a branch at a time. -/
def branchCoord (B : S.Branch) (c : ℝ) : ℝ :=
  (2 * (B.1.2 : ℝ) + branchOffset B.2 c - ((S.owner B).pieces - 1)) /
    ((S.owner B).pieces + 1 / 4)

/-- Its level. -/
theorem level_branchCoord (B : S.Branch) (c : ℝ) :
    (S.owner B).level (S.branchCoord B c) = 2 * (B.1.2 : ℝ) + branchOffset B.2 c := by
  have : (0 : ℝ) < (S.owner B).pieces + 1 / 4 := by positivity
  rw [MovieChain.level, branchCoord, mul_div_cancel₀ _ this.ne', sub_add_cancel]

/-- It is off the poles. -/
theorem abs_branchCoord_lt_one (B : S.Branch) (c : ℝ) : |S.branchCoord B c| < 1 := by
  have hn : (B.1.2 : ℝ) + 1 ≤ (S.owner B).pieces := by exact_mod_cast B.1.2.2
  have hp : (0 : ℝ) ≤ B.1.2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_branchOffset_le B.2 c)
  have hpos : (0 : ℝ) < (S.owner B).pieces + 1 / 4 := by positivity
  rw [branchCoord, abs_div, abs_of_pos hpos, div_lt_one hpos, abs_lt]
  constructor <;> linarith

/-- The point of the sphere of a branch at a time and an angle. -/
def branchPoint (B : S.Branch) (c t : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereAngle (S.branchCoord B c) t,
    mem_sphere_zero_iff_norm.2 (norm_sphereAngle (S.abs_branchCoord_lt_one B c).le t)⟩

/-- The level of a branch point is near its movie. -/
theorem abs_level_branchPoint (B : S.Branch) {c : ℝ} (hc : |c| ≤ 3 / 4) (t : ℝ) :
    |(S.owner B).level ((S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)) 2) -
      2 * (B.1.2 : ℝ)| < 1 := by
  have h0 := timeOffset_pos hc
  have h1 := timeOffset_lt_one hc
  rw [show ((S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)) 2) = S.branchCoord B c by
    simp [branchPoint, sphereAngle], S.level_branchCoord, add_sub_cancel_left]
  cases B.2 <;> simp [branchOffset, abs_of_pos h0, h1]

/-- Time at a branch point. -/
theorem levelTime_branchCoord (B : S.Branch) {c : ℝ} (hc : |c| ≤ 3 / 4) :
    levelTime ((S.owner B).level (S.branchCoord B c)) = c := by
  rw [S.level_branchCoord, levelTime, show π * (2 * (B.1.2 : ℝ) + branchOffset B.2 c) =
    π * branchOffset B.2 c + (B.1.2 : ℕ) * (2 * π) by ring, cos_add_nat_mul_two_pi,
    cos_branchOffset B.2 hc]

/-- **The core at a branch point** is the moving curve at the height of its time. -/
theorem point_branchPoint (B : S.Branch) {c : ℝ} (hc : |c| ≤ 3 / 4) (hc' : c ≤ 1 / 2) (t : ℝ) :
    (S.owner B).point (S.branchPoint B c t, 0) =
      (S.movie B c t, (S.owner B).base + (S.owner B).slope * c) := by
  rw [(S.owner B).point_zero_of_near (S.abs_level_branchPoint B hc t)]
  have hz : (S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)) 2 = S.branchCoord B c := by
    simp [branchPoint, sphereAngle]
  rw [hz, S.levelTime_branchCoord B hc, S.level_branchCoord, add_sub_cancel_left,
    height_of_le hc']
  refine Prod.ext ?_ rfl
  have hang : ((toComplex (planePart (S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)))).arg :
      Real.Angle) = t := arg_planePart_sphereAngle (S.abs_branchCoord_lt_one B c) t
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  show branch _ _ _ _ _ _ = movingBranch _ _ _ _ _ _
  rw [show (toComplex (planePart (S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)))).arg =
    t + k * (2 * π) by linarith]
  exact (periodic_branch ((S.owner B).thick B.1.2) _ c).int_mul k t

/-- Branch points determine branch, time and angle. -/
theorem branchPoint_inj {B B' : S.Branch} (hB : B.1.1 = B'.1.1) {c c' t t' : ℝ}
    (hc : |c| ≤ 3 / 4) (hc' : |c'| ≤ 3 / 4)
    (h : S.branchPoint B c t = S.branchPoint B' c' t') :
    B = B' ∧ c = c' ∧ (t : Real.Angle) = t' := by
  obtain ⟨⟨i, p⟩, e⟩ := B
  obtain ⟨⟨j, q⟩, e'⟩ := B'
  obtain rfl : i = j := hB
  have hv := congrArg (Subtype.val) h
  simp only [branchPoint] at hv
  have hz : S.branchCoord (⟨i, p⟩, e) c = S.branchCoord (⟨i, q⟩, e') c' := by
    simpa [sphereAngle] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hv
  have hl := congrArg (S.chain i).level hz
  rw [show (S.chain i).level = (S.owner (⟨i, p⟩, e)).level from rfl, S.level_branchCoord] at hl
  rw [show (S.owner (⟨i, p⟩, e)).level = (S.owner (⟨i, q⟩, e')).level from rfl,
    S.level_branchCoord] at hl
  simp only at hl
  have h1 := timeOffset_pos hc
  have h2 := timeOffset_lt_one hc
  have h3 := timeOffset_pos hc'
  have h4 := timeOffset_lt_one hc'
  have hb : ∀ (d : Bool) (x : ℝ), 0 < timeOffset x → timeOffset x < 1 →
      -1 < branchOffset d x ∧ branchOffset d x < 1 := fun d x h0 h5 => by
    cases d <;> simp [branchOffset] <;> constructor <;> linarith
  have hlt : (p : ℕ) < q + 1 ∧ (q : ℕ) < p + 1 := by
    constructor <;> (rify; linarith [(hb e c h1 h2).1, (hb e c h1 h2).2, (hb e' c' h3 h4).1,
      (hb e' c' h3 h4).2])
  obtain rfl : p = q := Fin.ext (by omega)
  have hoff : branchOffset e c = branchOffset e' c' := by linarith
  have hcc : c = c' := by rw [← cos_branchOffset e hc, hoff, cos_branchOffset e' hc']
  subst hcc
  obtain rfl := branchOffset_injective hc hoff
  refine ⟨rfl, rfl, ?_⟩
  rw [← arg_planePart_sphereAngle (S.abs_branchCoord_lt_one (⟨i, p⟩, e) c) t,
    ← arg_planePart_sphereAngle (S.abs_branchCoord_lt_one (⟨i, p⟩, e) c) t', hv]

/-- A core point of moving time is a branch point. -/
theorem exists_branchPoint {i : Fin S.count} {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {p : Fin (S.chain i).pieces}
    (hp : |(S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1)
    (hc : |levelTime ((S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2))| ≤ 3 / 4) :
    ∃ e : Bool, ∃ t ∈ Ico 0 (2 * π), S.branchPoint (⟨i, p⟩, e)
      (levelTime ((S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2))) t = u := by
  set z := (u : EuclideanSpace ℝ (Fin 3)) 2
  set a := (S.chain i).level z - 2 * (p : ℝ) with ha
  set c := levelTime ((S.chain i).level z)
  have hcos : cos (π * a) = c := by
    rw [ha, show π * ((S.chain i).level z - 2 * (p : ℝ)) =
      π * (S.chain i).level z - (p : ℕ) * (2 * π) by ring, cos_sub_nat_mul_two_pi]
    rfl
  have hoff : timeOffset c = |a| := by rw [← hcos]; exact timeOffset_cos hp.le (hcos ▸ hc)
  have hne := (S.chain i).planePart_ne_zero (norm_eq_of_mem_sphere u) hp
  obtain ⟨k, hk⟩ := exists_reduceAngle (toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg
  refine ⟨decide (0 ≤ a), _, reduceAngle_mem
    (toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg, Subtype.ext ?_⟩
  have hbo : branchOffset (decide (0 ≤ a)) c = a := by
    rcases le_or_gt 0 a with h | h
    · simp [branchOffset, h, hoff, abs_of_nonneg h]
    · simp [branchOffset, not_le.2 h, hoff, abs_of_neg h]
  have hz : S.branchCoord (⟨i, p⟩, decide (0 ≤ a)) c = z := by
    have := (S.level_branchCoord (⟨i, p⟩, decide (0 ≤ a)) c)
    rw [show branchOffset (decide (0 ≤ a)) c = a from hbo] at this
    simp only [ha, MovieChain.level, owner] at this
    exact mul_left_cancel₀ (by positivity) (add_right_cancel (this.trans (add_sub_cancel _ _)))
  show sphereAngle _ _ = _
  rw [hz, hk]
  conv_rhs => rw [← sphereAngle_arg hne]
  simp only [sphereAngle, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rfl

/-- **Common core points at different points of the spheres are crossings of branches.** -/
theorem exists_crossing_of_point_eq {i j : Fin S.count}
    {u u' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : (S.chain i).point (u, 0) = (S.chain j).point (u', 0)) (hne : i ≠ j ∨ u ≠ u') :
    ∃ B B' : S.Branch, ∃ x ∈ S.branchCrossings B B', B.1.1 = i ∧ B'.1.1 = j ∧
      S.branchPoint B x.1 x.2.1 = u ∧ S.branchPoint B' x.1 x.2.2 = u' := by
  rcases S.point_eq_point h with ⟨hij, huu⟩ | ⟨p, q, hp, hq, hcc, hc⟩
  · exact absurd hne (by simp [hij, huu])
  set c := levelTime ((S.chain i).level ((u : EuclideanSpace ℝ (Fin 3)) 2))
  have habs : |c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨e, s, hs, hus⟩ := S.exists_branchPoint hp habs
  obtain ⟨e', t, ht, hut⟩ := S.exists_branchPoint hq (hcc ▸ habs)
  rw [← hcc] at hut
  refine ⟨(⟨i, p⟩, e), (⟨j, q⟩, e'), (c, s, t), ⟨⟨⟨by linarith [hc.1], by linarith [hc.2]⟩,
    hs, ht, ?_⟩, ?_⟩, rfl, rfl, hus, hut⟩
  · have h1 := S.point_branchPoint (⟨i, p⟩, e) habs (by linarith [hc.2]) s
    have h2 := S.point_branchPoint (⟨j, q⟩, e') habs (by linarith [hc.2]) t
    simp only [owner] at h1 h2
    rw [hus] at h1
    rw [hut] at h2
    rw [h1, h2] at h
    exact (Prod.ext_iff.1 h).1
  · by_contra hcon
    push Not at hcon
    obtain ⟨hB, hst⟩ := hcon
    have hij : i = j := congrArg (fun B : S.Branch => B.1.1) hB
    subst hij
    exact hne.elim (fun h => h rfl) fun h => h (by rw [← hus, ← hut, hB, show s = t from hst])

/-- **A crossing of branches is a common core point.** -/
theorem point_eq_of_crossing {B B' : S.Branch} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ S.branchCrossings B B') :
    (S.owner B).point (S.branchPoint B x.1 x.2.1, 0) =
      (S.owner B').point (S.branchPoint B' x.1 x.2.2, 0) := by
  obtain ⟨hc, -, -, he⟩ := hx.1
  have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  rw [S.point_branchPoint B habs (by linarith [hc.2]),
    S.point_branchPoint B' habs (by linarith [hc.2]), he, S.base_eq B.1.1 B'.1.1,
    S.slope_eq B.1.1 B'.1.1]

/-- The two points of a crossing of a chain with itself differ. -/
theorem branchPoint_ne_of_crossing {B B' : S.Branch} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ S.branchCrossings B B') (hB : B.1.1 = B'.1.1) :
    S.branchPoint B x.1 x.2.1 ≠ S.branchPoint B' x.1 x.2.2 := fun h => by
  obtain ⟨hc, hs, ht, -⟩ := hx.1
  have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  obtain ⟨h1, -, h3⟩ := S.branchPoint_inj hB habs habs h
  exact hx.2.elim (fun h => h h1) fun h => h (eq_of_angle_eq_of_mem_Ico hs ht h3)

/-- **Without triple points** of its branches a core passes at most twice through any point. -/
theorem HasNoTriple.encard_core_le_two {S : ChainSystem} (h : S.HasNoTriple) (i : Fin S.count)
    (y : EuclideanSpace ℝ (Fin 3) × ℝ) : {u | (S.chain i).point (u, 0) = y}.encard ≤ 2 := by
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨T, hsub, hT⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := encard_eq_three.1 (hT.trans (by norm_num))
  have hu : (S.chain i).point (u, 0) = y := hsub (by simp)
  have hv : (S.chain i).point (v, 0) = y := hsub (by simp)
  have hw : (S.chain i).point (w, 0) = y := hsub (by simp)
  obtain ⟨B, B', x, hx, hB, hB', hBu, hBv⟩ :=
    S.exists_crossing_of_point_eq (hu.trans hv.symm) (.inr huv)
  obtain ⟨C, C', z, hz, hC, hC', hCu, hCw⟩ :=
    S.exists_crossing_of_point_eq (hu.trans hw.symm) (.inr huw)
  have habs : ∀ {a : ℝ}, a ∈ Icc (-1 / 2 : ℝ) 0 → |a| ≤ 3 / 4 := fun ha =>
    abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨rfl, hcc, hang⟩ :=
    S.branchPoint_inj (hC.trans hB.symm) (habs hz.1.1) (habs hx.1.1) (hCu.trans hBu.symm)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
  have hbw : S.movie C x.1 x.2.1 = S.movie C' x.1 z.2.2 := by
    rw [← hcc, ← hz.1.2.2.2, show x.2.1 = z.2.1 - k * (2 * π) by linarith]
    exact (S.periodic_movie C z.1).sub_int_mul_eq k
  have hne : C ≠ B' ∨ (x.2.1 : Real.Angle) ≠ x.2.2 :=
    hx.2.imp_right fun h hh => h (eq_of_angle_eq_of_mem_Ico hx.1.2.1 hx.1.2.2.1 hh)
  refine h C B' C' x.1 x.2.1 x.2.2 z.2.2 (S.moving_of_crossing hx.1.1 hne hx.1.2.2.2) hne ?_ ?_
    hx.1.2.2.2 hbw
  · refine hz.2.imp_right fun h hh => h (eq_of_angle_eq_of_mem_Ico hz.1.2.1 hz.1.2.2.1 ?_)
    exact hang.trans hh
  · by_contra hcon
    push Not at hcon
    refine hvw ?_
    rw [← hBv, ← hCw, ← hcon.1, hcc]
    refine Subtype.ext ?_
    simp only [branchPoint, sphereAngle]
    rw [← Real.Angle.cos_coe x.2.2, ← Real.Angle.sin_coe x.2.2, hcon.2, Real.Angle.cos_coe,
      Real.Angle.sin_coe]

end ChainSystem

end Knot.AlexanderOne.Chain
