/-
The planar twists of the standard surfaces as official Dehn twists.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.AnnularBand
import Canon.Surface.Wajnryb.Proofs.Relations.RoundBand

/-!
# The twists about the holes of the standard surfaces

The diffeomorphism `Canon.StandardSurface.twist` turns an annulus on the upper sheet of the standard
surface, about some consecutive holes, by `n` full turns.  It is the official Dehn twist along an
annular band about these holes.  The band runs clockwise, so the number of turns is `-n` there.

## Main definitions

* `Published2.Links.DehnTwist.holesClosedBand`: the official band.
* `Published2.Links.DehnTwist.holesProfile`: the angle function.

## Main results

* `Published2.Links.DehnTwist.standard_twist_eq`: the diffeomorphism.
* `Published2.Links.DehnTwist.twistMap_eq_twist`: the map under it.
-/

open Set
open scoped Manifold ContDiff
open Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand Profile)

variable {g i j : ℕ}

/-- The radii of the band at the ends of the middle strip are those of the annulus that turns. -/
theorem roundRadius_half : roundRadius i j (1 / 2) = outerRadius i j ∧
    roundRadius i j (-(1 / 2)) = innerRadius i j := by
  obtain ⟨e1, e2⟩ := ringRadius_half
  constructor
  · simp only [roundRadius, e1, middleRadius, innerRadius, outerRadius]
    ring
  · simp only [roundRadius, e2, middleRadius, innerRadius, outerRadius]
    ring

/-- The angle function of the twists about consecutive holes. -/
def holesProfile (h : i < j) : Profile where
  toFun t := Real.smoothTransition ((roundRadius i j (2 * t - 1) ^ 2 - innerRadius i j ^ 2) /
    (outerRadius i j ^ 2 - innerRadius i j ^ 2))
  contDiff := by
    have h1 : ContDiff ℝ ∞ (roundRadius i j) := contDiff_const.add contDiff_ringRadius
    exact Real.smoothTransition.contDiff.comp ((((h1.comp ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).pow 2).sub contDiff_const).div_const _)
  monotone s t hst := by
    obtain ⟨h0, h1⟩ := radius_lt h
    have h2 := strictMono_roundRadius (i := i) (j := j) |>.monotone
      (show 2 * s - 1 ≤ 2 * t - 1 by linarith)
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right
      (pow_le_pow_left₀ (roundRadius_mem h _).1.le h2 2) _) (by nlinarith))
  eq_zero := by
    obtain ⟨h0, h1⟩ := radius_lt h
    refine ⟨1 / 4, by norm_num, fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by nlinarith))⟩
    rw [← roundRadius_half.2]
    exact pow_le_pow_left₀ (roundRadius_mem h _).1.le (strictMono_roundRadius.monotone
      (by linarith)) 2
  eq_one := by
    obtain ⟨h0, h1⟩ := radius_lt h
    refine ⟨3 / 4, by norm_num, fun t ht => Real.smoothTransition.one_of_one_le
      ((one_le_div (by nlinarith)).2 (sub_le_sub_right ?_ _))⟩
    rw [← roundRadius_half.1]
    exact pow_le_pow_left₀ (roundRadius_mem h _).1.le (strictMono_roundRadius.monotone
      (by linarith)) 2

/-- The closed band about the holes from the `i`-th to before the `j`-th, as an official band. -/
def holesClosedBand (h : i < j) (hj : j ≤ g) : AnnularBand (𝓡 2) (Surface g) :=
  closedBand (isAnnularBand_holesBand h hj) (a := -1) (b := 1) (by norm_num)

/-- The closed band in the coordinates of the open band. -/
theorem holesClosedBand_apply (h : i < j) (hj : j ≤ g) (x : ℝ) (t : Icc (0 : ℝ) 1) :
    holesClosedBand h hj (Circle.exp (2 * Real.pi * x), t) = holesBand g i j (x, 2 * t - 1) :=
  (closedBand_apply _ _ x t).trans (congrArg _ (Prod.ext rfl (by ring)))

/-- The twist in the coordinates of the open band. -/
private theorem twistMap_holesBand (h : i < j) (hj : j ≤ g) (n : ℤ) (x : ℝ) (t : Icc (0 : ℝ) 1) :
    twistMap g i j n (holesBand g i j (x, 2 * t - 1)) =
      holesBand g i j (x - n * holesProfile h t, 2 * t - 1) := by
  set u : ℝ × ℝ := (x, 2 * t - 1)
  have hz : 0 < incl (holesBand g i j u) 2 := by
    simp [incl_holesBand h hj, profile_roundPlane_pos h hj u]
  rw [twistMap, if_pos hz, plane_holesBand h hj]
  refine congrArg (lift g true) ?_
  have hang : angle i j n (roundPlane i j u) = -(2 * Real.pi * -(n * holesProfile h t)) := by
    rw [angle, sqDist_roundPlane]
    show _ = -(2 * Real.pi * -(n * Real.smoothTransition _))
    ring
  simp only [turn, hang]
  simp only [roundPlane, Real.cos_neg, Real.sin_neg, u]
  rw [show 2 * Real.pi * (x - n * holesProfile h t) =
      2 * Real.pi * x + 2 * Real.pi * -(n * holesProfile h t) by ring, Real.cos_add, Real.sin_add]
  ext <;> simp <;> ring

/-- The points that the twist moves are on the closed band. -/
private theorem twistMap_of_notMem (h : i < j) (hj : j ≤ g) (n : ℤ) {p : Surface g}
    (hp : p ∉ range (holesClosedBand h hj)) : twistMap g i j n p = p := by
  refine twistMap_eq_self h n ?_
  by_contra! hcon
  obtain ⟨⟨x, s⟩, rfl⟩ := mem_range_holesBand h hcon.1 hcon.2.1.le hcon.2.2.le
  rw [plane_holesBand h hj, sqDist_roundPlane] at hcon
  have hpos := (roundRadius_mem h s).1.le
  obtain ⟨h0, h1⟩ := radius_lt h
  have h2 := lt_of_pow_lt_pow_left₀ 2 hpos hcon.2.1
  have h3 := lt_of_pow_lt_pow_left₀ 2 (h0.trans h1).le hcon.2.2
  rw [← roundRadius_half.2, strictMono_roundRadius.lt_iff_lt] at h2
  rw [← roundRadius_half.1, strictMono_roundRadius.lt_iff_lt] at h3
  refine hp ⟨(Circle.exp (2 * Real.pi * x), ⟨(s + 1) / 2, by linarith, by linarith⟩), ?_⟩
  rw [holesClosedBand_apply]
  exact congrArg _ (Prod.ext rfl (by ring))

/-- **The planar twists are official Dehn twists.**  The diffeomorphism of the standard surface of
genus `g` that turns an annulus of the upper sheet about the holes from the `i`-th to before the
`j`-th by `n` turns is the official Dehn twist along the closed band about these holes. -/
theorem standard_twist_eq (h : i < j) (hj : j ≤ g) (n : ℤ) :
    (Canon.StandardSurface.twist g h hj n).toHomeomorph =
      (holesClosedBand h hj).twist (holesProfile h) (-n) := by
  refine AnnularBand.eq_twist (fun p => ?_) fun p hp => twistMap_of_notMem h hj n hp
  obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
  obtain ⟨x, rfl⟩ : ∃ x, u = 2 * Real.pi * x := ⟨u / (2 * Real.pi), by field_simp⟩
  obtain ⟨z, t⟩ := p
  obtain rfl : Circle.exp (2 * Real.pi * x) = z := hu
  show twistMap g i j n _ = _
  rw [holesClosedBand_apply, twistMap_holesBand h hj, ← holesClosedBand_apply h hj]
  refine congrArg _ (Prod.ext ?_ rfl)
  show Circle.exp _ = Circle.exp _ * Circle.exp (2 * Real.pi * holesProfile h t) ^ (-n)
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
  congr 1
  push_cast
  ring

/-- The map under this diffeomorphism is the official Dehn twist. -/
theorem twistMap_eq_twist (h : i < j) (hj : j ≤ g) (n : ℤ) :
    twistMap g i j n = (holesClosedBand h hj).twist (holesProfile h) (-n) :=
  congrArg DFunLike.coe (standard_twist_eq h hj n)

end Published2.Links.DehnTwist
