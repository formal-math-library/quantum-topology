/-
Twists of the standard surfaces about consecutive holes as official Dehn twists.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Surface.Wajnryb.Proofs.Relations.RoundBand

/-!
# Twists about consecutive holes

The standard surface of the proofs is the double of a disc with `g` holes in a row.  The
diffeomorphism `Canon.StandardSurface.twist` turns the upper sheet about the holes from the `i`-th
to before the `j`-th, by an angle that depends on the distance to the middle point of these holes.
It is an official Dehn twist, along an annular band that runs round the holes.

## Main definitions

* `Published2.Links.DehnTwist.planarProfile`: the angle function of the twist.

## Main results

* `Published2.Links.DehnTwist.standardTwist_eq`: the twist about the holes by `n` turns is the
  official twist by `-n` turns along the band, which runs clockwise.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DehnTwist

open Canon.StandardSurface Published2.DehnTwist

variable {g i j : ℕ}

/-- The middle strip of the band round the holes lies over the annulus that the twist turns. -/
private theorem roundRadius_half : roundRadius i j (1 / 2) = outerRadius i j ∧
    roundRadius i j (-(1 / 2)) = innerRadius i j := by
  obtain ⟨e1, e2⟩ := ringRadius_half
  constructor <;> simp only [roundRadius, e1, e2, middleRadius, innerRadius, outerRadius] <;> ring

/-- The angle function of the twist about the holes from the `i`-th to before the `j`-th. -/
def planarProfile (h : i < j) : Profile where
  toFun t := Real.smoothTransition ((roundRadius i j (3 * (t - 1 / 2)) ^ 2 - innerRadius i j ^ 2) /
    (outerRadius i j ^ 2 - innerRadius i j ^ 2))
  contDiff := by
    have := contDiff_ringRadius
    unfold roundRadius
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  monotone s t hst := by
    obtain ⟨h0, h1⟩ := radius_lt h
    have hr := strictMono_roundRadius (i := i) (j := j) |>.monotone
      (by linarith : 3 * (s - 1 / 2) ≤ 3 * (t - 1 / 2))
    have h2 := (roundRadius_mem h (3 * (s - 1 / 2))).1
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) (by nlinarith))
  eq_zero := ⟨1 / 3, by norm_num, fun t ht => by
    obtain ⟨h0, h1⟩ := radius_lt h
    have hr := strictMono_roundRadius (i := i) (j := j) |>.monotone
      (by linarith : 3 * (t - 1 / 2) ≤ -(1 / 2))
    rw [roundRadius_half.2] at hr
    have h2 := (roundRadius_mem h (3 * (t - 1 / 2))).1
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith))⟩
  eq_one := ⟨2 / 3, by norm_num, fun t ht => by
    obtain ⟨h0, h1⟩ := radius_lt h
    have hr := strictMono_roundRadius (i := i) (j := j) |>.monotone
      (by linarith : 1 / 2 ≤ 3 * (t - 1 / 2))
    rw [roundRadius_half.1] at hr
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 (by nlinarith))⟩

/-- **Twists about holes are Dehn twists.**  The twist of the standard surface about the holes from
the `i`-th to before the `j`-th by `n` turns is the official twist by `-n` turns along the annular
band that runs clockwise round these holes. -/
theorem standardTwist_eq (h : i < j) (hj : j ≤ g) (n : ℤ) :
    (twist g h hj n).toHomeomorph =
      (middleBand (isAnnularBand_holesBand h hj)).twist (planarProfile h) (-n) := by
  have he := isAnnularBand_holesBand (g := g) h hj
  refine AnnularBand.eq_twist (fun p => ?_) fun x hx => ?_
  · obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
    obtain ⟨v, rfl⟩ : ∃ v, u = 2 * Real.pi * v :=
      ⟨u / (2 * Real.pi), (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm⟩
    have hp : (planarProfile h).annulusTwist (-n) p =
        (Circle.exp (2 * Real.pi * (v - n * planarProfile h p.2)), p.2) := by
      refine Prod.ext ?_ rfl
      change p.1 * Circle.exp (2 * Real.pi * planarProfile h p.2) ^ (-n) = _
      rw [← hu, ← Circle.exp_intCast_mul, ← Circle.exp_add]
      congr 1
      push_cast
      ring
    rw [hp, middleBand_apply he,
      show p = (Circle.exp (2 * Real.pi * v), p.2) from Prod.ext hu.symm rfl, middleBand_apply he]
    refine (twist_eq_slide_holesBand h hj n _).trans ?_
    rw [Canon.Band.twist_apply he, Canon.Band.slide_apply he]
    refine congrArg _ (Prod.ext ?_ rfl)
    simp only [Canon.Band.shear, roundDefect]
    change _ = v - n * Real.smoothTransition _
    push_cast
    ring
  · refine twistMap_eq_self h n ?_
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨⟨v, s⟩, rfl⟩ := mem_range_holesBand h hcon.1 hcon.2.1.le hcon.2.2.le
    rw [plane_holesBand h hj, sqDist_roundPlane] at hcon
    obtain ⟨h0, h1⟩ := radius_lt h
    have hr := (roundRadius_mem h s).1
    have hs1 : -(1 / 2) < s := (strictMono_roundRadius (i := i) (j := j)).lt_iff_lt.1 <| by
      rw [roundRadius_half.2]
      exact lt_of_pow_lt_pow_left₀ 2 hr.le hcon.2.1
    have hs2 : s < 1 / 2 := (strictMono_roundRadius (i := i) (j := j)).lt_iff_lt.1 <| by
      rw [roundRadius_half.1]
      exact lt_of_pow_lt_pow_left₀ 2 (h0.trans h1).le hcon.2.2
    refine hx ⟨(Circle.exp (2 * Real.pi * v), ⟨1 / 2 + s / 3, by constructor <;> linarith⟩), ?_⟩
    exact (middleBand_apply he v _).trans (congrArg _ (Prod.ext rfl (by ring)))

end Published2.Links.DehnTwist
