/-
Half turns of consecutive holes of the standard surfaces as official half twists.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.HolesTwist
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandImage
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnDiffeo
import Canon.Published2.SurfaceHalfTwist

/-!
# Half turns of consecutive holes

The standard surface of genus `g` lies over a disc with `g` holes in a row.  The diffeomorphism
`Canon.StandardSurface.holesTurnDiffeo` turns the part of the surface over a disc about some
consecutive holes by `n` half turns.  For `n = 1` it is an official half twist along two bands, one
on the upper and one on the lower sheet; in general it is the `n`-th power of this half twist.

## Main definitions

* `Published2.Links.SurfaceHalfTwist.turnBand`: the two bands.
* `Published2.Links.SurfaceHalfTwist.turnProfile`: the angle function.

## Main results

* `Published2.Links.SurfaceHalfTwist.isHalfTwist_holesTurnDiffeo`: one half turn is a half twist.
* `Published2.Links.SurfaceHalfTwist.holesTurnDiffeo_eq_zpow`: `n` half turns.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open Canon Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction

noncomputable section

namespace Published2.Links.SurfaceHalfTwist

open Published2.DehnTwist (AnnularBand Profile)
open Published2.SurfaceHalfTwist Published2.Links.DehnTwist

variable {g i j : ℕ}

/-- The radii of the turned disc lie between those of the band about the holes. -/
private theorem radius_bounds : innerRadius i j < holesInner i j ∧
    holesOuter i j < roundRadius i j 0 := by
  constructor
  · simp only [innerRadius, holesInner]
    linarith
  · simp only [roundRadius, ringRadius, middleRadius, innerRadius, outerRadius, holesOuter]
    norm_num
    linarith

/-- The share of a half turn at the height `t`, which decreases with the radius. -/
def turnProfile (h : i < j) : Profile where
  toFun t := 1 - Real.smoothTransition ((roundRadius i j (1 / 2 - t) ^ 2 - holesInner i j ^ 2) /
    (holesOuter i j ^ 2 - holesInner i j ^ 2))
  contDiff := by
    have h1 : ContDiff ℝ ∞ (roundRadius i j) := contDiff_const.add contDiff_ringRadius
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((((h1.comp
      (contDiff_const.sub contDiff_id)).pow 2).sub contDiff_const).div_const _))
  monotone s t hst := by
    obtain ⟨h0, h1⟩ := holesRadius_lt h
    have h2 := strictMono_roundRadius (i := i) (j := j) |>.monotone
      (show 1 / 2 - t ≤ 1 / 2 - s by linarith)
    exact sub_le_sub_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right (pow_le_pow_left₀ (roundRadius_mem h _).1.le h2 2) _) (by nlinarith))) _
  eq_zero := by
    obtain ⟨h0, h1⟩ := holesRadius_lt h
    refine ⟨1 / 2, by norm_num, fun t ht => sub_eq_zero.2 (Real.smoothTransition.one_of_one_le
      ((one_le_div (by nlinarith)).2 (sub_le_sub_right ?_ _))).symm⟩
    exact pow_le_pow_left₀ (h0.trans h1).le (radius_bounds.2.le.trans
      (strictMono_roundRadius.monotone (by linarith))) 2
  eq_one := by
    obtain ⟨h0, h1⟩ := holesRadius_lt h
    have hc : Continuous (roundRadius i j) :=
      (contDiff_const.add contDiff_ringRadius : ContDiff ℝ ∞ (roundRadius i j)).continuous
    obtain ⟨s, hs, hr⟩ := (hc.continuousAt.eventually (eventually_lt_nhds
      (show roundRadius i j (-(1 / 2)) < holesInner i j from
        roundRadius_half.2.trans_lt radius_bounds.1))).exists_gt
    refine ⟨1 / 2 - s, by linarith, fun t ht => ?_⟩
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2
      (pow_le_pow_left₀ (roundRadius_mem h _).1.le ((strictMono_roundRadius.monotone
        (by linarith)).trans hr.le) 2)) (by nlinarith)), sub_zero]

/-- The open band on the upper sheet, run through counterclockwise and towards the holes. -/
private theorem isAnnularBand_upper (h : i < j) (hj : j ≤ g) :
    IsAnnularBand (𝓡 2) fun q => holesBand g i j (-q) :=
  (isAnnularBand_holesBand h hj).comp_neg

/-- Its reflection on the lower sheet. -/
private theorem isAnnularBand_lower (h : i < j) (hj : j ≤ g) :
    IsAnnularBand (𝓡 2) fun q => mirror g (holesBand g i j (-q)) :=
  (isAnnularBand_upper h hj).comp_diffeomorphism (φ := (mirrorDiffeo g).toHomeomorph)
    ⟨(mirrorDiffeo g).contMDiff, (mirrorDiffeo g).symm.contMDiff⟩

/-- The two bands about the holes from the `i`-th to before the `j`-th, on the upper and on the
lower sheet. -/
def turnBand (h : i < j) (hj : j ≤ g) : Fin 2 → AnnularBand (𝓡 2) (Surface g) :=
  ![closedBand (isAnnularBand_upper h hj) (neg_lt_self one_half_pos),
    closedBand (isAnnularBand_lower h hj) (neg_lt_self one_half_pos)]

/-- The upper band in the coordinates of the plane band. -/
private theorem turnBand_zero (h : i < j) (hj : j ≤ g) (x : ℝ) (t : Icc (0 : ℝ) 1) :
    turnBand h hj 0 (Circle.exp (2 * Real.pi * x), t) = holesBand g i j (-x, 1 / 2 - t) :=
  (closedBand_apply (isAnnularBand_upper h hj) (neg_lt_self one_half_pos) x t).trans
    (congrArg (holesBand g i j)
      (Prod.ext rfl (show -(-(1 / 2) + (t : ℝ) * (1 / 2 - -(1 / 2))) = 1 / 2 - t by ring)))

/-- The lower band is the reflection of the upper one. -/
private theorem turnBand_one (h : i < j) (hj : j ≤ g) (p : Circle × Icc (0 : ℝ) 1) :
    turnBand h hj 1 p = mirror g (turnBand h hj 0 p) := by
  obtain ⟨z, t⟩ := p
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  obtain ⟨x, rfl⟩ : ∃ x, u = 2 * Real.pi * x := ⟨u / (2 * Real.pi), by field_simp⟩
  have h2 : -(1 / 2 : ℝ) < 1 / 2 := neg_lt_self one_half_pos
  exact (closedBand_apply (isAnnularBand_lower h hj) h2 x t).trans
    (congrArg (mirror g) (closedBand_apply (isAnnularBand_upper h hj) h2 x t).symm)

/-- The points of the upper band are on the upper sheet, at the distance from the middle of the
holes that belongs to their height. -/
private theorem turnBand_zero_mem (h : i < j) (hj : j ≤ g) (p : Circle × Icc (0 : ℝ) 1) :
    0 < incl (turnBand h hj 0 p) 2 ∧
      sqDist i j (plane (turnBand h hj 0 p)) = roundRadius i j (1 / 2 - p.2) ^ 2 := by
  obtain ⟨z, t⟩ := p
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  obtain ⟨x, rfl⟩ : ∃ x, u = 2 * Real.pi * x := ⟨u / (2 * Real.pi), by field_simp⟩
  rw [turnBand_zero, plane_holesBand h hj, sqDist_roundPlane]
  exact ⟨by simp [incl_holesBand h hj, profile_roundPlane_pos h hj], rfl⟩

/-- The turn seen from above. -/
private theorem plane_holesTurnDiffeo (h : i < j) (hj : j ≤ g) (n : ℤ) (p : Surface g) :
    plane (holesTurnDiffeo g h hj n p) = holesTurn i j n (plane p) := by
  simp [plane, incl_holesTurnDiffeo]

/-- The turn in the coordinates of the upper band. -/
private theorem holesTurnDiffeo_turnBand_zero (h : i < j) (hj : j ≤ g) (z : Circle)
    (t : Icc (0 : ℝ) 1) : holesTurnDiffeo g h hj 1 (turnBand h hj 0 (z, t)) =
      turnBand h hj 0 (z * Circle.exp (Real.pi * turnProfile h t), t) := by
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z
  obtain ⟨x, rfl⟩ : ∃ x, u = 2 * Real.pi * x := ⟨u / (2 * Real.pi), by field_simp⟩
  have hz := (turnBand_zero_mem h hj (Circle.exp (2 * Real.pi * x), t)).1
  have hang : holesAngle i j 1 (roundPlane i j (-x, 1 / 2 - t)) = Real.pi * turnProfile h t := by
    rw [holesAngle, sqDist_roundPlane]
    simp [turnProfile]
  rw [← Circle.exp_add, show 2 * Real.pi * x + Real.pi * turnProfile h t =
      2 * Real.pi * (x + turnProfile h t / 2) by ring, turnBand_zero h hj (x + _),
    ← lift_plane (b := true) (p := holesTurnDiffeo g h hj 1 _)
      (by simpa [sign, incl_holesTurnDiffeo] using hz.le), plane_holesTurnDiffeo, turnBand_zero,
    plane_holesBand h hj, holesBand]
  refine congrArg (lift g true) ?_
  rw [holesTurn, hang]
  simp only [roundPlane, mul_neg, Real.cos_neg, Real.sin_neg, neg_neg, add_sub_cancel_left]
  rw [show 2 * Real.pi * (x + turnProfile h t / 2) =
    2 * Real.pi * x + Real.pi * turnProfile h t by ring, Real.cos_add, Real.sin_add]
  ext <;> simp <;> ring

/-- The turn commutes with the reflection in the horizontal plane. -/
private theorem holesTurnDiffeo_mirror (h : i < j) (hj : j ≤ g) (n : ℤ) (p : Surface g) :
    holesTurnDiffeo g h hj n (mirror g p) = mirror g (holesTurnDiffeo g h hj n p) :=
  isEmbedding_incl.injective (by simp [incl_holesTurnDiffeo, incl_mirror, plane])

/-- **`n` half turns are the `n`-th power of one half turn.** -/
theorem holesTurnDiffeo_eq_zpow (h : i < j) (hj : j ≤ g) (n : ℤ) :
    (holesTurnDiffeo g h hj n).toHomeomorph = (holesTurnDiffeo g h hj 1).toHomeomorph ^ n := by
  let φ : Multiplicative ℤ →* (Surface g ≃ₜ Surface g) :=
    MonoidHom.mk' (fun m => (holesTurnDiffeo g h hj m.toAdd).toHomeomorph) fun a b =>
      Homeomorph.ext fun p => isEmbedding_incl.injective (by
        show incl (holesTurnDiffeo g h hj (a.toAdd + b.toAdd) p) =
          incl (holesTurnDiffeo g h hj a.toAdd (holesTurnDiffeo g h hj b.toAdd p))
        simp [incl_holesTurnDiffeo, plane_holesTurnDiffeo, holesTurn_holesTurn])
  have h1 := φ.map_zpow (Multiplicative.ofAdd 1) n
  rwa [← ofAdd_zsmul, smul_eq_mul, mul_one] at h1

/-- The distance of a point of the bands from the middle of the holes belongs to its height. -/
private theorem sqDist_turnBand (h : i < j) (hj : j ≤ g) (k : Fin 2) (p : Circle × Icc (0 : ℝ) 1) :
    sqDist i j (plane (turnBand h hj k p)) = roundRadius i j (1 / 2 - p.2) ^ 2 := by
  rw [← (turnBand_zero_mem h hj p).2]
  fin_cases k
  · rfl
  · show sqDist i j (plane (turnBand h hj 1 p)) = _
    rw [turnBand_one]
    simp [plane, incl_mirror]

/-- Every point over the annulus between the inner and the outer radius is on one of the bands. -/
private theorem exists_turnBand_eq (h : i < j) (hj : j ≤ g) {p : Surface g}
    (h₀ : innerRadius i j ^ 2 ≤ sqDist i j (plane p))
    (h₁ : sqDist i j (plane p) ≤ outerRadius i j ^ 2) : ∃ k q, turnBand h hj k q = p := by
  have key : ∀ p : Surface g, innerRadius i j ^ 2 ≤ sqDist i j (plane p) →
      sqDist i j (plane p) ≤ outerRadius i j ^ 2 → 0 < incl p 2 → ∃ q, turnBand h hj 0 q = p := by
    intro p h₀ h₁ hp
    obtain ⟨⟨x, s⟩, rfl⟩ := mem_range_holesBand h hp h₀ h₁
    obtain ⟨h2, h3⟩ := radius_lt h
    rw [plane_holesBand h hj, sqDist_roundPlane] at h₀ h₁
    have hpos := (roundRadius_mem h s).1.le
    have h4 := (pow_le_pow_iff_left₀ h2.le hpos two_ne_zero).1 h₀
    have h5 := (pow_le_pow_iff_left₀ hpos (h2.trans h3).le two_ne_zero).1 h₁
    rw [← roundRadius_half.2, strictMono_roundRadius.le_iff_le] at h4
    rw [← roundRadius_half.1, strictMono_roundRadius.le_iff_le] at h5
    refine ⟨(Circle.exp (2 * Real.pi * -x), ⟨1 / 2 - s, by linarith, by linarith⟩), ?_⟩
    rw [turnBand_zero, neg_neg, sub_sub_cancel]
  have hne : incl p 2 ≠ 0 := fun h0 => by
    have h2 := profile_pos_of_annulus h hj h₀ h₁
    rw [profile_congr (q' := incl p) (by simp [plane]) (by simp [plane]), ← sq_height p, h0] at h2
    simp at h2
  rcases hne.lt_or_gt with hp | hp
  · obtain ⟨q, hq⟩ := key (mirror g p) h₀ h₁ (by simpa [incl_mirror] using hp)
    exact ⟨1, q, by rw [turnBand_one, hq, mirror_mirror]⟩
  · exact ⟨0, key p h₀ h₁ hp⟩

/-- **One half turn of consecutive holes is an official half twist** along the two bands.  The piece
that it turns is the part of the surface over the disc about the holes within the bands. -/
theorem isHalfTwist_holesTurnDiffeo (h : i < j) (hj : j ≤ g) :
    IsHalfTwist (turnBand h hj) (turnProfile h)
      {p | sqDist i j (plane p) ≤ innerRadius i j ^ 2}
      (holesTurnDiffeo g h hj 1).toHomeomorph := by
  obtain ⟨h0, h1⟩ := radius_lt h
  have hmem : ∀ k z t, turnBand h hj k (z, t) ∈ {p | sqDist i j (plane p) ≤ innerRadius i j ^ 2} ↔
      t = 1 := fun k z t => by
    rw [mem_ofPred_eq, sqDist_turnBand, pow_le_pow_iff_left₀ (roundRadius_mem h _).1.le h0.le
      two_ne_zero, ← roundRadius_half.2, strictMono_roundRadius.le_iff_le]
    exact ⟨fun ht => Subtype.ext (le_antisymm t.2.2 (by simpa using by linarith)), fun ht => by
      rw [ht, Icc.coe_one]; norm_num⟩
  refine ⟨inferInstance, ?_, hmem, fun x hx => ?_, fun k z t => ?_, fun x hx => ?_,
    fun x hx hb => ?_⟩
  · have hd (p q : Circle × Icc (0 : ℝ) 1) : turnBand h hj 0 p ≠ turnBand h hj 1 q := by
      intro e
      have h2 := (turnBand_zero_mem h hj p).1
      rw [e, turnBand_one, incl_mirror] at h2
      have h3 := (turnBand_zero_mem h hj q).1
      simp at h2
      linarith
    intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    fin_cases k <;> fin_cases l
    exacts [hkl rfl, hd p q hq.symm, hd q p hq, hkl rfl]
  · have hc : Continuous fun p : Surface g => sqDist i j (plane p) := by
      have := continuous_plane (g := g)
      unfold sqDist
      fun_prop
    have hx' : sqDist i j (plane x) = innerRadius i j ^ 2 :=
      frontier_le_subset_eq hc continuous_const hx
    obtain ⟨k, ⟨z, t⟩, rfl⟩ := exists_turnBand_eq h hj hx'.ge
      (hx'.le.trans (pow_le_pow_left₀ h0.le h1.le 2))
    obtain rfl := (hmem k z t).1 hx'.le
    exact mem_iUnion.2 ⟨k, z, rfl⟩
  · fin_cases k
    · exact holesTurnDiffeo_turnBand_zero h hj z t
    · show holesTurnDiffeo g h hj 1 (turnBand h hj 1 (z, t)) = turnBand h hj 1 _
      rw [turnBand_one, holesTurnDiffeo_mirror, holesTurnDiffeo_turnBand_zero, ← turnBand_one]
  · have hx' : sqDist i j (plane x) ≤ holesInner i j ^ 2 :=
      le_trans hx (pow_le_pow_left₀ h0.le radius_bounds.1.le 2)
    refine isEmbedding_incl.injective ?_
    show incl (holesTurnDiffeo g h hj 1 (holesTurnDiffeo g h hj 1 x)) = _
    rw [incl_holesTurnDiffeo, plane_holesTurnDiffeo, holesTurn_of_le h (by rwa [sqDist_holesTurn]),
      holesTurn_of_le h hx']
    ext l
    fin_cases l <;> simp [plane, incl_holesTurnDiffeo]
  · refine holesTurnDiffeo_eq_self h hj 1 ?_
    by_contra! hlt
    obtain ⟨h2, h3⟩ := holesRadius_lt h
    obtain ⟨k, q, rfl⟩ := exists_turnBand_eq h hj (le_of_not_ge hx) (hlt.le.trans
      (pow_le_pow_left₀ (h2.trans h3).le (by simp only [holesOuter, outerRadius]; linarith) 2))
    exact hb k ⟨q, rfl⟩

end Published2.Links.SurfaceHalfTwist

end
