/-
The twists about the holes of the standard surface are powers of Dehn twists.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.Links2.Proofs.DehnTwist.Power
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LetterBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.MarkedTwists
import Canon.Surface.Wajnryb.Proofs.Relations.LeftTwists

/-!
# The twists about the holes of the standard surface

`Canon.StandardSurface.holeTwistMarked` is a diffeomorphism of the standard surface of genus `g`
that fixes the base point, the twist by `n` turns about one of the holes.  It is the official twist
along an annular band round the hole, and its mapping class is the `n`-th power of a Dehn twist
about the core of this band.

## Main results

* `Published2.Links.HoleTwist.twist_eq`: the twist is the official twist along the band.
* `Published2.Links.HoleTwist.exists_zpow_holeTwistMarked`: its mapping class.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HoleTwist

open Canon Canon.StandardSurface HandlebodyProfile RegularFunction
open Published2.DehnTwist (AnnularBand Profile)
open Published2.Links.DehnTwist (middleBand middleBand_apply)
open Canon.Skein.Torus (planeOrientation planeManifoldOrientation)

variable {g k : ℕ}

/-- The ring round a hole turns clockwise: it reverses the orientation. -/
theorem isOrientationPreserving_holeRing (hk : k < g) :
    IsOrientationPreserving planeManifoldOrientation (-StandardCollar.orientation g)
      (holeRing g k) := by
  have hb := isAnnularBand_holeRing hk
  have hp : ringPlane k (0, 0) = (3 * (k : ℝ) + 3 / 2, 0) := by
    simp [ringPlane, ringRadius, holeAbscissa]; ring
  have hz : 0 < incl (holeRing g k (0, 0)) 2 := by
    simp [incl_holeRing hk, profile_ringPlane_pos hk]
  have hflat : profile g =ᶠ[𝓝 (incl (holeRing g k (0, 0)))] fun _ => edge := by
    have hF : ∀ j, 1 / 2 < factor g j (incl (holeRing g k (0, 0))) := fun j => by
      have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      rw [incl_holeRing hk, hp]
      rcases j with _ | i
      · simp [factor]; nlinarith
      · have h1 : (1 : ℝ) / 4 ≤ (((i : ℕ) : ℝ) - k + 1 / 2) ^ 2 := by
          rcases Nat.lt_or_ge (i : ℕ) k with h | h
          · have : ((i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
            nlinarith
          · have : (k : ℝ) ≤ (i : ℕ) := by exact_mod_cast h
            nlinarith
        simp [factor]
        nlinarith
    filter_upwards [eventually_all.2 fun j => ((contDiff_factor g j).continuous.continuousAt
      ).eventually (eventually_gt_nhds (hF j))] with a ha
    exact profile_eq_edge fun j => (ha j).le
  have h : PreservesOrientationAt planeManifoldOrientation (-StandardCollar.orientation g)
      (holeRing g k) (0, 0) := by
    refine (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_plane hz hflat)
      ).of_comp_left ?_
      (contMDiff_plane.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation (-planeOrientation)
    rw [differential, mfderiv_eq_fderiv,
      show plane ∘ holeRing g k = ringPlane k from funext (plane_holeRing hk)]
    exact preservesOrientation_neg_of_det_neg (det_fderiv_ringPlane k _)
  exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hb.contMDiff.of_le (by simp)) y) (fun y _ => hb.bijective_mfderiv y)
    (mem_univ _) h (mem_univ q)

/-- The angle function of the twists about the holes. -/
def holeProfile : Profile where
  toFun t := Real.smoothTransition
    ((ringRadius (3 * (t - 1 / 2)) ^ 2 - (5 / 4) ^ 2) / ((7 / 4) ^ 2 - (5 / 4) ^ 2))
  contDiff := Real.smoothTransition.contDiff.comp
    ((((contDiff_ringRadius.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2).sub
      contDiff_const).div_const _)
  monotone s t h := Real.smoothTransition.monotone (by
    have h1 := strictMono_ringRadius.monotone (show 3 * (s - 1 / 2) ≤ 3 * (t - 1 / 2) by linarith)
    have h2 := (ringRadius_mem (3 * (s - 1 / 2))).1
    gcongr)
  eq_zero := ⟨1 / 3, by norm_num, fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have h1 := strictMono_ringRadius.monotone (show 3 * (t - 1 / 2) ≤ -(1 / 2) by linarith)
    have h2 := (ringRadius_mem (3 * (t - 1 / 2))).1
    rw [ringRadius_half.2] at h1
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))⟩
  eq_one := ⟨2 / 3, by norm_num, fun t ht => Real.smoothTransition.one_of_one_le (by
    have h1 := strictMono_ringRadius.monotone (show 1 / 2 ≤ 3 * (t - 1 / 2) by linarith)
    rw [ringRadius_half.1] at h1
    rw [one_le_div (by norm_num)]
    nlinarith)⟩

/-- The twist about a hole is the official twist along the ring round it. -/
theorem twist_eq (hk : k < g) (n : ℤ) :
    (twist g k.lt_succ_self hk n).toHomeomorph =
      (middleBand (isAnnularBand_holeRing hk)).twist holeProfile n := by
  have he := isAnnularBand_holeRing hk
  have key : ∀ q : ℝ × ℝ, twist g k.lt_succ_self hk n (holeRing g k q) =
      holeRing g k (q.1 + n * holeProfile (q.2 / 3 + 1 / 2), q.2) := fun q => by
    rw [twist_eq_slide_holeRing, Band.twist_apply he, Band.slide_apply he]
    refine congrArg _ (Prod.ext ?_ rfl)
    show q.1 + n * Band.step q.2 + ringDefect n q.2 = q.1 + n * Real.smoothTransition _
    rw [ringDefect, show 3 * (q.2 / 3 + 1 / 2 - 1 / 2) = q.2 by ring]
    ring
  refine AnnularBand.eq_twist (fun p => ?_) fun x hx => ?_
  · obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
    have hp : p = (Circle.exp (2 * Real.pi * (u / (2 * Real.pi))), p.2) := Prod.ext
      (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]) rfl
    set x := u / (2 * Real.pi)
    have h : holeProfile.annulusTwist n (Circle.exp (2 * Real.pi * x), p.2) =
        (Circle.exp (2 * Real.pi * (x + n * holeProfile p.2)), p.2) := by
      refine Prod.ext ?_ rfl
      change Circle.exp (2 * Real.pi * x) * Circle.exp (2 * Real.pi * holeProfile p.2) ^ n = _
      rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
      congr 1
      ring
    rw [hp, h, middleBand_apply, middleBand_apply]
    refine (key _).trans ?_
    congr 3
    ring_nf
  · show twist g k.lt_succ_self hk n x = x
    by_cases hx' : x ∈ range (holeRing g k)
    · obtain ⟨q, rfl⟩ := hx'
      have hq : q.2 ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hq => hx
        ⟨(Circle.exp (2 * Real.pi * q.1), ⟨q.2 / 3 + 1 / 2, by linarith [hq.1],
          by linarith [hq.2]⟩), (middleBand_apply he _ _).trans (congrArg _ (Prod.ext rfl
            (show 3 * (q.2 / 3 + 1 / 2 - 1 / 2) = q.2 by ring)))⟩
      rw [twist_eq_slide_holeRing, Band.twist_apply_of_notMem_Icc he n hq, Band.slide_apply he,
        ringDefect_eq_zero n hq, add_zero]
    · rw [twist_eq_slide_holeRing, Band.twist_of_notMem hx', Band.slide_of_notMem hx']

/-- The ring round a hole misses the base point. -/
theorem disjoint_middleBand (hk : k < g) :
    Disjoint (range (middleBand (isAnnularBand_holeRing hk))) {base g} := by
  refine disjoint_singleton_right.2 fun ⟨p, hp⟩ => ?_
  obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
  have h := middleBand_apply (isAnnularBand_holeRing hk) (u / (2 * Real.pi)) p.2
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu] at h
  exact holeRing_mem hk _ (Finset.mem_coe.2 (Finset.mem_singleton.2 (h.symm.trans hp)))

/-- **The twists about the holes of the standard surface are the powers of a Dehn twist.**  On the
standard surface of genus `g` with its base point marked, the mapping class of the twist of the
proofs about the `k`-th hole by `n` turns is the `n`-th power of the left-handed Dehn twist about
the circle round this hole. -/
theorem exists_zpow_holeTwistMarked (hk : k < g) :
    ∃ φ : _root_.Surface.Mod (leftOrientation g) {base g},
      _root_.Surface.IsPositiveDehnTwist (leftOrientation g) {base g}
        (Band.core (holeRing g k)) φ ∧
      ∀ n : ℤ, ∃ F : _root_.Surface.diffeoGroup (leftOrientation g) {base g},
        (F : Surface g ≃ₜ Surface g) = (holeTwistMarked g hk n : Surface g ≃ₜ Surface g) ∧
          (QuotientGroup.mk F : _root_.Surface.Mod (leftOrientation g) {base g}) = φ ^ n := by
  have he := isAnnularBand_holeRing hk
  have hP := disjoint_middleBand hk
  have ho : (_root_.Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves
      (-leftOrientation g) (middleBand he) := by
    obtain ⟨b, -, -, hb, h⟩ := _root_.Surface.exists_annulus_of_band (-leftOrientation g) he (by
      rw [Manifold.Orientation.toOther_neg, toOther_leftOrientation]
      exact isOrientationPreserving_holeRing hk)
    convert hb using 1
    funext p
    obtain ⟨u, hu⟩ := Circle.exp_surjective p.1
    have hp : p = (Circle.exp (2 * Real.pi * (u / (2 * Real.pi))), p.2) := Prod.ext
      (by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hu]) rfl
    rw [hp, h, middleBand_apply]
  rw [Published2.Links.DehnTwist.core_eq_range_core he]
  exact ⟨_, DehnTwistPower.isPositiveDehnTwist_twistClass _ _ hP ho, fun n =>
    ⟨(middleBand he).twistDiffeo _ hP holeProfile n, (twist_eq hk n).symm,
      ((middleBand he).mk_twistDiffeo _ hP holeProfile n).trans
        (DehnTwistPower.twistClass_eq_zpow _ _ hP n)⟩⟩

end Published2.Links.HoleTwist
