/-
The change of planar coordinates from the reference configuration to the standard handlebody.
-/
import Canon.Lemmas.Manifold3.TunnelFilling.ReferenceEdge
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.GenusBound.SpunDomainProfile

/-!
# From the reference domain to the disc with standard holes

The planar domain of the reference configuration with `t` tunnels becomes the disc with the
`t + 1` holes of the standard handlebody under a map `(x, y) ↦ (x, g (x, y))`: on each vertical
line the squared coordinate `s = y²` is moved by a fractional linear map which fixes `0` and
`1 - x²` and carries the edge of the reference domain to the edge of the hole.

## Main results

* `Manifold3.TunnelFilling.exists_planar_change`: the change of coordinates, and the comparison
  of the two defining functions.
-/

open scoped ContDiff Topology
open Set Filter Surface.StandardModel

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3.TunnelFilling

open _root_.Manifold3.TunnelFilling
open FurtherProofs.RationalSurgery

variable {t : ℕ}

/-- Over the open unit interval the holes stay below the unit circle. -/
theorem holeEdge_lt {x : ℝ} (h : x ^ 2 < 1) : holeEdge t x < 1 - x ^ 2 := by
  rcases lt_or_ge (holeEdge t x) 0 with h0 | h0
  · linarith
  obtain ⟨j, hj, hje⟩ := exists_of_holeEdge_nonneg h0
  have hr := rad_pos t
  have hr3 := rad_le t
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_centre_le j)
  obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' hj hr.le
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * rad t - x by linarith)
    (show 0 ≤ 1 - 2 * rad t + x by linarith), sq_nonneg (x - centre t j)]

/-- The fractional linear maps of the vertical lines: the rate `μ` of the map
`s ↦ (1 + (1 - x²) μ) s / (1 + μ s)` which carries the edge to the hole. -/
theorem exists_edgeRate (t : ℕ) : ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧
    (∀ x, 0 < 1 + (1 - x ^ 2) * μ x) ∧
    ∀ x, (innerEdge t x < 0 → holeEdge t x < 0) ∧ (0 ≤ innerEdge t x →
      innerEdge t x * (1 + (1 - x ^ 2) * μ x) = holeEdge t x * (1 + μ x * innerEdge t x)) := by
  obtain ⟨q, hq, hqpos, hqe⟩ := exists_holeEdge_eq_mul t
  have hd : 0 < (1 - rad t) ^ 2 - Manifold3.TunnelFilling.inner t ^ 2 := by
    have := pow_lt_pow_left₀ (show Manifold3.TunnelFilling.inner t < 1 - rad t by
      unfold Manifold3.TunnelFilling.inner; linarith [rad_pos t]) (inner_pos t).le two_ne_zero
    linarith
  set χ : ℝ → ℝ := fun x =>
    1 - Real.smoothTransition ((x ^ 2 - Manifold3.TunnelFilling.inner t ^ 2) /
        ((1 - rad t) ^ 2 - Manifold3.TunnelFilling.inner t ^ 2))
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _))
  have hχ0 : ∀ x, (1 - rad t) ^ 2 ≤ x ^ 2 → χ x = 0 := fun x hx => by
    simp only [χ]
    rw [Real.smoothTransition.one_of_one_le, sub_self]
    rw [one_le_div hd]
    linarith
  have hχ1 : ∀ x, x ^ 2 ≤ Manifold3.TunnelFilling.inner t ^ 2 → χ x = 1 := fun x hx => by
    simp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
      sub_zero]
  have hr : (1 - rad t) ^ 2 < 1 := by nlinarith [rad_pos t, rad_le t]
  refine ⟨fun x => χ x * (q x - 1) / (1 - x ^ 2 - holeEdge t x), ?_,
    fun x => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge (x ^ 2) 1 with hx | hx
    · exact ((hχ.contDiffAt.mul (hq.contDiffAt.sub contDiffAt_const)).div
        ((contDiff_const.sub (contDiff_id.pow 2)).sub (contDiff_holeEdge t)).contDiffAt
        (sub_pos.2 (holeEdge_lt hx)).ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_pow 2).continuousAt (x := x)).eventually
        (eventually_gt_nhds (hr.trans_le hx))] with y hy
      rw [hχ0 y hy.le, zero_mul, zero_div]
  · simp only
    rcases lt_or_ge (x ^ 2) 1 with hx | hx
    · have hU := sub_pos.2 (holeEdge_lt (t := t) hx)
      have hmix : 1 + (1 - x ^ 2) * (χ x * (q x - 1) / (1 - x ^ 2 - holeEdge t x)) =
          (1 - χ x) + χ x * (q x * (1 - x ^ 2 - innerEdge t x) /
            (1 - x ^ 2 - holeEdge t x)) := by
        field_simp
        rw [hqe x]
        ring
      have h0 : 0 ≤ χ x := sub_nonneg.2 (Real.smoothTransition.le_one _)
      have h1 : χ x ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
      have hΛ : 0 < 1 - x ^ 2 - innerEdge t x := by
        have := innerEdge_le t x
        have := margin_pos t
        unfold margin at this
        linarith
      have hl : 0 < q x * (1 - x ^ 2 - innerEdge t x) / (1 - x ^ 2 - holeEdge t x) := by
        have := hqpos x
        positivity
      rw [hmix]
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2]
        norm_num
      · nlinarith [mul_pos h2 hl]
    · rw [hχ0 x (hr.le.trans hx), zero_mul, zero_div, mul_zero, add_zero]
      exact one_pos
  · rw [hqe x]
    exact mul_neg_of_pos_of_neg (hqpos x) hx
  · have hxi : x ^ 2 ≤ Manifold3.TunnelFilling.inner t ^ 2 := by linarith [innerEdge_le t x]
    have hU := sub_pos.2 (holeEdge_lt (t := t) (x := x)
      (hxi.trans_lt (pow_lt_one₀ (inner_pos t).le (inner_lt_one t) two_ne_zero)))
    simp only [hχ1 x hxi, one_mul]
    field_simp
    rw [hqe x]
    ring

/-- The denominators of the fractional linear maps are positive between `0` and `1 - x²`. -/
theorem one_add_mul_pos {μ U s : ℝ} (hU : 0 < 1 + U * μ) (hs0 : 0 ≤ s) (hs : s ≤ U) :
    0 < 1 + μ * s := by
  rcases hs0.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have h1 : 0 < U * (1 + μ * s) := by
      have : U * (1 + μ * s) = (U - s) + s * (1 + U * μ) := by ring
      rw [this]
      linarith [mul_pos h hU]
    exact (mul_pos_iff_of_pos_left (h.trans_le hs)).1 h1

/-- The profile of the standard handlebody on the plane. -/
theorem contDiff_profile_prod (g : ℕ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => profile g p.1 p.2 :=
  ((contDiff_const.sub (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)).mul
    (contDiff_prod fun _ _ => (((contDiff_fst.sub contDiff_const).pow 2).add
      (contDiff_snd.pow 2)).sub contDiff_const)

/-- The profile of the standard handlebody has regular zeros. -/
theorem fderiv_profile_ne_zero {g : ℕ} {p : ℝ × ℝ} (h : profile g p.1 p.2 = 0) :
    fderiv ℝ (fun p : ℝ × ℝ => profile g p.1 p.2) p ≠ 0 := by
  set e : ℝ × ℝ →L[ℝ] Manifold.SpunDomain.Plane :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight !₂[1, 0] +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight !₂[0, 1]
  have he : ∀ q : ℝ × ℝ, e q 0 = q.1 ∧ e q 1 = q.2 := fun q => by simp [e]
  have hfun : (fun p : ℝ × ℝ => profile g p.1 p.2) =
      fun q => -GenusBound.profileFun g Finset.univ (e q) := by
    funext q
    rw [GenusBound.profileFun_univ, neg_neg, (he q).1, (he q).2]
  have hD := GenusBound.isDefining_profileFun g Finset.univ
  have h0 : GenusBound.profileFun g Finset.univ (e p) = 0 := by
    rw [GenusBound.profileFun_univ, (he p).1, (he p).2, h, neg_zero]
  intro hzero
  have hF : HasFDerivAt (fun q => -GenusBound.profileFun g Finset.univ (e q))
      (-(fderiv ℝ (GenusBound.profileFun g Finset.univ) (e p)).comp e) p :=
    ((hD.contDiff.differentiable (by simp) (e p)).hasFDerivAt.comp p e.hasFDerivAt).neg
  rw [hfun, hF.fderiv, neg_eq_zero] at hzero
  refine hD.fderiv_ne_zero _ h0 (ContinuousLinearMap.ext fun w => ?_)
  have hw : e (w 0, w 1) = w := by
    ext i
    fin_cases i <;> simp [e]
  rw [← hw]
  exact DFunLike.congr_fun hzero (w 0, w 1)

/-- Over the closed interval the standard holes are where `holeEdge` exceeds the squared
height. -/
theorem forall_hole_nonneg_iff {x h : ℝ} (hh : 0 ≤ h) :
    (∀ j : Fin (t + 1), 0 ≤ (x - centre t j) ^ 2 + h - rad t ^ 2) ↔ holeEdge t x ≤ h := by
  constructor
  · intro hall
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, -, hje⟩ := exists_of_holeEdge_nonneg (hh.trans hlt.le)
    linarith [hall j]
  · intro hle j
    by_contra hneg
    rw [not_le] at hneg
    rw [holeEdge_eq (j := j) (by nlinarith [rad_pos t])] at hle
    linarith

/-- The profile of the standard handlebody in terms of the holes. -/
theorem profile_nonneg_iff_holeEdge {x y : ℝ} :
    0 ≤ profile (t + 1) x y ↔ x ^ 2 + y ^ 2 ≤ 1 ∧ holeEdge t x ≤ y ^ 2 := by
  rw [profile_nonneg_iff, ← forall_hole_nonneg_iff (sq_nonneg y)]
  simp only [hole, centre_eq, rad_eq]
  constructor
  · exact fun h => ⟨by linarith [h.1], h.2⟩
  · exact fun h => ⟨by linarith [h.1], h.2⟩

/-- **The change of planar coordinates.** -/
theorem exists_planar_change (t : ℕ) : ∃ (O : Set (ℝ × ℝ)) (g k : ℝ × ℝ → ℝ),
    IsOpen O ∧ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
    (∀ p ∈ O, 0 < fderiv ℝ g p (0, 1)) ∧ InjOn (fun p => (p.1, g p)) O ∧
    ContDiffOn ℝ ∞ k O ∧ (∀ p ∈ O, 0 < k p) ∧
    (∀ p ∈ O, refPlane t p = k p * profile (t + 1) p.1 (g p)) ∧
    ∀ X Y, 0 ≤ profile (t + 1) X Y → ∃ y, (X, y) ∈ O ∧ g (X, y) = Y := by
  obtain ⟨μ, hμ, hl, hedge⟩ := exists_edgeRate t
  set O := {p : ℝ × ℝ | 0 < 1 + μ p.1 * p.2 ^ 2}
  have hO : IsOpen O := isOpen_lt continuous_const
    (continuous_const.add ((hμ.continuous.comp continuous_fst).mul (continuous_snd.pow 2)))
  set σ : ℝ × ℝ → ℝ := fun p => (1 + (1 - p.1 ^ 2) * μ p.1) / (1 + μ p.1 * p.2 ^ 2)
  have hσ : ∀ p ∈ O, 0 < σ p := fun p hp => div_pos (hl p.1) hp
  set g : ℝ × ℝ → ℝ := fun p => p.2 * √(σ p)
  have hg2 : ∀ p ∈ O,
      g p ^ 2 = p.2 ^ 2 * (1 + (1 - p.1 ^ 2) * μ p.1) / (1 + μ p.1 * p.2 ^ 2) := fun p hp => by
    simp only [g, mul_pow, Real.sq_sqrt (hσ p hp).le, σ, mul_div_assoc]
  have hg : ContDiffOn ℝ ∞ g O := by
    intro p hp
    have hμp : ContDiff ℝ ∞ fun p : ℝ × ℝ => μ p.1 := hμ.comp contDiff_fst
    exact (contDiffAt_snd.mul ((((contDiff_const.add ((contDiff_const.sub
      (contDiff_fst.pow 2)).mul hμp)).contDiffAt).div (contDiff_const.add
        (hμp.mul (contDiff_snd.pow 2))).contDiffAt (ne_of_gt hp)).sqrt
          (hσ p hp).ne')).contDiffWithinAt
  have hgy : ∀ p ∈ O, 0 < fderiv ℝ g p (0, 1) := by
    rintro ⟨x, y⟩ hp
    have hd : HasDerivAt (fun r => g (x, r)) (fderiv ℝ g (x, y) (0, 1)) y :=
      ((hg.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hden : HasDerivAt (fun r => 1 + μ x * r ^ 2) (μ x * (2 * y)) y :=
      (((hasDerivAt_pow 2 y).const_mul (μ x)).const_add 1).congr_deriv (by norm_num)
    have hs : HasDerivAt (fun r => σ (x, r))
        (-((1 + (1 - x ^ 2) * μ x) * (μ x * (2 * y))) / (1 + μ x * y ^ 2) ^ 2) y := by
      refine ((hasDerivAt_const y (1 + (1 - x ^ 2) * μ x)).div hden (ne_of_gt hp)).congr_deriv ?_
      ring
    have hval := hd.unique ((hasDerivAt_id' y).mul (hs.sqrt (hσ _ hp).ne'))
    rw [hval]
    have hsq := Real.sqrt_pos.2 (hσ _ hp)
    have hkey : 1 * √(σ (x, y)) + y * (-((1 + (1 - x ^ 2) * μ x) * (μ x * (2 * y))) /
        (1 + μ x * y ^ 2) ^ 2 / (2 * √(σ (x, y)))) =
        (1 + (1 - x ^ 2) * μ x) / (1 + μ x * y ^ 2) ^ 2 / √(σ (x, y)) := by
      have hden0 : 1 + μ x * y ^ 2 ≠ 0 := ne_of_gt hp
      field_simp
      rw [Real.sq_sqrt (hσ _ hp).le]
      simp only [σ]
      field_simp
      ring
    rw [hkey]
    exact div_pos (div_pos (hl x) (pow_pos hp 2)) hsq
  have hinj : InjOn (fun p => (p.1, g p)) O := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have h1 := hg2 _ hp
    rw [he, hg2 _ hp', div_eq_div_iff (ne_of_gt hp') (ne_of_gt hp)] at h1
    simp only at h1
    have h2 : (y' ^ 2 - y ^ 2) * (1 + (1 - x ^ 2) * μ x) = 0 := by linear_combination h1
    have h3 : y' ^ 2 = y ^ 2 := by
      have := (mul_eq_zero.1 h2).resolve_right (hl x).ne'
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · rw [h4]
    · simp only [g, h4, σ, neg_sq] at he
      have := (mul_left_inj' (Real.sqrt_pos.2 (hσ _ hp)).ne').1 he
      rw [h4, ← this]
  have hdisc : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ O := fun p hp =>
    one_add_mul_pos (hl p.1) (sq_nonneg p.2) (by simp only [mem_ofPred_eq] at hp; linarith)
  set P : ℝ × ℝ → ℝ := fun p => profile (t + 1) p.1 (g p)
  have hsign : ∀ p ∈ O, (refPlane t p < 0 ↔ P p < 0) := by
    rintro ⟨x, y⟩ hp
    rw [← not_le, ← not_le, not_iff_not]
    simp only [P, profile_nonneg_iff_holeEdge, hg2 _ hp]
    have hout : x ^ 2 + y ^ 2 * (1 + (1 - x ^ 2) * μ x) / (1 + μ x * y ^ 2) ≤ 1 ↔
        x ^ 2 + y ^ 2 ≤ 1 := by
      rw [← le_sub_iff_add_le', div_le_iff₀ hp]
      constructor <;> intro h <;> linarith
    rw [hout]
    by_cases hd : x ^ 2 + y ^ 2 ≤ 1
    · rw [refPlane_nonneg_iff (p := (x, y)) hd, and_iff_right hd]
      rcases lt_or_ge (innerEdge t x) 0 with hΛ | hΛ
      · refine iff_of_true (hΛ.le.trans (sq_nonneg y)) (((hedge x).1 hΛ).le.trans ?_)
        rw [← hg2 (x, y) hp]
        positivity
      · have hΛU : innerEdge t x ≤ 1 - x ^ 2 := by
          have := innerEdge_le t x
          linarith [pow_le_one₀ (n := 2) (inner_pos t).le (inner_lt_one t).le]
        have hdΛ := one_add_mul_pos (hl x) hΛ hΛU
        rw [le_div_iff₀ hp, ← mul_le_mul_iff_left₀ hdΛ (b := holeEdge t x * _),
          mul_right_comm, ← (hedge x).2 hΛ]
        constructor <;> intro h <;> nlinarith [hl x]
    · exact iff_of_false (not_le.2 (refPlane_neg (p := (x, y)) (not_le.1 hd))) fun h => hd h.1
  have hP : ContDiffOn ℝ ∞ P O :=
    (contDiff_profile_prod (t + 1)).comp_contDiffOn (contDiffOn_fst.prodMk hg)
  have hdP : ∀ p ∈ O, P p = 0 → fderiv ℝ P p ≠ 0 := by
    intro p hp h0 hd
    set D : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (fun q : ℝ × ℝ => profile (t + 1) q.1 q.2) (p.1, g p)
    have hK : HasFDerivAt P (D.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g p))) p :=
      ((contDiff_profile_prod (t + 1)).differentiable (by simp) _).hasFDerivAt.comp p
        (hasFDerivAt_fst.prodMk
          ((hg.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt)
    rw [hK.fderiv] at hd
    refine fderiv_profile_ne_zero (p := (p.1, g p)) h0 ?_
    have h01 : D (0, 1) = 0 := by
      have h1 : D (0, fderiv ℝ g p (0, 1)) = 0 := DFunLike.congr_fun hd (0, 1)
      rw [show ((0 : ℝ), fderiv ℝ g p (0, 1)) = fderiv ℝ g p (0, 1) • ((0 : ℝ), (1 : ℝ)) by simp,
        map_smul, smul_eq_mul, mul_eq_zero] at h1
      exact h1.resolve_left (hgy p hp).ne'
    have h10 : D (1, 0) = 0 := by
      have h1 : D (1, fderiv ℝ g p (1, 0)) = 0 := DFunLike.congr_fun hd (1, 0)
      rw [show ((1 : ℝ), fderiv ℝ g p (1, 0)) =
        ((1 : ℝ), (0 : ℝ)) + fderiv ℝ g p (1, 0) • ((0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, h01, smul_zero, add_zero] at h1
      exact h1
    refine ContinuousLinearMap.ext fun w => ?_
    rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul, h01, h10]
    simp
  have hzero : ∀ p ∈ O, P p = 0 ↔ refPlane t p = 0 := fun p hp => by
    constructor <;> intro h0
    · exact eq_zero_of_neg_iff h0 (hdP p hp h0) (contDiff_refPlane t).continuous.continuousAt
        (eventually_of_mem (hO.mem_nhds hp) fun q hq => (hsign q hq).symm)
    · exact eq_zero_of_neg_iff h0 (fderiv_refPlane_ne_zero h0)
        (hP.continuousOn.continuousAt (hO.mem_nhds hp)) (eventually_of_mem (hO.mem_nhds hp) hsign)
  obtain ⟨k, hk, hkpos, hke⟩ := DefiningQuotient.exists_contDiffOn_pos_mul hO hP
    (contDiff_refPlane t).contDiffOn hdP (fun p _ h0 => fderiv_refPlane_ne_zero h0)
    (fun p hp => (hsign p hp).symm) hzero
  refine ⟨O, g, k, hO, hdisc, hg, hgy, hinj, hk, hkpos, hke, fun X Y hXY => ?_⟩
  have hY : Y ^ 2 ≤ 1 - X ^ 2 := by linarith [(profile_nonneg_iff_holeEdge.1 hXY).1]
  have hden : 0 < 1 + μ X * (1 - X ^ 2 - Y ^ 2) :=
    one_add_mul_pos (hl X) (by linarith) (by linarith [sq_nonneg Y])
  have hval : 1 + μ X * (Y / √(1 + μ X * (1 - X ^ 2 - Y ^ 2))) ^ 2 =
      (1 + (1 - X ^ 2) * μ X) / (1 + μ X * (1 - X ^ 2 - Y ^ 2)) := by
    rw [div_pow, Real.sq_sqrt hden.le]
    field_simp
    ring
  refine ⟨Y / √(1 + μ X * (1 - X ^ 2 - Y ^ 2)), ?_, ?_⟩
  · show (0 : ℝ) < _
    rw [hval]
    exact div_pos (hl X) hden
  · simp only [g, σ, hval]
    rw [div_div_cancel₀ (hl X).ne', div_mul_cancel₀ _ (Real.sqrt_pos.2 hden).ne']

end FurtherProofs.RationalSurgery.Manifold3.TunnelFilling
