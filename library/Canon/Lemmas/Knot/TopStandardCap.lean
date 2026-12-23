/-
Every knot in Euclidean 3-space is isotopic to one that is the round circle outside a window.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.StandardCap

/-!
# Knots that are round outside a window

Every knot in `ℝ³` is isotopic to a knot which agrees with the round unknot
`t ↦ (cos t, sin t, 0)` except for the parameters of a window in the second quadrant,
`cos s < 0` and `1 / 3 < sin s < 19 / 20`, where its first coordinate stays between `-24 / 25`
and `0` (`Knot.exists_isotopic_topStandard`).

The proof refines the one of the standard cap position.  A knot is isotopic to one that runs along
a segment of the `y`-axis (`Knot.exists_isotopic_segment`); a homothety makes the segment long,
from below `-8` to above `8`, with the rest of the knot outside the ball of radius `8`; the
parameter is straightened along the segment
(`Knot.StandardCap.exists_isotopic_tanSegment_of_radius`); the special conformal map bends the
segment onto the unit circle less a short arc around `(-1, 0, 0)` and carries the rest of the knot
into the ball of radius `1 / 4` about that point; a rotation by an eighth of a turn, with the
parameter shifted accordingly, moves the short arc into the window.
-/

open Set
open scoped ContDiff Manifold

namespace Knot

namespace StandardCap

/-- **Straightening the parameter along a long segment.**  Let `k` be a knot in `ℝ³` which, for
the parameters in `[a, b]`, runs along the `y`-axis with increasing `y`, from below `-R` to above
`R`, and whose remaining part (parameters in `(b, a + 2π)`) lies outside the closed ball of radius
`R`.  Then `k` is isotopic, by a change of parameter, to a knot `k'` with
`k' s = (0, tan (s / 2), 0)` for `|s| ≤ 2 arctan R` and with `k' s` outside the closed ball of
radius `R` for `2 arctan R < s < 2π - 2 arctan R`. -/
theorem exists_isotopic_tanSegment_of_radius
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b R : ℝ}
    (hR : 0 ≤ R) (hab0 : a < b) (hab : b - a < 2 * Real.pi)
    (hseg : ∀ t ∈ Icc a b, (k 0 t) 0 = 0 ∧ (k 0 t) 2 = 0)
    (hmono : ∀ t ∈ Icc a b, 0 < deriv (fun s => (k 0 s) 1) t)
    (hya : (k 0 a) 1 < -R) (hyb : R < (k 0 b) 1)
    (hout : ∀ t ∈ Ioo b (a + 2 * Real.pi), R < ‖k 0 t‖) (hleft : ∀ t, (k 0 t) 0 ≤ 0) :
    ∃ k' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      k.IsotopicB k' ∧
      (∀ s, |s| ≤ 2 * Real.arctan R → k' 0 s = !₂[0, Real.tan (s / 2), 0]) ∧
      (∀ s ∈ Ioo (2 * Real.arctan R) (2 * Real.pi - 2 * Real.arctan R), R < ‖k' 0 s‖) ∧
      ∀ s, (k' 0 s) 0 ≤ 0 := by
  have hπ := Real.pi_pos
  set y : ℝ → ℝ := fun s => (k 0 s) 1 with hy
  have hysmooth : ContDiff ℝ ∞ y := contDiff_euclidean.1 (k.contDiff 0) 1
  have hyper : Function.Periodic y (2 * Real.pi) := fun t => by
    simp only [hy, k.periodic 0 t]
  have hyd : ∀ t, HasDerivAt y (deriv y t) t := fun t =>
    (hysmooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hymono : StrictMonoOn y (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hysmooth.continuous.continuousOn fun x hx =>
      hmono x (interior_subset hx)
  -- the angle
  set θ : ℝ → ℝ := fun s => 2 * Real.arctan (y s) with hθ
  set α : ℝ := 2 * Real.arctan R with hα
  have hα0 : 0 ≤ α := by
    have := Real.arctan_nonneg.2 hR
    simp only [hα]; linarith
  have hθsmooth : ContDiff ℝ ∞ θ := contDiff_const.mul (Real.contDiff_arctan.comp hysmooth)
  have hθper : Function.Periodic θ (2 * Real.pi) := fun t => by simp only [hθ, hyper t]
  have hθpos : ∀ t ∈ Icc a b, 0 < deriv θ t := by
    intro t ht
    have h := ((hyd t).arctan).const_mul 2
    rw [h.deriv]
    have h1 : 0 < deriv y t := hmono t ht
    have h2 : 0 < 1 / (1 + y t ^ 2) := by positivity
    positivity
  have hθlt : ∀ t, θ t < Real.pi := fun t => by
    have := Real.arctan_lt_pi_div_two (y t)
    simp only [hθ]; linarith
  have hθgt : ∀ t, -Real.pi < θ t := fun t => by
    have := Real.neg_pi_div_two_lt_arctan (y t)
    simp only [hθ]; linarith
  have hθa : θ a < -α := by
    have h1 : Real.arctan (y a) < Real.arctan (-R) := Real.arctan_strictMono hya
    rw [Real.arctan_neg] at h1
    simp only [hθ, hα]; linarith
  have hθb : α < θ b := by
    have h1 : Real.arctan R < Real.arctan (y b) := Real.arctan_strictMono hyb
    simp only [hθ, hα]; linarith
  -- a smaller interval on which the angle still passes `± α`
  obtain ⟨a', ha'1, ha'2⟩ : ∃ a', θ a' < -α ∧ a' ∈ Ioo a ((a + b) / 2) := by
    have h1 : ∀ᶠ t in nhdsWithin a (Ioi a), θ t < -α :=
      (hθsmooth.continuous.continuousAt.eventually (gt_mem_nhds hθa)).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin a (Ioi a), t ∈ Ioo a ((a + b) / 2) :=
      Ioo_mem_nhdsGT (by linarith)
    exact (h1.and h2).exists
  obtain ⟨b', hb'1, hb'2⟩ : ∃ b', α < θ b' ∧ b' ∈ Ioo ((a + b) / 2) b := by
    have h1 : ∀ᶠ t in nhdsWithin b (Iio b), α < θ t :=
      (hθsmooth.continuous.continuousAt.eventually (lt_mem_nhds hθb)).filter_mono
        nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in nhdsWithin b (Iio b), t ∈ Ioo ((a + b) / 2) b :=
      Ioo_mem_nhdsLT (by linarith)
    exact (h1.and h2).exists
  obtain ⟨φ, hφsmooth, hφpos, hφper, hφ⟩ := exists_reparam hθsmooth hθper hab ha'2.1
    (ha'2.2.trans hb'2.1) hb'2.2 hθpos (by linarith [hθlt b, hθgt a])
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφpos
  have hsubset : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha'2.1.le hb'2.2.le
  -- on `[θ a', θ b']` the new parameter is the angle
  have hkey : ∀ s ∈ Icc (θ a') (θ b'), φ s ∈ Icc a b ∧ y (φ s) = Real.tan (s / 2) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hφ s hs
    refine ⟨hsubset h1, ?_⟩
    have h3 : Real.arctan (y (φ s)) = s / 2 := by
      simp only [hθ] at h2
      linarith
    rw [← h3, Real.tan_arctan]
  refine ⟨k.reparam (fun _ => φ) (fun _ => hφsmooth) (fun _ => hφpos) (fun _ => hφper),
    Link.isotopic_reparam k _ _ _ _, fun s hs => ?_, fun s hs => ?_, fun s => hleft _⟩
  · rw [abs_le] at hs
    obtain ⟨h1, h2⟩ := hkey s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h3, h4⟩ := hseg _ h1
    rw [Link.reparam_apply]
    ext i
    fin_cases i
    · simpa using h3
    · simpa using h2
    · simpa using h4
  · rw [Link.reparam_apply]
    -- the parameters of the points `(0, R, 0)` and `(0, -R, 0)`
    have hp : α ∈ Icc (θ a') (θ b') := ⟨by linarith, by linarith⟩
    have hm : -α ∈ Icc (θ a') (θ b') := ⟨by linarith, by linarith⟩
    obtain ⟨hp1, hp2⟩ := hkey _ hp
    obtain ⟨hm1, hm2⟩ := hkey _ hm
    have hp3 : y (φ α) = R := by
      rw [hp2, hα, show 2 * Real.arctan R / 2 = Real.arctan R by ring, Real.tan_arctan]
    have hm3 : y (φ (-α)) = -R := by
      rw [hm2, hα, show -(2 * Real.arctan R) / 2 = -Real.arctan R by ring, Real.tan_neg,
        Real.tan_arctan]
    have hlo : φ α < φ s := hφmono hs.1
    have hhi : φ s < φ (-α) + 2 * Real.pi := by
      rw [← hφper]
      exact hφmono (by linarith [hs.2])
    have hnorm : ∀ t, |y t| ≤ ‖k 0 t‖ := fun t => by
      have := PiLp.norm_apply_le (k 0 t) 1
      simpa [hy] using this
    rcases le_or_gt (φ s) b with h1 | h1
    · have h2 : y (φ α) < y (φ s) := hymono hp1 ⟨by linarith [hp1.1], h1⟩ hlo
      have h3 := hnorm (φ s)
      have h4 := le_abs_self (y (φ s))
      linarith
    rcases lt_or_ge (φ s) (a + 2 * Real.pi) with h2 | h2
    · exact hout _ ⟨h1, h2⟩
    · have h3 : y (φ s - 2 * Real.pi) < y (φ (-α)) :=
        hymono ⟨by linarith, by linarith [hm1.2]⟩ hm1 (by linarith)
      have h4 : k 0 (φ s - 2 * Real.pi) = k 0 (φ s) := (k.periodic 0).sub_eq _
      have h5 := hnorm (φ s - 2 * Real.pi)
      have h6 := neg_abs_le (y (φ s - 2 * Real.pi))
      rw [← h4]
      linarith

/-- The map `capMap 1` carries a point `v` of the half-space `x ≤ 0` outside the closed ball of
radius `8` to a point at distance `2 / |v - e₀| < 1 / 4` from `(-1, 0, 0)`.  Hence, after the
rotation by an eighth of a turn clockwise about the `z`-axis, its first coordinate lies strictly
between `-24 / 25` and `0`. -/
theorem rotZ_capMap_one_apply_zero_mem {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≤ 0)
    (hnorm : 8 < ‖v‖) :
    -(24 / 25) < rotZ (-(Real.pi / 4)) (capMap 1 v) 0 ∧
      rotZ (-(Real.pi / 4)) (capMap 1 v) 0 < 0 := by
  have hN : 64 < ‖v‖ ^ 2 := by nlinarith
  have hN' := norm_sq_eq v
  have hD' : confDenom 1 v = 1 - 2 * 1 * v 0 + 1 ^ 2 * ‖v‖ ^ 2 := rfl
  have hD : 65 < confDenom 1 v := by rw [hD']; linarith
  have hDpos : 0 < confDenom 1 v := by linarith
  -- the two coordinates of the image
  have h0 : capMap 1 v 0 = 2 * (1 - v 0) / confDenom 1 v - 1 := by
    rw [capMap_apply_zero]
    field_simp
    rw [hD']
    ring
  have h1 : capMap 1 v 1 = 2 * v 1 / confDenom 1 v := by
    rw [capMap_apply_one]
    ring
  -- the sum of the first two coordinates of the image, counted from `(-1, 0, 0)`
  set E : ℝ := 2 * (1 - v 0 + v 1) / confDenom 1 v with hE
  have hE2 : E ^ 2 < 8 / 65 := by
    have h3 : (1 - v 0 + v 1) ^ 2 ≤ 2 * confDenom 1 v := by
      rw [hD', hN']
      nlinarith [sq_nonneg (1 - v 0 - v 1), sq_nonneg (v 2)]
    have h4 : E ^ 2 ≤ 8 / confDenom 1 v := by
      rw [hE, div_pow, div_le_div_iff₀ (by positivity) hDpos]
      nlinarith
    have h5 : 8 / confDenom 1 v < 8 / 65 := by
      rw [div_lt_div_iff₀ hDpos (by norm_num)]
      linarith
    linarith
  have hElt : E < 9 / 25 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hEgt : -(351 / 1000) < E := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  -- the rotation
  have hh : 0 < √2 / 2 := by positivity
  have hh2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hhlt : √2 / 2 < 71 / 100 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hrot : rotZ (-(Real.pi / 4)) (capMap 1 v) 0 = √2 / 2 * (E - 1) := by
    rw [rotZ_apply_zero, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four,
      h0, h1, hE]
    ring
  rw [hrot]
  constructor
  · nlinarith
  · nlinarith

/-- If `cos (s + π / 4) < -63 / 65` then `s` lies in the window `cos s < 0`,
`1 / 3 < sin s < 19 / 20`. -/
theorem window_of_cos_add_pi_div_four_lt {s : ℝ}
    (h : Real.cos (s + Real.pi / 4) < -(63 / 65)) :
    Real.cos s < 0 ∧ 1 / 3 < Real.sin s ∧ Real.sin s < 19 / 20 := by
  rw [Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  have hh : 0 < √2 / 2 := by positivity
  have hh2 : (√2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpq : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
  have h1 : 63 / 65 < (Real.sin s - Real.cos s) * (√2 / 2) := by linarith
  have h2 : 0 < Real.sin s - Real.cos s := by
    by_contra hcon
    have : (Real.sin s - Real.cos s) * (√2 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hh.le
    linarith
  have h3 : (63 / 65 : ℝ) ^ 2 < ((Real.sin s - Real.cos s) * (√2 / 2)) ^ 2 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : Real.sin s * Real.cos s < -(3713 / 8450) := by
    rw [mul_pow, hh2] at h3
    nlinarith
  have hq : Real.cos s < 0 := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 0 ≤ Real.sin s * Real.cos s := mul_nonneg (by linarith) hcon
    linarith
  have hp : 0 < Real.sin s := by
    by_contra hcon
    rw [not_lt] at hcon
    have : 0 ≤ Real.sin s * Real.cos s := mul_nonneg_of_nonpos_of_nonpos hcon hq.le
    linarith
  refine ⟨hq, ?_, ?_⟩
  · have := Real.neg_one_le_cos s
    nlinarith
  · by_contra hcon
    rw [not_lt] at hcon
    have h5 := Real.sin_le_one s
    have h6 : -(8 / 25) < Real.cos s := by
      by_contra hcon'
      rw [not_lt] at hcon'
      nlinarith
    nlinarith

/-- Rotating the point of the unit circle with parameter `s + θ` by the angle `-θ` about the
`z`-axis gives the point with parameter `s`. -/
theorem rotZ_neg_unknotCurve_add (θ s : ℝ) :
    rotZ (-θ) (unknotCurve (s + θ)) = unknotCurve s := by
  have hc : Real.cos s = Real.cos (s + θ) * Real.cos θ + Real.sin (s + θ) * Real.sin θ := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have hs : Real.sin s = Real.sin (s + θ) * Real.cos θ - Real.cos (s + θ) * Real.sin θ := by
    rw [← Real.sin_sub]
    congr 1
    ring
  rw [rotZ_apply]
  ext i
  fin_cases i
  · simp [unknotCurve, hc]
    ring
  · simp [unknotCurve, hs]
    ring
  · simp [unknotCurve]

end StandardCap

/-- **Round outside a window.**  Every knot `K` in `ℝ³` is isotopic to a knot `k` which agrees
with the round unknot `s ↦ (cos s, sin s, 0)` for all parameters `s` outside a window
`cos s < 0`, `b₁ < sin s < b₂` with `0 < b₁ < b₂ < 1`, and whose first coordinate lies strictly
between `-r₀` and `0` for the parameters in the window, for some `0 < r₀ < 1`.  (The proof
gives `b₁ = 1 / 3`, `b₂ = 19 / 20` and `r₀ = 24 / 25`.) -/
theorem exists_isotopic_topStandard
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (b₁ b₂ r₀ : ℝ),
      k.IsotopicB K ∧ 0 < b₁ ∧ b₁ < b₂ ∧ b₂ < 1 ∧ 0 < r₀ ∧ r₀ < 1 ∧
      (∀ s, ¬(Real.cos s < 0 ∧ b₁ < Real.sin s ∧ Real.sin s < b₂) → k 0 s = unknotCurve s) ∧
      ∀ s, Real.cos s < 0 → b₁ < Real.sin s → Real.sin s < b₂ →
        -r₀ < (k 0 s) 0 ∧ (k 0 s) 0 < 0 := by
  have hπ := Real.pi_pos
  obtain ⟨k₀, a, b, hiso₀, ha, hb, hab, hseg, hmono, -, hya, hyb, hout, hleft⟩ :=
    exists_isotopic_segment K
  -- a homothety makes the segment long
  obtain ⟨k₁, hiso₁, hk₁⟩ := Link.exists_isotopic_smul k₀ (c := 8) (by norm_num)
  have hseg₁ : ∀ t ∈ Icc a b, (k₁ 0 t) 0 = 0 ∧ (k₁ 0 t) 2 = 0 := by
    intro t ht
    obtain ⟨h0, h2⟩ := hseg t ht
    rw [hk₁]
    simp [h0, h2]
  have hy₁ : ∀ t, k₁ 0 t 1 = 8 * k₀ 0 t 1 := fun t => by
    rw [hk₁]
    simp
  have hys : ContDiff ℝ ∞ fun t => k₀ 0 t 1 := contDiff_euclidean.1 (k₀.contDiff 0) 1
  have hmono₁ : ∀ t ∈ Icc a b, 0 < deriv (fun s => (k₁ 0 s) 1) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => 8 * k₀ 0 s 1) (8 * deriv (fun s => k₀ 0 s 1) t) t :=
      ((hys.differentiable (by simp) t).hasDerivAt).const_mul _
    rw [funext hy₁, h1.deriv]
    exact mul_pos (by norm_num) (hmono t ht)
  have hout₁ : ∀ t ∈ Ioo b (a + 2 * Real.pi), 8 < ‖k₁ 0 t‖ := by
    intro t ht
    rw [hk₁, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [hout t ht]
  have hleft₁ : ∀ t, (k₁ 0 t) 0 ≤ 0 := by
    intro t
    rw [hk₁]
    simp only [PiLp.smul_apply, smul_eq_mul]
    linarith [hleft t]
  -- the parameter is straightened and the segment bent to the circle
  obtain ⟨k₂, hiso₂, htan, hout₂, hleft₂⟩ := StandardCap.exists_isotopic_tanSegment_of_radius k₁
    (by norm_num : (0 : ℝ) ≤ 8) (ha.trans hb) hab hseg₁ hmono₁ (by rw [hy₁]; linarith)
    (by rw [hy₁]; linarith) hout₁ hleft₁
  obtain ⟨k₃, hiso₃, hk₃⟩ := StandardCap.exists_isotopic_capMap k₂ hleft₂
  set α : ℝ := 2 * Real.arctan 8 with hα
  have hα0 : 0 < α := by
    have := Real.arctan_pos.2 (by norm_num : (0 : ℝ) < 8)
    simp only [hα]
    linarith
  have hαπ : α < Real.pi := by
    have := Real.arctan_lt_pi_div_two 8
    simp only [hα]
    linarith
  have hcosα : Real.cos α = -(63 / 65) := by
    rw [hα, Real.cos_two_mul, Real.cos_sq_arctan]
    norm_num
  -- each point of the new knot is on the circle, or near `(-1, 0, 0)` with parameter near `π`
  have key : ∀ t, k₃ 0 t = unknotCurve t ∨ (Real.cos t < -(63 / 65) ∧
      -(24 / 25) < rotZ (-(Real.pi / 4)) (k₃ 0 t) 0 ∧
        rotZ (-(Real.pi / 4)) (k₃ 0 t) 0 < 0) := by
    intro t
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 2 * Real.pi) t (-α)
    have hper : k₃ 0 (t + n • (2 * Real.pi)) = k₃ 0 t := by
      rw [zsmul_eq_mul]
      exact (k₃.periodic 0).int_mul n t
    have hper' : unknotCurve (t + n • (2 * Real.pi)) = unknotCurve t := by
      rw [zsmul_eq_mul]
      exact periodic_unknotCurve.int_mul n t
    have hcos : Real.cos (t + n • (2 * Real.pi)) = Real.cos t := by
      rw [zsmul_eq_mul]
      exact Real.cos_periodic.int_mul n t
    rcases le_or_gt (t + n • (2 * Real.pi)) α with h | h
    · left
      have habs : |t + n • (2 * Real.pi)| ≤ α := abs_le.2 ⟨hn.1, h⟩
      rw [← hper, ← hper', hk₃, htan _ habs, StandardCap.capMap_one_tan (by linarith)]
      rfl
    · right
      have hmem : t + n • (2 * Real.pi) ∈ Ioo α (2 * Real.pi - α) := ⟨h, by linarith [hn.2]⟩
      refine ⟨?_, ?_⟩
      · rw [← hcos, ← hcosα]
        rcases le_total (t + n • (2 * Real.pi)) Real.pi with h' | h'
        · exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le h' h
        · rw [← Real.cos_two_pi_sub (t + n • (2 * Real.pi))]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le (by linarith) (by linarith [hmem.2])
      · rw [← hper, hk₃]
        exact StandardCap.rotZ_capMap_one_apply_zero_mem (hleft₂ _) (hout₂ _ hmem)
  -- an eighth of a turn, with the parameter shifted, moves the short arc into the window
  have hshift : ∀ t : ℝ, 0 < deriv (fun t : ℝ => t + Real.pi / 4) t := fun t => by
    have hd : HasDerivAt (fun t : ℝ => t + Real.pi / 4) 1 t := (hasDerivAt_id t).add_const _
    rw [hd.deriv]
    exact one_pos
  refine ⟨(k₃.rotZ (-(Real.pi / 4))).reparam (fun _ t => t + Real.pi / 4)
    (fun _ => contDiff_id.add contDiff_const) (fun _ => hshift) (fun _ t => by ring),
    1 / 3, 19 / 20, 24 / 25, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun s hs => ?_, fun s h1 h2 h3 => ?_⟩
  · exact ((((hiso₁.trans hiso₂).trans hiso₃).trans (k₃.isotopic_rotZ _)).trans
      (Link.isotopic_reparam _ _ _ _ _)).symm.trans hiso₀
  · rw [Link.reparam_apply, Link.rotZ_apply]
    rcases key (s + Real.pi / 4) with h | h
    · rw [h]
      exact StandardCap.rotZ_neg_unknotCurve_add _ _
    · exact absurd (StandardCap.window_of_cos_add_pi_div_four_lt h.1) hs
  · rw [Link.reparam_apply, Link.rotZ_apply]
    rcases key (s + Real.pi / 4) with h | h
    · rw [h, StandardCap.rotZ_neg_unknotCurve_add]
      have hx : (unknotCurve s) 0 = Real.cos s := rfl
      rw [hx]
      refine ⟨?_, h1⟩
      nlinarith [Real.sin_sq_add_cos_sq s]
    · exact h.2

end Knot
