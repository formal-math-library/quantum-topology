/-
The surface with a saddle beside the Hopf link, described by a map to the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.FurtherNotions.SaddleCobordism.Links
import Canon.Lemmas.FurtherProofs.SingularModel.HopfMapSlices

/-!
# The map that describes the saddle

The surface of `Canon.Lemmas.FurtherNotions.SaddleCobordism.Links` with the cylinder over the arc is
described by a map of `ℝ × S³` to pairs of complex numbers: the second number is `z₂`, and the first
one is `z₁` times a function that vanishes exactly on the saddle.

## Main definition

* `FurtherNotions.SaddleCobordism.saddleMap`: the map.

## Main result

* `FurtherNotions.SaddleCobordism.isHopfMapAlong_saddleMap`: it describes the surface and the sheet.
-/

open scoped Quaternion ContDiff ComplexOrder
open SingularInstanton FurtherProofs.SingularModel

noncomputable section

namespace FurtherNotions.SaddleCobordism

/-- The complex function that vanishes on the saddle. -/
def saddleFn (p : ℝ × ℍ[ℝ]) : ℂ :=
  ⟨12 / 13 - height p.2, p.2.imK * level (clock p.1) p.2⟩

/-- The map that describes the surface with the saddle. -/
def saddleMap (p : ℝ × ℍ[ℝ]) : ℂ × ℂ := (coordOne p.2 * saddleFn p, coordTwo p.2)

/-- The height as a linear function. -/
private def heightL : ℍ[ℝ] →L[ℝ] ℝ :=
  (3 / 5 : ℝ) • Complex.imCLM.comp coordOne + (4 / 5 : ℝ) • Complex.imCLM.comp coordTwo

private theorem heightL_apply (x : ℍ[ℝ]) : heightL x = height x := by
  change 3 / 5 * x.imI + 4 / 5 * x.imK = (3 * x.imI + 4 * x.imK) / 5
  ring

/-- The real coordinates, as linear functions. -/
private def re₀ : ℍ[ℝ] →L[ℝ] ℝ := Complex.reCLM.comp coordOne

private def re₂ : ℍ[ℝ] →L[ℝ] ℝ := Complex.reCLM.comp coordTwo

private def re₃ : ℍ[ℝ] →L[ℝ] ℝ := Complex.imCLM.comp coordTwo

/-- The function of the level in space-time is smooth. -/
private theorem contDiff_level : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => level (clock p.1) p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => clock p.1 := contDiff_clock.comp contDiff_fst
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => p.2.re := re₀.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => p.2.imJ := re₂.contDiff.comp contDiff_snd
  exact ((contDiff_const.sub hc).mul (contDiff_const.mul h0)).add
    (hc.mul (contDiff_const.sub ((contDiff_const.mul h2).pow 2)))

/-- The map is smooth. -/
theorem contDiff_saddleMap : ContDiff ℝ ∞ saddleMap := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => 12 / 13 - height p.2 := by
    simp only [← heightL_apply]
    exact contDiff_const.sub (heightL.contDiff.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℍ[ℝ] => p.2.imK * level (clock p.1) p.2 :=
    (re₃.contDiff.comp contDiff_snd).mul contDiff_level
  exact ((coordOne.contDiff.comp contDiff_snd).mul
    (Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2))).prodMk
      (coordTwo.contDiff.comp contDiff_snd)

/-- The differential of the function of the level in space-time. -/
private theorem exists_hasFDerivAt_level (t : ℝ) (x : ℍ[ℝ]) : ∃ L : ℝ × ℍ[ℝ] →L[ℝ] ℝ,
    HasFDerivAt (fun p : ℝ × ℍ[ℝ] => level (clock p.1) p.2) L (t, x) ∧
      ∀ s v, L (s, v) = s * deriv clock t * (1 - (13 / 3 * x.imJ) ^ 2 - 13 / 5 * x.re) +
        ((1 - clock t) * (13 / 5 * v.re) - clock t * (338 / 9 * x.imJ * v.imJ)) := by
  have hc : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => clock p.1)
      (deriv clock t • ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]) (t, x) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (t, x)
      (contDiff_clock.differentiable (by simp) t).hasDerivAt hasFDerivAt_fst
  have h0 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => p.2.re)
      (re₀.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) :=
    re₀.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => p.2.imJ)
      (re₂.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) :=
    re₂.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  refine ⟨_, ((hc.const_sub 1).mul (h0.const_mul (13 / 5))).add
    (hc.mul (((h2.const_mul (13 / 3)).pow 2).const_sub 1)), fun s v => ?_⟩
  have e0 : re₀ v = v.re := rfl
  have e2 : re₂ v = v.imJ := rfl
  simp [e0, e2]
  ring

/-- At the time `1 / 2` the clock runs. -/
private theorem deriv_clock_half : deriv clock (1 / 2) = 1 := by
  have h : clock =ᶠ[nhds (1 / 2)] fun t => t := by
    filter_upwards [Icc_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with t ht
    exact clock_eq ht.1 ht.2
  rw [h.deriv_eq, deriv_id'']

/-- **The saddle is smooth**: at each of its points the level is not constant along the cylinder
over the small sphere. -/
private theorem exists_level_ne_zero {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : height x = 12 / 13)
    (h0 : level (clock t) x = 0) {L : ℝ × ℍ[ℝ] →L[ℝ] ℝ}
    (hL : ∀ s v, L (s, v) = s * deriv clock t * (1 - (13 / 3 * x.imJ) ^ 2 - 13 / 5 * x.re) +
      ((1 - clock t) * (13 / 5 * v.re) - clock t * (338 / 9 * x.imJ * v.imJ))) :
    ∃ s v, inner ℝ x v = (0 : ℝ) ∧ height v = 0 ∧ L (s, v) ≠ 0 := by
  by_contra! H
  have H' (s a b c d : ℝ) (h1 : x.re * a + x.imI * b + x.imJ * c + x.imK * d = 0)
      (h2 : (3 * b + 4 * d) / 5 = 0) :
      s * deriv clock t * (1 - (13 / 3 * x.imJ) ^ 2 - 13 / 5 * x.re) +
        ((1 - clock t) * (13 / 5 * a) - clock t * (338 / 9 * x.imJ * c)) = 0 :=
    (hL s ⟨a, b, c, d⟩).symm.trans (H s ⟨a, b, c, d⟩ ((inner_eq_components x _).trans h1) h2)
  have h4 := sq_add_sq_eq hx h
  set y := (4 * x.imI - 3 * x.imK) / 5 with hy
  have H1 := H' 0 (-x.imJ) 0 x.re 0 (by ring) (by ring)
  have H2 := H' 0 y (-4 / 5 * x.re) 0 (3 / 5 * x.re) (by rw [hy]; ring) (by ring)
  have H3 := H' 0 0 (-4 / 5 * x.imJ) y (3 / 5 * x.imJ) (by rw [hy]; ring) (by ring)
  have H4 := H' 1 0 0 0 0 (by ring) (by ring)
  rw [level] at h0
  have hc := clock_mem t
  clear_value y
  by_cases hy0 : y = 0
  · subst hy0
    rcases eq_or_ne x.imJ 0 with h5 | h5
    · rw [h5] at h4 h0 H4
      have h6 : (13 / 5 * x.re) ^ 2 = 1 := by linear_combination 169 / 25 * h4
      rcases sq_eq_one_iff.1 h6 with h7 | h7 <;> rw [h7] at h0 H4
      · norm_num at h0
      · have h8 := eq_half_of_clock_eq (t := t) (by linarith)
        rw [h8, deriv_clock_half] at H4
        norm_num at H4
    · have h6 : (1 - clock t) * (13 / 5) = -(clock t * (338 / 9 * x.re)) :=
        mul_left_cancel₀ h5 (by linear_combination -H1)
      have h7 : clock t * (16 / 9 + 169 / 9 * x.re ^ 2) = 0 := by
        linear_combination -h0 + x.re * h6 - clock t * (169 / 9) * h4
      rcases mul_eq_zero.1 h7 with h8 | h8
      · rw [h8] at h6
        norm_num at h6
      · nlinarith [sq_nonneg x.re]
  · have h5 : 1 - clock t = 0 := by
      rcases mul_eq_zero.1 (show (1 - clock t) * y = 0 by linear_combination 5 / 13 * H2) with h | h
      exacts [h, absurd h hy0]
    have h6 : clock t = 1 := by linarith
    rw [h6] at H3 h0
    have h7 : x.imJ = 0 := by
      rcases mul_eq_zero.1 (show x.imJ * y = 0 by linear_combination -9 / 338 * H3) with h | h
      exacts [h, absurd h hy0]
    rw [h7] at h0
    norm_num at h0

/-- The differential of the function that vanishes on the saddle. -/
private theorem exists_hasFDerivAt_saddleFn (t : ℝ) (x : ℍ[ℝ]) {L : ℝ × ℍ[ℝ] →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => level (clock p.1) p.2) L (t, x)) :
    ∃ D : ℝ × ℍ[ℝ] →L[ℝ] ℂ, HasFDerivAt saddleFn D (t, x) ∧
      ∀ s v, D (s, v) = ⟨-height v, x.imK * L (s, v) + level (clock t) x * v.imK⟩ := by
  have h1 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => 12 / 13 - height p.2)
      (-heightL.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) := by
    simp only [← heightL_apply]
    exact (heightL.hasFDerivAt.comp (t, x) hasFDerivAt_snd).const_sub _
  have h3 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => p.2.imK)
      (re₃.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) :=
    re₃.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  refine ⟨(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp _,
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp (t, x)
      (h1.prodMk (h3.mul hL)), fun s v => ?_⟩
  exact Complex.ext (congrArg Neg.neg (heightL_apply v)) rfl

/-- The differential on `ℝ × S³` is onto when the tangent vectors have all values. -/
private theorem surjective_surfaceDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℍ[ℝ] → F} {D : ℝ × ℍ[ℝ] →L[ℝ] F} {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1)
    (hg : HasFDerivAt g D p) (h : ∀ z, ∃ s v, inner ℝ p.2 v = (0 : ℝ) ∧ D (s, v) = z) :
    Function.Surjective (surfaceDeriv (fun t x => g (t, x)) p) := fun z => by
  obtain ⟨s, v, hv, rfl⟩ := h z
  obtain ⟨c, rfl⟩ := exists_sum_smul_mul_imUnit_eq hp hv
  exact ⟨Fin.cons s c, surfaceDeriv_eq_of_hasFDerivAt hg _⟩

/-- On the small sphere the coordinate `x₃` does not vanish. -/
private theorem imK_ne_zero {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : height x = 12 / 13) : x.imK ≠ 0 :=
  fun h0 => by
    have hn := norm_sq_eq x
    rw [height, h0] at h
    have h1 : x.imI = 20 / 13 := by linarith
    rw [hx, h0, h1] at hn
    nlinarith [sq_nonneg x.re, sq_nonneg x.imJ]

/-- The zeros of the function that vanishes on the saddle. -/
private theorem saddleFn_eq_zero_iff {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    saddleFn (t, x) = 0 ↔ height x = 12 / 13 ∧ level (clock t) x = 0 := by
  rw [Complex.ext_iff]
  change 12 / 13 - height x = 0 ∧ x.imK * level (clock t) x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]
  exact and_congr_right fun h => mul_eq_zero.trans (or_iff_right (imK_ne_zero hx h))

/-- The points of the closed arc. -/
private theorem exists_eq_greatArc_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ s ∈ Set.Icc (0 : ℝ) 1, x = toQuaternion (greatHopf.arcCoe s)) ↔
      (0 ≤ x.re ∧ x.imI = 0) ∧ 0 ≤ x.imJ ∧ x.imK = 0 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h := greatArc_angle_mem hs
    have hpi := Real.pi_pos
    exact ⟨⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1], h.2⟩, rfl⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2]), rfl⟩
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩
    have hn := norm_sq_eq x
    rw [hx, h1, h3] at hn
    have hle : x.re ≤ 1 := by nlinarith [sq_nonneg x.imJ]
    have hpi : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
    have hang : Real.pi / 2 * (Real.arccos x.re / (Real.pi / 2)) = Real.arccos x.re :=
      mul_div_cancel₀ _ hpi.ne'
    refine ⟨Real.arccos x.re / (Real.pi / 2), ⟨div_nonneg (Real.arccos_nonneg _) hpi.le,
      (div_le_one hpi).2 (Real.arccos_le_pi_div_two.2 h0)⟩, ?_⟩
    rw [greatHopf_arcCoe, greatArc, hang, Real.cos_arccos (by linarith) hle, Real.sin_arccos,
      show 1 - x.re ^ 2 = x.imJ ^ 2 by linarith, Real.sqrt_sq h2]
    ext
    exacts [rfl, h1, rfl, h3]

/-- On the small sphere the height is not constant along the unit sphere. -/
private theorem exists_height_eq_one {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h : height x = 12 / 13) :
    ∃ e, inner ℝ x e = (0 : ℝ) ∧ height e = 1 := by
  have hn := norm_sq_eq x
  rw [hx] at hn
  rw [height] at h
  refine ⟨⟨-156 / 25 * x.re, 507 / 125 - 156 / 25 * x.imI, -156 / 25 * x.imJ,
    676 / 125 - 156 / 25 * x.imK⟩, (inner_eq_components x _).trans ?_, ?_⟩
  · linear_combination 156 / 25 * hn + 169 / 25 * h
  · show (3 * (507 / 125 - 156 / 25 * x.imI) + 4 * (676 / 125 - 156 / 25 * x.imK)) / 5 = 1
    linear_combination -156 / 25 * h

/-- The first number is a submersion at its zeros. -/
private theorem surjective_fst {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) (h : (saddleMap p).1 = 0) :
    Function.Surjective (surfaceDeriv (fun t x => (saddleMap (t, x)).1) p) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_level t x
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_saddleFn t x hL
  have h1 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => coordOne p.2)
      (coordOne.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) :=
    coordOne.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  refine surjective_surfaceDeriv hp (h1.mul hD) fun z => ?_
  have h2 (s : ℝ) (v : ℍ[ℝ]) : (coordOne x • D + saddleFn (t, x) •
      coordOne.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (s, v) =
        coordOne x * D (s, v) + saddleFn (t, x) * coordOne v := rfl
  by_cases h3 : saddleFn (t, x) = 0
  · obtain ⟨h4, h5⟩ := (saddleFn_eq_zero_iff hp).1 h3
    have h6 : coordOne x ≠ 0 := fun h6 =>
      (height_lt hp (mul_eq_zero.2 (.inl h6))).ne h4
    obtain ⟨s, v, hv, hv', hs⟩ := exists_level_ne_zero hp h4 h5 hL'
    obtain ⟨e, he, he'⟩ := exists_height_eq_one hp h4
    obtain ⟨w, rfl⟩ : ∃ w, z = coordOne x * w := ⟨z / coordOne x, (mul_div_cancel₀ z h6).symm⟩
    let β := (w.im / x.imK + w.re * L (0, e)) / L (s, v)
    have h7 : L (β * s, -w.re • e + β • v) = w.im / x.imK := by
      have h8 : ((β * s, -w.re • e + β • v) : ℝ × ℍ[ℝ]) = -w.re • (0, e) + β • (s, v) := by simp
      rw [h8, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hs]
      ring
    refine ⟨β * s, -w.re • e + β • v, ?_, (h2 _ _).trans ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, he, hv, mul_zero, mul_zero, add_zero]
    · rw [h3, zero_mul, add_zero, hD', h5, zero_mul, add_zero, h7, mul_div_cancel₀ _
        (imK_ne_zero hp h4), ← heightL_apply, map_add, map_smul, map_smul, heightL_apply,
        heightL_apply, he', hv']
      exact congrArg (coordOne x * ·) (Complex.ext (by simp) rfl)
  · have h4 : coordOne x = 0 := (mul_eq_zero.1 h).resolve_right h3
    have h5 : x.re = 0 := congrArg Complex.re h4
    have h6 : x.imI = 0 := congrArg Complex.im h4
    refine ⟨0, ⟨(z / saddleFn (t, x)).re, (z / saddleFn (t, x)).im, 0, 0⟩, ?_, ?_⟩
    · refine (inner_eq_components x _).trans ?_
      simp [h5, h6]
    · refine (h2 0 _).trans ?_
      rw [h4, zero_mul, zero_add]
      exact mul_div_cancel₀ z h3

/-- On the arc the imaginary parts of the two numbers are a submersion. -/
private theorem surjective_im {p : ℝ × ℍ[ℝ]} (hp : ‖p.2‖ = 1) (h : p ∈ greatHopf.arcCylinder) :
    Function.Surjective (surfaceDeriv (fun t x => imPair (saddleMap (t, x))) p) := by
  obtain ⟨t, x⟩ := p
  obtain ⟨⟨-, h0⟩, -, h3⟩ := (exists_eq_greatArc_iff (x := x) hp).1 h
  obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_level t x
  obtain ⟨D, hD, hD'⟩ := exists_hasFDerivAt_saddleFn t x hL
  have h1 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => coordOne p.2)
      (coordOne.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) :=
    coordOne.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℝ × ℍ[ℝ] => coordTwo p.2)
      (coordTwo.comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])) (t, x) :=
    coordTwo.hasFDerivAt.comp (t, x) hasFDerivAt_snd
  refine surjective_surfaceDeriv (g := fun p => imPair (saddleMap p)) hp
    (imPair.hasFDerivAt.comp (t, x) ((h1.mul hD).prodMk h2)) fun z => ?_
  have h4 (b d : ℝ) : (coordOne x * D (0, (⟨0, b, 0, d⟩ : ℍ[ℝ])) + saddleFn (t, x) * ⟨0, b⟩).im =
      x.re * (level (clock t) x * d) + 12 / 13 * b := by
    rw [show D (0, (⟨0, b, 0, d⟩ : ℍ[ℝ])) = _ from hD' 0 _]
    change x.re * (x.imK * L (0, _) + level (clock t) x * d) + x.imI * -height _ +
      ((12 / 13 - height x) * b + x.imK * level (clock t) x * 0) = _
    rw [height, h0, h3]
    ring
  refine ⟨0, ⟨0, 13 / 12 * (z.1 - x.re * (level (clock t) x * z.2)), 0, z.2⟩,
    (inner_eq_components x _).trans ?_, Prod.ext ((h4 _ _).trans ?_) rfl⟩
  · rw [h0, h3]
    ring
  · ring

/-- **The map describes the surface with the saddle**, and the cylinder over the arc as its
sheet. -/
theorem isHopfMapAlong_saddleMap : IsHopfMapAlong saddle greatHopf.arcCylinder saddleMap where
  contDiff := contDiff_saddleMap
  ne_zero p hp h := by
    have h1 : coordTwo p.2 = 0 := congrArg Prod.snd h
    have h2 := height_lt hp (mul_eq_zero.2 (.inr h1))
    rcases mul_eq_zero.1 (congrArg Prod.fst h) with h3 | h3
    · have h4 := norm_sq_eq_coord p.2
      rw [hp, h1, h3] at h4
      norm_num at h4
    · exact h2.ne ((saddleFn_eq_zero_iff hp).1 h3).1
  mem_surface_iff p hp := by
    have h1 : (saddleMap p).1 = 0 ↔ coordOne p.2 = 0 ∨ saddleFn p = 0 := mul_eq_zero
    have h2 : p ∈ saddle ↔ (coordOne p.2 = 0 ∨ coordTwo p.2 = 0) ∨
        height p.2 = 12 / 13 ∧ level (clock p.1) p.2 = 0 :=
      (and_iff_right hp).trans (or_congr_left mul_eq_zero)
    rw [h1, h2, ← saddleFn_eq_zero_iff hp, or_right_comm]
    rfl
  mem_sheet_iff p hp := by
    have h1 (h : p.2.imK = 0) : (saddleMap p).1.re = p.2.re * (12 / 13 - 3 / 5 * p.2.imI) ∧
        (saddleMap p).1.im = p.2.imI * (12 / 13 - 3 / 5 * p.2.imI) := by
      have h2 : (saddleMap p).1.re = p.2.re * (12 / 13 - height p.2) -
        p.2.imI * (p.2.imK * level (clock p.1) p.2) := rfl
      have h3 : (saddleMap p).1.im = p.2.re * (p.2.imK * level (clock p.1) p.2) +
        p.2.imI * (12 / 13 - height p.2) := rfl
      rw [h2, h3, height, h]
      constructor <;> ring
    have h2 (h : p.2.imK = 0) : 0 < 12 / 13 - 3 / 5 * p.2.imI := by
      have hn := norm_sq_eq p.2
      rw [hp, h] at hn
      nlinarith [sq_nonneg p.2.re, sq_nonneg p.2.imJ]
    refine (exists_eq_greatArc_iff hp).trans ⟨fun ⟨h3, h4, h5⟩ => ?_, fun ⟨h3, h4⟩ => ?_⟩
    · refine ⟨Complex.nonneg_iff.2 ?_, Complex.nonneg_iff.2 ⟨h4, h5.symm⟩⟩
      rw [(h1 h5).1, (h1 h5).2, h3.2]
      exact ⟨mul_nonneg h3.1 (by norm_num), (zero_mul _).symm⟩
    · have h5 : p.2.imK = 0 := (Complex.nonneg_iff.1 h4).2.symm
      have h6 := Complex.nonneg_iff.1 h3
      rw [(h1 h5).1, (h1 h5).2] at h6
      exact ⟨⟨nonneg_of_mul_nonneg_left h6.1 (h2 h5),
        (mul_eq_zero.1 h6.2.symm).resolve_right (h2 h5).ne'⟩, (Complex.nonneg_iff.1 h4).1, h5⟩
  surjective_fst p hp h := surjective_fst hp h
  surjective_snd p hp h := by
    refine surjective_surfaceDeriv hp (coordTwo.hasFDerivAt.comp p hasFDerivAt_snd) fun z => ?_
    have h1 : p.2.imJ = 0 := congrArg Complex.re h
    have h2 : p.2.imK = 0 := congrArg Complex.im h
    refine ⟨0, ⟨0, 0, z.re, z.im⟩, (inner_eq_components p.2 _).trans ?_, rfl⟩
    simp [h1, h2]
  surjective_im p hp h _ := surjective_im hp h

end FurtherNotions.SaddleCobordism
