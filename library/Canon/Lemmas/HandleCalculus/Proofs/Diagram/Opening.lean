/-
The map opening a sector of the plane to a half plane.
-/
import Canon.Lemmas.HandleCalculus.Corner.PieceMap
import Canon.Lemmas.HandleCalculus.Corner.SoftSector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Opening a sector

In the coordinates in which the bisector of the sector is vertical, the point at the angle `ψ`
from the vertical goes to the one at the angle `3 ψ / 2` and the same distance.  This inverts
the closing of the straight angle, is smooth where the height is positive, and moving out
against the bisector it lowers the height at a rate of at least one half.

* `HandleCalculus.opening c`: the map.
* `HandleCalculus.closing_opening`: it inverts the closing.
* `HandleCalculus.hasDerivAt_opening_line`: its derivative along lines, with bounds.
-/

open Set Function
open scoped ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The direction opposite to the bisector of the sector `c`. -/
def outward (c : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  Trisection.polar 1 (-(π / 2) - uprightAngle c)

theorem upright_outward (c : Fin 3) : upright c (outward c) = !₂[0, -1] := by
  rw [outward, upright_polar, sub_add_cancel]
  simp [Trisection.polar]

theorem upright_add_smul (c : Fin 3) (v w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    upright c (v + t • w) = upright c v + t • upright c w := by
  simp [upright, map_add, map_smul, mul_add, -Complex.real_smul]

theorem upright_smul (c : Fin 3) (t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    upright c (t • w) = t • upright c w := by
  simp [upright, map_smul, -Complex.real_smul]

theorem upright_injective (c : Fin 3) : Injective (upright c) := fun v w h => by
  simpa [upright] using h

theorem sectorForm_add_smul (c : Fin 3) (v w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sectorForm c (v + t • w) = sectorForm c v + t • sectorForm c w := by
  simp only [sectorForm, upright_add_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Prod.mk_add_mk, Prod.smul_mk]
  ext <;> simp <;> ring

theorem sectorForm_outward (c : Fin 3) : sectorForm c (outward c) = (1, 1) := by
  simp [sectorForm, upright_outward]

/-- In the sector the height is nonnegative, and dominates the distance from the bisector. -/
theorem abs_upright_le {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)}
    (h : w ∈ Trisection.sector c) : |upright c w 0| ≤ √3 * upright c w 1 := by
  obtain ⟨h1, h2⟩ := (mem_sector_iff c w).1 h
  simp only [sectorForm] at h1 h2
  have h3 : (0 : ℝ) < √3 := by positivity
  have a : upright c w 0 / √3 ≤ upright c w 1 := by linarith
  have b : -(upright c w 0) / √3 ≤ upright c w 1 := by rw [neg_div]; linarith
  rw [div_le_iff₀ h3] at a b
  rw [abs_le]
  constructor <;> linarith

/-- A point of the sector other than the origin has positive height. -/
theorem upright_pos {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)} (h : w ∈ Trisection.sector c)
    (h0 : w ≠ 0) : 0 < upright c w 1 := by
  have h1 := abs_upright_le h
  rcases lt_or_ge 0 (upright c w 1) with hpos | hle
  · exact hpos
  refine absurd (norm_eq_zero.1 ?_) h0
  have h2 : upright c w 0 = 0 := abs_eq_zero.1 (le_antisymm
    (h1.trans (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hle)) (abs_nonneg _))
  have h3 : upright c w 1 = 0 := le_antisymm hle (by
    rw [h2, abs_zero] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity))
  rw [← norm_upright c, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [h2, h3]

/-- The new abscissa and height over a point of height one. -/
def openedSlope (q : ℝ) : ℝ × ℝ :=
  (Real.sin (3 / 2 * Real.arctan q) * √(1 + q ^ 2),
    Real.cos (3 / 2 * Real.arctan q) * √(1 + q ^ 2))

/-- The opening of the sector `c`. -/
def opening (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  upright c w 1 • !₂[(openedSlope (upright c w 0 / upright c w 1)).1,
    (openedSlope (upright c w 0 / upright c w 1)).2]

theorem hasDerivAt_openedSlope (q : ℝ) :
    HasDerivAt openedSlope
      ((q * Real.sin (3 / 2 * Real.arctan q) + 3 / 2 * Real.cos (3 / 2 * Real.arctan q)) /
          √(1 + q ^ 2),
        (q * Real.cos (3 / 2 * Real.arctan q) - 3 / 2 * Real.sin (3 / 2 * Real.arctan q)) /
          √(1 + q ^ 2)) q := by
  have hp : 0 < 1 + q ^ 2 := by positivity
  have hs : HasDerivAt (fun x => √(1 + x ^ 2)) (2 * q / (2 * √(1 + q ^ 2))) q := by
    have h : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * q) q := by
      simpa using ((hasDerivAt_id q).pow 2).const_add 1
    exact h.sqrt hp.ne'
  have ha := (Real.hasDerivAt_arctan q).const_mul (3 / 2 : ℝ)
  have hss : √(1 + q ^ 2) * √(1 + q ^ 2) = 1 + q ^ 2 := Real.mul_self_sqrt hp.le
  refine ((ha.sin.mul hs).prodMk (ha.cos.mul hs)).congr_deriv ?_
  have hne : √(1 + q ^ 2) ≠ 0 := by positivity
  rw [Prod.mk.injEq]
  constructor <;> field_simp <;> rw [Real.sq_sqrt hp.le] <;> ring

/-- The four slopes are bounded and, between the rays, the vertical one is at least one half. -/
theorem openedSlope_bounds {q : ℝ} (hq : |q| ≤ √3) :
    let σ := Real.sin (3 / 2 * Real.arctan q)
    let τ := Real.cos (3 / 2 * Real.arctan q)
    let s := √(1 + q ^ 2)
    (|(σ - 3 / 2 * q * τ) / s| ≤ 3 ∧ |(q * σ + 3 / 2 * τ) / s| ≤ 3) ∧
      (|(τ + 3 / 2 * q * σ) / s| ≤ 3 ∧ |(q * τ - 3 / 2 * σ) / s| ≤ 3) ∧
      1 / 2 ≤ (τ + 3 / 2 * q * σ) / s := by
  intro σ τ s
  have hπ := Real.pi_pos
  set ψ := Real.arctan q with hψ
  have hψr : |ψ| ≤ π / 3 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    rw [hψ, abs_le, ← Real.arctan_tan (x := π / 3) (by linarith) (by linarith),
      Real.tan_pi_div_three, ← Real.arctan_neg]
    exact ⟨Real.arctan_mono q1, Real.arctan_mono q2⟩
  obtain ⟨ψ1, ψ2⟩ := abs_le.1 hψr
  have hsinψ : Real.sin ψ = q / s := Real.sin_arctan q
  have hcosψ : Real.cos ψ = 1 / s := Real.cos_arctan q
  obtain ⟨a1, a2⟩ := abs_le.1 (Real.abs_sin_le_one ψ)
  obtain ⟨b1, b2⟩ := abs_le.1 (Real.abs_cos_le_one ψ)
  obtain ⟨c1, c2⟩ := abs_le.1 (show |σ| ≤ 1 from Real.abs_sin_le_one _)
  obtain ⟨d1, d2⟩ := abs_le.1 (show |τ| ≤ 1 from Real.abs_cos_le_one _)
  have e : ∀ u v : ℝ, (u + q * v) / s = u * Real.cos ψ + v * Real.sin ψ := fun u v => by
    rw [hsinψ, hcosψ]; ring
  have e1 := e σ (-(3 / 2) * τ)
  have e2 := e (3 / 2 * τ) σ
  have e3 := e τ (3 / 2 * σ)
  have e4 := e (-(3 / 2) * σ) τ
  rw [show σ - 3 / 2 * q * τ = σ + q * (-(3 / 2) * τ) by ring, e1,
    show q * σ + 3 / 2 * τ = 3 / 2 * τ + q * σ by ring, e2,
    show τ + 3 / 2 * q * σ = τ + q * (3 / 2 * σ) by ring, e3,
    show q * τ - 3 / 2 * σ = -(3 / 2) * σ + q * τ by ring, e4]
  have hb : ∀ u v : ℝ, |u| ≤ 3 / 2 → |v| ≤ 3 / 2 →
      |u * Real.cos ψ + v * Real.sin ψ| ≤ 3 := fun u v hu hv => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul hu (Real.abs_cos_le_one ψ) (abs_nonneg _) (by norm_num),
      mul_le_mul hv (Real.abs_sin_le_one ψ) (abs_nonneg _) (by norm_num)]
  refine ⟨⟨hb _ _ ?_ ?_, hb _ _ ?_ ?_⟩, ⟨hb _ _ ?_ ?_, hb _ _ ?_ ?_⟩, ?_⟩
  all_goals first | (rw [abs_le]; constructor <;> linarith) | skip
  have hsign : 0 ≤ σ * Real.sin ψ := by
    rcases le_total 0 ψ with h | h
    · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
        (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))
  have hhalf : 1 / 2 ≤ Real.cos (3 / 2 * ψ - ψ) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_abs (3 / 2 * ψ - ψ)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    rw [abs_le]; constructor <;> linarith
  rw [Real.cos_sub] at hhalf
  change 1 / 2 ≤ τ * Real.cos ψ + σ * Real.sin ψ at hhalf
  linarith

/-- The derivative of the opening along a line, with bounds. -/
theorem hasDerivAt_opening_line {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ Trisection.sector c) (h0 : w ≠ 0) (δ : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ => opening c (w + t • δ)) D 0 ∧ ‖D‖ ≤ 12 * ‖δ‖ ∧
      (upright c δ 1 ≤ 0 → D 1 ≤ upright c δ 1 / 2 + 3 * |upright c δ 0|) := by
  set u₀ := upright c w 0 with hu₀
  set u₁ := upright c w 1 with hu₁
  set a := upright c δ 0 with ha
  set b := upright c δ 1 with hb
  have hpos : 0 < u₁ := upright_pos hw h0
  set q := u₀ / u₁ with hq
  set s := √(1 + q ^ 2) with hs
  set σ := Real.sin (3 / 2 * Real.arctan q) with hσ
  set τ := Real.cos (3 / 2 * Real.arctan q) with hτ
  have hqr : |q| ≤ √3 := by
    rw [hq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact abs_upright_le hw
  obtain ⟨⟨hA', hB'⟩, ⟨hA, hB⟩, hlow⟩ := openedSlope_bounds hqr
  have h2 : HasDerivAt (fun t : ℝ => u₁ + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add u₁
  have hdq : HasDerivAt (fun t : ℝ => (u₀ + t * a) / (u₁ + t * b)) ((a - q * b) / u₁) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => u₀ + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add u₀
    refine (h1.div h2 (by simpa using hpos.ne')).congr_deriv ?_
    rw [hq, zero_mul, add_zero, zero_mul, add_zero]
    field_simp
  have hc : HasDerivAt (fun t : ℝ => openedSlope ((u₀ + t * a) / (u₁ + t * b))) _ 0 :=
    HasDerivAt.scomp (g₁ := openedSlope) 0 (by simpa using hasDerivAt_openedSlope q) hdq
  have hm := h2.smul hc
  have hL := ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,
      ContinuousLinearMap.snd ℝ ℝ ℝ])).hasFDerivAt.comp_hasDerivAt 0 hm
  refine ⟨!₂[b * ((σ - 3 / 2 * q * τ) / s) + a * ((q * σ + 3 / 2 * τ) / s),
    b * ((τ + 3 / 2 * q * σ) / s) + a * ((q * τ - 3 / 2 * σ) / s)], ?_, ?_, fun hb0 => ?_⟩
  · refine (hL.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · have hs0 : s ≠ 0 := by positivity
      have hss : s ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [openedSlope, ← hq, ← hs, ← hσ, ← hτ] <;> field_simp <;>
        rw [hss] <;> ring
    · refine PiLp.ext fun i => ?_
      fin_cases i <;>
        simp [opening, upright_add_smul, hu₀, hu₁, ha, hb]
  · have ha' : |a| ≤ ‖δ‖ := ha ▸ norm_upright c δ ▸ PiLp.norm_apply_le (upright c δ) 0
    have hb' : |b| ≤ ‖δ‖ := hb ▸ norm_upright c δ ▸ PiLp.norm_apply_le (upright c δ) 1
    have hbd : ∀ x y : ℝ, |x| ≤ 3 → |y| ≤ 3 → |b * x + a * y| ≤ 6 * ‖δ‖ := fun x y hx hy => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul hb' hx (abs_nonneg _) (norm_nonneg δ),
        mul_le_mul ha' hy (abs_nonneg _) (norm_nonneg δ)]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have g1 := pow_le_pow_left₀ (abs_nonneg _) (hbd _ _ hA' hB') 2
    have g2 := pow_le_pow_left₀ (abs_nonneg _) (hbd _ _ hA hB) 2
    rw [mul_pow] at g1 g2 ⊢
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 72) (sq_nonneg ‖δ‖)]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := (le_abs_self _).trans ((abs_mul a ((q * τ - 3 / 2 * σ) / s)).le.trans
      (mul_le_mul_of_nonneg_left hB (abs_nonneg a)))
    linarith [mul_le_mul_of_nonpos_left hlow hb0]

/-- The opening is smooth where the height is positive. -/
theorem contDiffAt_opening {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)}
    (h : 0 < upright c w 1) : ContDiffAt ℝ ∞ (opening c) w := by
  have hu : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => upright c v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (planeEquiv.contDiff.comp (contDiff_const.mul planeEquiv.symm.contDiff))
  have hq : ContDiffAt ℝ ∞ (fun v => upright c v 0 / upright c v 1) w :=
    (hu 0).contDiffAt.div (hu 1).contDiffAt h.ne'
  have hq2 : ContDiff ℝ ∞ openedSlope := by
    have hsq : ContDiff ℝ ∞ fun x : ℝ => √(1 + x ^ 2) :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity
    exact ((Real.contDiff_sin.comp (contDiff_const.mul Real.contDiff_arctan)).mul hsq).prodMk
      ((Real.contDiff_cos.comp (contDiff_const.mul Real.contDiff_arctan)).mul hsq)
  refine (hu 1).contDiffAt.smul (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiffAt_fst.comp w (hq2.contDiffAt.comp w hq)
  · exact contDiffAt_snd.comp w (hq2.contDiffAt.comp w hq)

/-- **The opening inverts the closing.** -/
theorem closing_opening {c : Fin 3} {w : EuclideanSpace ℝ (Fin 2)}
    (h : w ∈ Trisection.sector c) (h0 : w ≠ 0) :
    0 ≤ opening c w 1 ∧ Trisection.polar ‖opening c w‖
      (2 * π * (c : ℝ) / 3 + 2 * (planeEquiv.symm (opening c w)).arg / 3) = w := by
  have hpos := upright_pos h h0
  set q := upright c w 0 / upright c w 1 with hq
  set s := √(1 + q ^ 2) with hs
  set ψ := Real.arctan q with hψ
  have hs0 : 0 < s := by positivity
  have hψr : |ψ| ≤ π / 3 := by
    have h3 : |q| ≤ √3 := by
      rw [hq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]; exact abs_upright_le h
    obtain ⟨q1, q2⟩ := abs_le.1 h3
    rw [hψ, abs_le, ← Real.arctan_tan (x := π / 3) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), Real.tan_pi_div_three, ← Real.arctan_neg]
    exact ⟨Real.arctan_mono q1, Real.arctan_mono q2⟩
  obtain ⟨ψ1, ψ2⟩ := abs_le.1 hψr
  have hπ := Real.pi_pos
  set r := upright c w 1 * s with hr
  have hr0 : 0 < r := mul_pos hpos hs0
  have e : opening c w = Trisection.polar r (π / 2 - 3 / 2 * ψ) := by
    refine PiLp.ext fun i => ?_
    fin_cases i <;>
      simp [opening, openedSlope, Trisection.polar, Real.cos_pi_div_two_sub,
        Real.sin_pi_div_two_sub, ← hq, ← hψ, ← hs, hr] <;> ring
  refine ⟨?_, ?_⟩
  · rw [e]
    simpa [Trisection.polar] using mul_nonneg hr0.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (x := π / 2 - 3 / 2 * ψ) (by linarith) (by linarith))
  rw [e, norm_polar hr0.le, ← planeEquiv_exp r (π / 2 - 3 / 2 * ψ),
    LinearIsometryEquiv.symm_apply_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [show ((r : ℂ) * ((Real.cos (π / 2 - 3 / 2 * ψ) : ℂ) +
      (Real.sin (π / 2 - 3 / 2 * ψ) : ℂ) * Complex.I)).arg = π / 2 - 3 / 2 * ψ by
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.arg_mul_cos_add_sin_mul_I hr0 ⟨by linarith, by linarith⟩]
  apply upright_injective c
  rw [upright_polar, show 2 * π * (c : ℝ) / 3 + 2 * (π / 2 - 3 / 2 * ψ) / 3 + uprightAngle c =
    π / 2 - ψ by rw [uprightAngle]; ring]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [Trisection.polar, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    hψ, Real.sin_arctan, Real.cos_arctan, hr, ← hs]
  · rw [hq]; field_simp
  · field_simp

end HandleCalculus
