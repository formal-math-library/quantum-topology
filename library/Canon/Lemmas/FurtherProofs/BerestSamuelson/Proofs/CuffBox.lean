/-
A box round a strand of the cuff at the first foot of a plat.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.BoxLoop
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CuffMeridian
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineLink

/-!
# A box round a strand of the base cuff

In the coordinates about the cap of a plat the base cuff is a round circle.  Polar coordinates turn
a short arc of it into a line, so there is a box that meets the cuff in its axis.

## Main definitions and results

* `Canon.PlatModel.stretchedCuff`: the base cuff with another radial framing, which does not change
  classes, see `Canon.PlatModel.spaceClass_union_stretchedCuff`.
* `Canon.PlatModel.cuffBox`, `Canon.PlatModel.framed_cuffBox_mem`: the box, and its strand.
* `Canon.PlatModel.framed_cuffBox_meridianAt`: the loop round the strand.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein Canon.Skein.Encircling
open LineKink (framed)

/-! ### Polar coordinates about a circle -/

/-- The horizontal circle of radius `1 / 100` about the origin. -/
def cuffCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  horizontalVec (((1 / 100 : ℝ) : ℂ) * unitLoop t)

theorem cuffCircle_eq (t : ℝ) :
    cuffCircle t = !₂[1 / 100 * cos (2 * π * t), 1 / 100 * sin (2 * π * t), 0] := by
  ext i
  fin_cases i <;> simp [cuffCircle, horizontalVec, unitLoop_eq, Complex.exp_re, Complex.exp_im]

theorem norm_cuffCircle (t : ℝ) : ‖cuffCircle t‖ = 1 / 100 := by
  rw [cuffCircle, norm_horizontalVec, norm_mul, norm_unitLoop]
  norm_num

theorem cuffCircle_mem_ball (t : ℝ) : cuffCircle t ∈ Metric.ball 0 (1 / 16) := by
  rw [mem_ball_zero_iff, norm_cuffCircle]
  norm_num

/-- Polar coordinates about that circle: the height, the angle and the distance from the circle. -/
def ringChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((1 / 100 + p 2) * sin (p 1)), (1 / 100 + p 2) * cos (p 1), p 0]

variable {p : EuclideanSpace ℝ (Fin 3)}

theorem contDiff_ringChart : ContDiff ℝ ∞ ringChart :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [ringChart] <;> fun_prop

theorem fderiv_ringChart (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ ringChart p v =
    !₂[-(v 2 * sin (p 1) + (1 / 100 + p 2) * v 1 * cos (p 1)),
      v 2 * cos (p 1) - (1 / 100 + p 2) * v 1 * sin (p 1), v 0] := by
  have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) => u 1)
    (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) => 1 / 100 + u 2)
    (EuclideanSpace.proj (𝕜 := ℝ) 2) p := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.const_add _
  ext i
  refine (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
    (contDiff_ringChart.differentiable (by simp) p).hasFDerivAt).fderiv v).symm.trans ?_
  fin_cases i
  · refine (DFunLike.congr_fun (h2.mul h1.sin).neg.fderiv v).trans ?_
    simp
    ring
  · refine (DFunLike.congr_fun (h2.mul h1.cos).fderiv v).trans ?_
    simp
    ring
  · exact DFunLike.congr_fun (EuclideanSpace.proj (𝕜 := ℝ) 0).fderiv v

theorem injective_fderiv_ringChart (hp : |p 2| < 1 / 200) : Injective (fderiv ℝ ringChart p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_ringChart] at hv
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) hv
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) hv
  have h2 : v 0 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) hv
  simp only [Matrix.cons_val, PiLp.zero_apply] at h0 h1
  have e := sin_sq_add_cos_sq (p 1)
  have e1 : (1 / 100 + p 2) * v 1 = 0 := by
    linear_combination -cos (p 1) * h0 - sin (p 1) * h1 - (1 / 100 + p 2) * v 1 * e
  have e2 : v 2 = 0 := by
    linear_combination cos (p 1) * h1 - sin (p 1) * h0 - v 2 * e
  ext i
  fin_cases i
  exacts [h2, (mul_eq_zero.1 e1).resolve_left (by linarith [(abs_lt.1 hp).1]), e2]

theorem injOn_ringChart : InjOn ringChart {p | ∀ i, |p i| < 1 / 200} := by
  intro p hp q hq h
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
  have h2 : p 0 = q 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  simp only [ringChart, Matrix.cons_val] at h0 h1
  have hp1 := abs_lt.1 (hp 1)
  have hq1 := abs_lt.1 (hq 1)
  have e : (1 / 100 + p 2) * sin (p 1 - q 1) = 0 := by
    rw [sin_sub]
    linear_combination -cos (q 1) * h0 - sin (q 1) * h1
  have e1 : p 1 = q 1 := sub_eq_zero.1 <|
    (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_gt_three]) (by linarith [pi_gt_three])).1
      ((mul_eq_zero.1 e).resolve_left (by linarith [(abs_lt.1 (hp 2)).1]))
  rw [e1] at h0 h1
  ext i
  fin_cases i
  exacts [h2, e1, show p 2 = q 2 by
    linear_combination cos (q 1) * h1 - sin (q 1) * h0 - (p 2 - q 2) * sin_sq_add_cos_sq (q 1)]

theorem ringChart_mem_ball (hp : ∀ i, |p i| < 1 / 200) :
    ringChart p ∈ Metric.ball 0 (1 / 16) := by
  have h0 := abs_lt.1 (hp 0)
  have h2 := abs_lt.1 (hp 2)
  have e : (-((1 / 100 + p 2) * sin (p 1))) ^ 2 + ((1 / 100 + p 2) * cos (p 1)) ^ 2 =
      (1 / 100 + p 2) ^ 2 := by
    linear_combination (1 / 100 + p 2) ^ 2 * sin_sq_add_cos_sq (p 1)
  rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, ringChart, Matrix.cons_val, e]
  nlinarith

/-- Near the circle its radial framings are the multiples of the last axis. -/
theorem exists_ringChart_eq_iff (hp : |p 2| < 1 / 200) (v : EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    (∃ t, ringChart p = cuffCircle t ∧ fderiv ℝ ringChart p v = a • cuffCircle t) ↔
      p 0 = 0 ∧ p 2 = 0 ∧ v = (a / 100) • vertical := by
  have hf : p 0 = 0 → p 2 = 0 → fderiv ℝ ringChart p ((a / 100) • vertical) = a • ringChart p := by
    intro h0 h2
    rw [fderiv_ringChart]
    ext i
    fin_cases i <;> simp [ringChart, vertical, h0, h2] <;> ring
  constructor
  · rintro ⟨t, h, hv⟩
    have h' := h
    rw [cuffCircle_eq] at h'
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h'
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h'
    have h2 : p 0 = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h'
    simp only [ringChart, Matrix.cons_val] at h0 h1
    have e : p 2 * (1 / 50 + p 2) = 0 := by
      linear_combination (1 / 100 * cos (2 * π * t) - (1 / 100 + p 2) * sin (p 1)) * h0 +
        (1 / 100 * sin (2 * π * t) + (1 / 100 + p 2) * cos (p 1)) * h1 -
        (1 / 100 + p 2) ^ 2 * sin_sq_add_cos_sq (p 1) +
        (1 / 100) ^ 2 * sin_sq_add_cos_sq (2 * π * t)
    have e' := (mul_eq_zero.1 e).resolve_right (by linarith [(abs_lt.1 hp).1])
    exact ⟨h2, e', injective_fderiv_ringChart hp (hv.trans (h ▸ (hf h2 e').symm))⟩
  · rintro ⟨h0, h2, rfl⟩
    have h : ringChart p = cuffCircle ((p 1 + π / 2) / (2 * π)) := by
      rw [cuffCircle_eq, mul_div_cancel₀ _ two_pi_pos.ne', cos_add_pi_div_two, sin_add_pi_div_two]
      ext i
      fin_cases i <;> simp [ringChart, h0, h2]
    exact ⟨_, h, h ▸ hf h0 h2⟩

/-! ### The base cuff -/

/-- Coordinates about the cap just below the foot `(-1, -1)`. -/
abbrev footChart : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  capChart (-1) (π + 1 / 16)

/-- The base cuff is a circle in these coordinates. -/
theorem baseCuffPoint_eq (t : ℝ) : baseCuffPoint t = footChart (cuffCircle t) := by
  rw [cuffCircle_eq]
  simp [baseCuffPoint, capChart]

/-- The base cuff with its radial framing stretched by `a / 100`. -/
def stretchedCuff (a : ℝ) : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint (footChart (cuffCircle t))
    (fderiv ℝ footChart (cuffCircle t) (a • cuffCircle t))

theorem isSpaceKnot_turnedCuff {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsSpaceKnot (fun t => footChart (cuffCircle t))
      fun t => fderiv ℝ footChart (cuffCircle t) (a • cuffCircle t + b • vertical) := by
  have h := isSpaceKnot_circle 0 (z := ((1 / 100 : ℝ) : ℂ)) (by norm_num) (ε := 1) (.inl rfl) hab
  simp only [one_mul, zero_add] at h
  exact isSpaceKnot_comp contDiff_capChart injOn_capChart
    (fun q hq => injective_fderiv_capChart hq) h cuffCircle_mem_ball

theorem isLinkIn_stretchedCuff {a : ℝ} (ha : a ≠ 0) :
    IsLinkIn (range baseCuffPoint) (stretchedCuff a) := by
  have h := (isSpaceKnot_turnedCuff (b := 0) (.inl ha)).isLinkIn (Y := range baseCuffPoint)
    fun t => ⟨t, baseCuffPoint_eq t⟩
  simp only [zero_smul, add_zero] at h
  exact h

/-- **The framing of the base cuff may be stretched and reversed**: it turns. -/
theorem spaceClass_union_stretchedCuff {R : Type*} [CommRing R] (A : Rˣ) {K : Canon.Knot}
    {k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} (hk : k '' endPoints = endPoints) (hK : K.1.image = platSet k)
    {T : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} (hT : IsLinkIn K.1.imageᶜ T)
    (hd : ∀ t, ∀ v ∈ T, v.proj ≠ baseCuffPoint t) {a : ℝ} (ha : a ≠ 0) :
    spaceClass K R A (T ∪ baseCuff) = spaceClass K R A (T ∪ stretchedCuff a) := by
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => cuffCircle p.2 :=
    horizontalVec.contDiff.comp (contDiff_const.mul (contDiff_unitLoop.comp contDiff_snd))
  have h := spaceClass_union_eq_of_family (R := R) (A := A) hT
    (P := fun p => footChart (cuffCircle p.2))
    (W := fun p => fderiv ℝ footChart (cuffCircle p.2)
      (((1 - p.1) * 100 + p.1 * a) • cuffCircle p.2 + (p.1 * (1 - p.1)) • vertical))
    (contDiff_capChart.comp hP)
    (((contDiff_capChart.fderiv_right (by simp)).comp hP).clm_apply
      ((ContDiff.smul (f := fun p : ℝ × ℝ => (1 - p.1) * 100 + p.1 * a) (by fun_prop) hP).add
        (ContDiff.smul (f := fun p : ℝ × ℝ => p.1 * (1 - p.1)) (by fun_prop) contDiff_const)))
    (fun u _ => isSpaceKnot_turnedCuff (a := (1 - u) * 100 + u * a) (b := u * (1 - u)) (by
      by_contra! h
      rcases mul_eq_zero.1 h.2 with h1 | h1
      · simp [h1] at h
      · simp [← sub_eq_zero.1 h1, ha] at h))
    (fun _ _ t => by
      rw [← baseCuffPoint_eq, hK]
      exact baseCuffPoint_notMem_platSet hk t)
    fun _ _ t v hv => baseCuffPoint_eq t ▸ hd t v hv
  have e : ∀ t, (100 : ℝ) • cuffCircle t = horizontalVec (unitLoop t) := fun t => by
    rw [cuffCircle, ← map_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_one_div_cancel (by norm_num), Complex.ofReal_one, one_mul]
  simp only [sub_zero, one_mul, zero_mul, add_zero, zero_smul, sub_self, mul_zero, zero_add, e] at h
  rw [baseCuff, cuff_eq_range]
  exact h

/-! ### The box -/

/-- The box round a strand of the base cuff, for `κ = ± 1 / 600`. -/
def cuffBox (κ : ℝ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  (footChart ∘ ringChart) ∘ boxMap (1 / 600) κ

theorem exists_isPositiveEmbedding_cuffBox :
    ∃ κ : ℝ, |κ| = 1 / 600 ∧ IsPositiveEmbedding (standardOrientation 3) (cuffBox κ) := by
  obtain ⟨ν, hν, h⟩ := exists_sign_isPositiveEmbedding (standardOrientation 3) (ρ := 1 / 200)
    (F := footChart ∘ ringChart) (by norm_num)
    (contDiff_capChart.comp contDiff_ringChart).contMDiff.contMDiffOn
    (injOn_capChart.comp injOn_ringChart fun p hp => ringChart_mem_ball hp) fun p hp => by
      rw [mfderiv_eq_fderiv, fderiv_comp _ (contDiff_capChart.differentiable (by simp) _)
        (contDiff_ringChart.differentiable (by simp) _)]
      have hi := (injective_fderiv_capChart (y₀ := -1) (φ := π + 1 / 16)
        (ringChart_mem_ball hp)).comp (injective_fderiv_ringChart (hp 2))
      exact ⟨hi, LinearMap.surjective_of_injective
        (f := ((fderiv ℝ footChart (ringChart p)).comp (fderiv ℝ ringChart p)).toLinearMap) hi⟩
  refine ⟨ν * (1 / 600), ?_, h _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  rcases hν with rfl | rfl <;> norm_num [abs_of_pos]

variable {κ : ℝ} {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}

theorem abs_boxMap_lt_of_abs_eq (hκ : |κ| = 1 / 600) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    |boxMap (1 / 600) κ p i| < 1 / 200 := by
  obtain ⟨h0, h1, h2⟩ := abs_boxMap_lt (δ := 1 / 600) (μ := κ) (by norm_num)
    (by rintro rfl; norm_num at hκ) p
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 600)] at h0 h1
  rw [hκ] at h2
  fin_cases i
  exacts [h0.trans_eq (by norm_num), h1.trans_eq (by norm_num), h2.trans_eq (by norm_num)]

/-- The box is below the plane. -/
theorem cuffBox_apply_two_neg (hκ : |κ| = 1 / 600) (p : EuclideanSpace ℝ (Fin 3)) :
    cuffBox κ p 2 < 0 := by
  have h := abs_boxMap_lt_of_abs_eq hκ p
  set q := boxMap (1 / 600) κ p
  have h0 := abs_lt.1 (h 0)
  have h2 := abs_lt.1 (h 2)
  show (1 + -((1 / 100 + q 2) * sin (q 1))) * sin (π + 1 / 16 + q 0) < 0
  rw [add_assoc, add_comm π, sin_add_pi, mul_neg, neg_lt_zero]
  have h3 : (1 / 100 + q 2) * sin (q 1) ≤ 1 / 100 + q 2 :=
    mul_le_of_le_one_right (by linarith) (sin_le_one _)
  exact mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three]))

/-- The box is off the plats. -/
theorem cuffBox_notMem_platSet (hκ : |κ| = 1 / 600) {k : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
    (hk : k '' endPoints = endPoints) (p : EuclideanSpace ℝ (Fin 3)) :
    cuffBox κ p ∉ platSet k := fun hm => by
  have h := abs_boxMap_lt_of_abs_eq hκ p
  have h1 := (capChart_mem_platSet hk (y₀ := -1) (φ := π + 1 / 16) (by norm_num)
    ⟨by linarith [pi_gt_three], le_rfl⟩ (ringChart_mem_ball h)).1 hm
  rw [horizontalPart_apply, Complex.ext_iff] at h1
  set q := boxMap (1 / 600) κ p
  have h2 : -((1 / 100 + q 2) * sin (q 1)) = 0 := h1.1
  have h3 : (1 / 100 + q 2) * cos (q 1) = 0 := h1.2
  have h4 : 0 < 1 / 100 + q 2 := by linarith [(abs_lt.1 (h 2)).1]
  nlinarith [sin_sq_add_cos_sq (q 1), mul_pos h4 h4]

theorem framed_cuffBox (κ : ℝ) (hq : q.1 ∈ modelBox) : framed (𝓡 3) (cuffBox κ) q =
    spaceFramedPoint (footChart (ringChart !₂[1 / 600 * q.1 0, 1 / 600 * q.1 1, κ * q.1 2]))
      (fderiv ℝ footChart (ringChart !₂[1 / 600 * q.1 0, 1 / 600 * q.1 1, κ * q.1 2])
        (fderiv ℝ ringChart !₂[1 / 600 * q.1 0, 1 / 600 * q.1 1, κ * q.1 2]
          !₂[1 / 600 * q.2 0, 1 / 600 * q.2 1, κ * q.2 2])) := by
  have h : fderiv ℝ (boxMap (1 / 600) κ) q.1 q.2 =
      !₂[1 / 600 * q.2 0, 1 / 600 * q.2 1, κ * q.2 2] := by
    simp [fderiv_boxMap_apply, Torus.deriv_squash_eq_one (hq _)]
  rw [← h, ← boxMap_of_mem hq]
  refine (tangentMap_spaceFramedPoint _ _ _).trans (congrArg (spaceFramedPoint _) ?_)
  rw [cuffBox, fderiv_comp _
      ((contDiff_capChart.comp contDiff_ringChart).differentiable (by simp) _)
      ((contDiff_boxMap _ _).differentiable (by simp) _),
    fderiv_comp _ (contDiff_capChart.differentiable (by simp) _)
      (contDiff_ringChart.differentiable (by simp) _)]
  rfl

theorem eq_of_spaceFramedPoint_eq {p w p' w' : EuclideanSpace ℝ (Fin 3)}
    (h : spaceFramedPoint p w = spaceFramedPoint p' w') : p = p' ∧ w = w' :=
  Prod.mk.inj (congrArg (fun v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
    ((v.1, v.2) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) h)

/-- **The base cuff meets the box in a straight strand.** -/
theorem framed_cuffBox_mem (hκ : |κ| = 1 / 600) (hq : q.1 ∈ modelBox) :
    framed (𝓡 3) (cuffBox κ) q ∈ stretchedCuff (100 * κ) ↔ q ∈ lineSet {0} := by
  have hp := abs_boxMap_lt_of_abs_eq hκ q.1
  rw [boxMap_of_mem hq] at hp
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    norm_num at hκ
  rw [framed_cuffBox κ hq]
  refine Iff.trans ⟨?_, ?_⟩ ((exists_ringChart_eq_iff (hp 2)
    !₂[1 / 600 * q.2 0, 1 / 600 * q.2 1, κ * q.2 2] (100 * κ)).trans
      (and_congr (by simp) (and_congr (by simp [hκ0]) ⟨fun h => ?_, fun h => ?_⟩)))
  · rintro ⟨t, h⟩
    obtain ⟨h1, h2⟩ := eq_of_spaceFramedPoint_eq h
    have h3 := injOn_capChart (cuffCircle_mem_ball t) (ringChart_mem_ball hp) h1
    exact ⟨t, h3.symm,
      (injective_fderiv_capChart (cuffCircle_mem_ball t) (h2.trans (by rw [h3]))).symm⟩
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, by rw [h2, h1]⟩
  · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
    have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
    simp [vertical, hκ0] at h0 h1 h2
    ext i
    fin_cases i <;> simp [vertical, h0, h1, h2]
  · rw [h]
    ext i
    fin_cases i <;> simp [vertical]

/-- A small circle round the strand in the sheet between the caps. -/
def strandLoop : Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint
    (footChart !₂[0, 1 / 100 + 1 / 800 * sin (2 * π * t), 1 / 800 * cos (2 * π * t)])
    (fderiv ℝ footChart !₂[0, 1 / 100 + 1 / 800 * sin (2 * π * t), 1 / 800 * cos (2 * π * t)]
      !₂[0, 1 / 600 * sin (2 * π * t), 1 / 600 * cos (2 * π * t)])

/-- That circle is the loop of the box. -/
theorem framed_cuffBox_meridianAt (hκ : |κ| = 1 / 600) :
    framed (𝓡 3) (cuffBox κ) '' meridianAt 0 = strandLoop := by
  obtain ⟨ν, hν, hk⟩ : ∃ ν : ℝ, (ν = 1 ∨ ν = -1) ∧ κ = -(ν / 600) := by
    rcases (abs_eq (by norm_num)).1 hκ with h | h
    exacts [⟨-1, .inr rfl, by rw [h]; norm_num⟩, ⟨1, .inl rfl, by rw [h]⟩]
  let G : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun θ => spaceFramedPoint
    (footChart !₂[0, 1 / 100 + 1 / 800 * sin θ, 1 / 800 * cos θ])
    (fderiv ℝ footChart !₂[0, 1 / 100 + 1 / 800 * sin θ, 1 / 800 * cos θ]
      !₂[0, 1 / 600 * sin θ, 1 / 600 * cos θ])
  have key : (framed (𝓡 3) (cuffBox κ) ∘ fun t =>
      (!₂[3 / 4 * cos t, 0, -(3 / 4 * sin t)], circlePt 1 t)) = G ∘ fun t => ν * t := by
    funext t
    have hs : sin (ν * t) = ν * sin t := by rcases hν with rfl | rfl <;> simp
    have hc : cos (ν * t) = cos t := by rcases hν with rfl | rfl <;> simp
    rw [comp_apply, framed_cuffBox κ (mem_modelBox_of_mem_meridianAt (τ := 0) (by simp) ⟨t, rfl⟩),
      hk, fderiv_ringChart]
    simp only [G, comp_apply, hs, hc]
    congr 2
    · ext i
      fin_cases i <;> simp [ringChart] <;> ring
    · congr 1
      ext i
      fin_cases i <;> simp [ringChart] <;> ring
    · ext i
      fin_cases i <;> simp [circlePt]
      ring
  rw [meridianAt, ← range_comp, key, Surjective.range_comp (fun t => ⟨ν * t, by
    rcases hν with rfl | rfl <;> simp⟩) G]
  exact (Surjective.range_comp (fun t => ⟨t / (2 * π), by field_simp⟩) G).symm

end Canon.PlatModel
