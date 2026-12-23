/-
The indices of the ends at chords of conormals.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ConormalFrames
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.FrameAngles
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.FrameFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The index of a chord

The linearised equation at a chord between conormals or fibres is given by frames of Lagrangian
planes.  Its index depends on the planes at the two ends alone, and it is constant when they move
and stay transverse.  So the directions can be moved to the two axes, where the frames are diagonal.

## Main definitions

* `ScaledHalfPlane.conormalPath`, `ScaledHalfPlane.IsTransverse`: the paths of frames.
* `ScaledHalfPlane.endNumber`: the index for given ends.

## Main results

* `ScaledHalfPlane.endIndex_of_conormal_conormal`, `ScaledHalfPlane.endIndex_of_fibre_conormal`,
  `ScaledHalfPlane.endIndex_of_conormal_fibre`: the indices of the three sorts of chords.
-/

open Set
open scoped ContDiff
open FloerAnalysis (CR.realSubspace Continuation.standardForm)

noncomputable section

namespace ScaledHalfPlane

/-- The path of frames with the factors `ℓ θ / π`. -/
def conormalPath (ℓ : ℝ) (f : ℝ → ℝ × (Fin 2 → ℝ)) (θ : ℝ) : (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ :=
  conormalMap (ℓ * θ / Real.pi) (f θ).1 (f θ).2

/-- The frames with the parameters `x` and `y` at the ends give transverse subspaces. -/
def IsTransverse (ℓ : ℝ) (x y : ℝ × (Fin 2 → ℝ)) : Prop :=
  endValue ℓ x.1 x.2 * endValue (-ℓ) y.1 y.2 ≠ (∑ j, x.2 j * y.2 j) ^ 2

variable {ℓ : ℝ} {f f' : ℝ → ℝ × (Fin 2 → ℝ)}

/-- The paths of these frames are tame. -/
theorem isTamePath_conormalPath (hℓ : ℓ ≠ 0) (hf : ContDiffOn ℝ ∞ f (Icc 0 Real.pi))
    (h : IsTransverse ℓ (f 0) (f Real.pi)) : IsTamePath (conormalPath ℓ f) where
  contDiffOn := contDiffOn_conormalMap (by fun_prop) hf
  tame θ _ v hv := by
    rw [conormalPath, conormalMap_I_smul]
    exact FloerAnalysis.Continuation.standardForm_pos fun h =>
      hv (eq_zero_of_conormalMap_eq_zero h)
  lagrangian a ha b hb :=
    ⟨standardForm_conormalMap _ _ _ ha hb, standardForm_conormalMap _ _ _ ha hb⟩
  transverse a ha b hb hab := by
    rw [conormalPath, conormalPath, mul_zero, zero_div, mul_div_cancel_right₀ _ Real.pi_ne_zero]
      at hab
    exact eq_zero_of_conormalMap_eq hℓ h ha hb hab

/-- **The index depends on the ends alone**, and it is constant when they move and stay
transverse. -/
theorem endIndex_conormalPath_eq (hℓ : ℓ ≠ 0) (hf : ContDiffOn ℝ ∞ f (Icc 0 Real.pi))
    (hf' : ContDiffOn ℝ ∞ f' (Icc 0 Real.pi)) {x y : ℝ → ℝ × (Fin 2 → ℝ)}
    (hx : ContDiffOn ℝ ∞ x (Icc 0 1)) (hy : ContDiffOn ℝ ∞ y (Icc 0 1))
    (hx0 : x 0 = f 0) (hx1 : x 1 = f' 0) (hy0 : y 0 = f Real.pi) (hy1 : y 1 = f' Real.pi)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsTransverse ℓ (x s) (y s)) :
    endIndex (twistTerm (conormalPath ℓ f)) = endIndex (twistTerm (conormalPath ℓ f')) := by
  let F (s θ : ℝ) : ℝ × (Fin 2 → ℝ) := (1 - s) • f θ + s • f' θ +
    ((1 - θ / Real.pi) • (x s - (1 - s) • x 0 - s • x 1) +
      (θ / Real.pi) • (y s - (1 - s) • y 0 - s • y 1))
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => F z.1 z.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => f z.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      hf.comp contDiffOn_snd fun z hz => hz.2
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => f' z.2) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      hf'.comp contDiffOn_snd fun z hz => hz.2
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => x z.1) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      hx.comp contDiffOn_fst fun z hz => hz.1
    have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => y z.1) (Icc 0 1 ×ˢ Icc 0 Real.pi) :=
      hy.comp contDiffOn_fst fun z hz => hz.1
    have h5 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => 1 - z.1) (Icc 0 1 ×ˢ Icc 0 Real.pi) := by fun_prop
    have h6 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.2 / Real.pi) (Icc 0 1 ×ˢ Icc 0 Real.pi) := by
      fun_prop
    exact ((h5.smul h1).add (contDiffOn_fst.smul h2)).add
      (((contDiffOn_const.sub h6).smul ((h3.sub (h5.smul contDiffOn_const)).sub
        (contDiffOn_fst.smul contDiffOn_const))).add
          (h6.smul ((h4.sub (h5.smul contDiffOn_const)).sub
            (contDiffOn_fst.smul contDiffOn_const))))
  refine endIndex_eq_of_family (G := fun s => conormalPath ℓ (F s))
    (contDiffOn_conormalMap (by fun_prop) hF) (fun s hs => isTamePath_conormalPath hℓ
      (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun θ hθ => ⟨hs, hθ⟩) ?_)
    (fun θ _ => ?_) (fun θ _ => ?_)
  · have h1 : F s 0 = x s := by
      simp only [F, hx0, hx1, zero_div, sub_zero, one_smul, zero_smul]
      module
    have h2 : F s Real.pi = y s := by
      simp only [F, hy0, hy1, div_self Real.pi_ne_zero, sub_self, one_smul, zero_smul]
      module
    rw [h1, h2]
    exact h s hs
  · have h1 : F 0 θ = f θ := by
      simp only [F, sub_zero, one_smul, zero_smul, sub_self, smul_zero, add_zero]
    rw [conormalPath, conormalPath, h1]
  · have h1 : F 1 θ = f' θ := by
      simp only [F, sub_self, one_smul, zero_smul, sub_zero, smul_zero, add_zero, zero_add]
    rw [conormalPath, conormalPath, h1]

/-- Frames of coordinate axes are diagonal. -/
theorem conormalMap_eq_expFrame (σ m : ℝ) {t : Fin 2 → ℝ} (ht : t 0 * t 1 = 0) :
    conormalMap σ m t = expFrame fun j => frameLog σ m (t j) := by
  have h : (t 0 : ℂ) * t 1 = 0 := by exact_mod_cast ht
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  rw [conormalMap_apply, expFrame_apply, exp_frameLog, Fin.sum_univ_two]
  fin_cases i
  · change (t 0 * v 0 + t 1 * v 1) * (t 0 : ℂ) -
        (σ + Complex.I) * (v 0 - m * (t 0 * v 0 + t 1 * v 1) * t 0) =
      ((t 0 : ℂ) ^ 2 - (σ + Complex.I) * (1 - m * (t 0 : ℂ) ^ 2)) * v 0
    linear_combination (v 1 + (σ + Complex.I) * m * v 1) * h
  · change (t 0 * v 0 + t 1 * v 1) * (t 1 : ℂ) -
        (σ + Complex.I) * (v 1 - m * (t 0 * v 0 + t 1 * v 1) * t 1) =
      ((t 1 : ℂ) ^ 2 - (σ + Complex.I) * (1 - m * (t 1 : ℂ) ^ 2)) * v 1
    linear_combination (v 0 + (σ + Complex.I) * m * v 0) * h

/-- The path with linear parameters between two given ends. -/
def linePath (x y : ℝ × (Fin 2 → ℝ)) (θ : ℝ) : ℝ × (Fin 2 → ℝ) :=
  x + (θ / Real.pi) • (y - x)

/-- The path with linear parameters is smooth. -/
theorem contDiff_linePath (x y : ℝ × (Fin 2 → ℝ)) : ContDiff ℝ ∞ (linePath x y) := by
  unfold linePath
  fun_prop

/-- The beginning of the path with linear parameters. -/
theorem linePath_zero (x y : ℝ × (Fin 2 → ℝ)) : linePath x y 0 = x := by
  simp [linePath]

/-- The end of the path with linear parameters. -/
theorem linePath_pi (x y : ℝ × (Fin 2 → ℝ)) : linePath x y Real.pi = y := by
  simp [linePath, Real.pi_ne_zero]

/-- The index for given ends. -/
def endNumber (ℓ : ℝ) (x y : ℝ × (Fin 2 → ℝ)) : ℤ :=
  endIndex (twistTerm (conormalPath ℓ (linePath x y)))

/-- The index of a path is that of its ends. -/
theorem endIndex_eq_endNumber (hℓ : ℓ ≠ 0) (hf : ContDiffOn ℝ ∞ f (Icc 0 Real.pi))
    (h : IsTransverse ℓ (f 0) (f Real.pi)) :
    endIndex (twistTerm (conormalPath ℓ f)) = endNumber ℓ (f 0) (f Real.pi) :=
  endIndex_conormalPath_eq hℓ hf (contDiff_linePath _ _).contDiffOn (x := fun _ => f 0)
    (y := fun _ => f Real.pi) contDiffOn_const contDiffOn_const rfl (linePath_zero _ _).symm rfl
    (linePath_pi _ _).symm fun _ _ => h

/-- The index is constant when the ends move. -/
theorem endNumber_eq (hℓ : ℓ ≠ 0) {x y : ℝ → ℝ × (Fin 2 → ℝ)} (hx : ContDiffOn ℝ ∞ x (Icc 0 1))
    (hy : ContDiffOn ℝ ∞ y (Icc 0 1)) (h : ∀ s ∈ Icc (0 : ℝ) 1, IsTransverse ℓ (x s) (y s)) :
    endNumber ℓ (x 0) (y 0) = endNumber ℓ (x 1) (y 1) :=
  endIndex_conormalPath_eq hℓ (contDiff_linePath _ _).contDiffOn (contDiff_linePath _ _).contDiffOn
    hx hy (linePath_zero _ _).symm (linePath_zero _ _).symm (linePath_pi _ _).symm
    (linePath_pi _ _).symm h

/-- **The index for ends on the two axes.** -/
theorem endNumber_axes (hℓ : 0 < ℓ) {m m' x y : ℝ} (hx : endValue ℓ m ![x, 0] ≠ 0)
    (hy : endValue (-ℓ) m' ![0, y] ≠ 0) : endNumber ℓ (m, ![x, 0]) (m', ![0, y]) =
      (if endValue ℓ m ![x, 0] < 0 then 2 else 1) +
        if endValue (-ℓ) m' ![0, y] < 0 then 1 else 0 := by
  have hx' : endValue ℓ m ![x, 0] = x ^ 2 + ℓ * (1 - m * x ^ 2) := by
    simp [endValue, Fin.sum_univ_two]
  have hy' : endValue (-ℓ) m' ![0, y] = y ^ 2 - ℓ * (1 - m' * y ^ 2) := by
    simp only [endValue, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let k (θ : ℝ) : ℝ := m + θ / Real.pi * (m' - m)
  let t (θ : ℝ) : Fin 2 → ℝ := ![x * (1 - Real.smoothTransition (2 * θ / Real.pi)),
    y * Real.smoothTransition (2 * θ / Real.pi - 1)]
  have hk : ContDiff ℝ ∞ k := by fun_prop
  have ht (j : Fin 2) : ContDiff ℝ ∞ fun θ => t θ j := by
    have h1 : ContDiff ℝ ∞ fun θ : ℝ => 2 * θ / Real.pi := by fun_prop
    fin_cases j
    · exact contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp h1))
    · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp (h1.sub contDiff_const))
  have hk0 : k 0 = m := by simp [k]
  have hkπ : k Real.pi = m' := by simp [k, Real.pi_ne_zero]
  have ht0 : t 0 = ![x, 0] := by
    simp [t, Real.smoothTransition.zero_of_nonpos]
  have htπ : t Real.pi = ![0, y] := by
    have h1 : 2 * Real.pi / Real.pi = 2 := mul_div_cancel_right₀ _ Real.pi_ne_zero
    simp only [t, h1, Real.smoothTransition.one_of_one_le one_le_two]
    norm_num
  have htt (θ : ℝ) : t θ 0 * t θ 1 = 0 := by
    rcases le_total (2 * θ / Real.pi) 1 with h | h
    · simp [t, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
    · simp [t, Real.smoothTransition.one_of_one_le h]
  have h1 : IsTransverse ℓ (k 0, t 0) (k Real.pi, t Real.pi) := by
    rw [hk0, hkπ, ht0, htπ, IsTransverse]
    simpa [Fin.sum_univ_two] using ⟨hx, hy⟩
  have h2 := endIndex_eq_endNumber hℓ.ne' (hk.prodMk (contDiff_pi.2 ht)).contDiffOn h1
  rw [hk0, hkπ, ht0, htπ] at h2
  rw [← h2]
  let L (θ : ℝ) (j : Fin 2) : ℂ := frameLog (ℓ * θ / Real.pi) (k θ) (t θ j)
  have h3 : conormalPath ℓ (fun θ => (k θ, t θ)) = fun θ => expFrame (L θ) :=
    funext fun θ => conormalMap_eq_expFrame _ _ (htt θ)
  have hL : ContDiff ℝ ∞ L := contDiff_pi.2 fun j => contDiff_frameLog (by fun_prop) hk (ht j)
  have h4 (j : Fin 2) : L 0 j = frameLog 0 m (![x, 0] j) := by
    simp only [L, mul_zero, zero_div, hk0, ht0]
  have h5 (j : Fin 2) : L Real.pi j = frameLog ℓ m' (![0, y] j) := by
    simp only [L, mul_div_cancel_right₀ _ Real.pi_ne_zero, hkπ, htπ]
  obtain ⟨h6, h7⟩ := floor_first (m' := m') hℓ (hx' ▸ hx)
  obtain ⟨h8, h9⟩ := floor_second (m := m) hℓ (hy' ▸ hy)
  rw [h3, endIndex_expFrame hL.contDiffOn fun j => ?_, Fin.sum_univ_two, hx', hy', ← h7, ← h9]
  · simp only [h4, h5]
    rfl
  · rw [h4, h5]
    fin_cases j
    · exact h6
    · exact h8

/-- The vector `t` turned by the angle `a`. -/
def planeTurn (a : ℝ) (t : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.cos a * t 0 - Real.sin a * t 1, Real.sin a * t 0 + Real.cos a * t 1]

/-- Rotations keep products. -/
theorem sum_planeTurn_mul (a : ℝ) (t t' : Fin 2 → ℝ) :
    ∑ j, planeTurn a t j * planeTurn a t' j = ∑ j, t j * t' j := by
  simp only [planeTurn, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (t 0 * t' 0 + t 1 * t' 1) * Real.sin_sq_add_cos_sq a

/-- Rotations keep the values of the ends. -/
theorem endValue_planeTurn (a m : ℝ) (t : Fin 2 → ℝ) :
    endValue ℓ m (planeTurn a t) = endValue ℓ m t := by
  have h := sum_planeTurn_mul a t t
  simp only [← pow_two] at h
  rw [endValue, endValue, h]

/-- Rotations do not change the index. -/
theorem endNumber_planeTurn (hℓ : ℓ ≠ 0) {m m' : ℝ} {t t' : Fin 2 → ℝ}
    (h : IsTransverse ℓ (m, t) (m', t')) (a : ℝ) :
    endNumber ℓ (m, t) (m', t') = endNumber ℓ (m, planeTurn a t) (m', planeTurn a t') := by
  have h1 (t : Fin 2 → ℝ) : ContDiff ℝ ∞ fun s => planeTurn (s * a) t := contDiff_pi.2 fun j => by
    fin_cases j
    · change ContDiff ℝ ∞ fun s : ℝ => Real.cos (s * a) * t 0 - Real.sin (s * a) * t 1
      fun_prop
    · change ContDiff ℝ ∞ fun s : ℝ => Real.sin (s * a) * t 0 + Real.cos (s * a) * t 1
      fun_prop
  have h2 := endNumber_eq hℓ (contDiff_const.prodMk (h1 t)).contDiffOn
    (contDiff_const.prodMk (h1 t')).contDiffOn (x := fun s => (m, planeTurn (s * a) t))
    (y := fun s => (m', planeTurn (s * a) t')) fun s _ => by
      rw [IsTransverse, endValue_planeTurn, endValue_planeTurn, sum_planeTurn_mul]
      exact h
  have h3 (t : Fin 2 → ℝ) : planeTurn 0 t = t := funext fun j => by
    fin_cases j <;> simp [planeTurn]
  simpa only [zero_mul, one_mul, h3] using h2

/-- A unit vector can be turned to each of the axes. -/
theorem exists_planeTurn_eq {t : Fin 2 → ℝ} (h : ∑ j, t j ^ 2 = 1) :
    (∃ a, planeTurn a t = ![1, 0]) ∧ ∃ a, planeTurn a t = ![0, 1] := by
  rw [Fin.sum_univ_two] at h
  have h1 : ‖(⟨t 0, t 1⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
  have h2 : Real.cos θ = t 0 := (Complex.exp_ofReal_mul_I_re θ).symm.trans (congrArg _ hθ)
  have h3 : Real.sin θ = t 1 := (Complex.exp_ofReal_mul_I_im θ).symm.trans (congrArg _ hθ)
  refine ⟨⟨-θ, ?_⟩, ⟨Real.pi / 2 - θ, ?_⟩⟩
  · rw [planeTurn, Real.cos_neg, Real.sin_neg, h2, h3]
    congr 1
    · linarith
    · congr 1
      ring
  · rw [planeTurn, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, h2, h3]
    congr 1
    · ring
    · congr 1
      linarith

/-- The parameters with the direction `t` and the value `b`. -/
def withValue (ℓ b : ℝ) (t : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) :=
  ((1 + (∑ j, t j ^ 2 - b) / ℓ) / ∑ j, t j ^ 2, t)

/-- The value of these parameters. -/
theorem endValue_withValue (hℓ : ℓ ≠ 0) {t : Fin 2 → ℝ} (ht : ∑ j, t j ^ 2 ≠ 0) (b : ℝ) :
    endValue ℓ (withValue ℓ b t).1 t = b := by
  rw [endValue, withValue]
  field_simp
  ring

/-- Parameters are given by their direction and their value. -/
theorem withValue_endValue (hℓ : ℓ ≠ 0) {t : Fin 2 → ℝ} (ht : ∑ j, t j ^ 2 ≠ 0) (m : ℝ) :
    withValue ℓ (endValue ℓ m t) t = (m, t) := by
  rw [endValue, withValue]
  refine Prod.ext ?_ rfl
  field_simp
  ring

/-- The index is constant when the values and the second direction move. -/
theorem endNumber_withValue_eq (hℓ : ℓ ≠ 0) {a b : ℝ → ℝ} {t : ℝ → Fin 2 → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (ht : ContDiff ℝ ∞ t)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j, t s j ^ 2 ≠ 0)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, a s * b s ≠ t s 0 ^ 2) :
    endNumber ℓ (withValue ℓ (a 0) ![1, 0]) (withValue (-ℓ) (b 0) (t 0)) =
      endNumber ℓ (withValue ℓ (a 1) ![1, 0]) (withValue (-ℓ) (b 1) (t 1)) := by
  have h1 : ContDiff ℝ ∞ fun s => ∑ j, t s j ^ 2 :=
    ContDiff.sum fun j _ => (contDiff_pi.1 ht j).pow 2
  refine endNumber_eq hℓ (x := fun s => withValue ℓ (a s) ![1, 0])
    (y := fun s => withValue (-ℓ) (b s) (t s)) ?_ ?_ fun s hs => ?_
  · exact (((contDiff_const.add ((contDiff_const.sub ha).div_const _)).div_const _).prodMk
      contDiff_const).contDiffOn
  · exact ((contDiff_const.add ((h1.sub hb).div_const _)).contDiffOn.div h1.contDiffOn
      hn).prodMk ht.contDiffOn
  · change endValue ℓ (withValue ℓ (a s) ![1, 0]).1 ![1, 0] *
      endValue (-ℓ) (withValue (-ℓ) (b s) (t s)).1 (t s) ≠ (∑ j, ![1, 0] j * t s j) ^ 2
    rw [endValue_withValue hℓ (by simp [Fin.sum_univ_two]), endValue_withValue (neg_ne_zero.2 hℓ)
      (hn s hs)]
    simpa [Fin.sum_univ_two] using hd s hs

/-- The index when the second direction can be turned until it is normal to the first. -/
theorem endNumber_of_forall_ne (hℓ : 0 < ℓ) {a b p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, a * b ≠ ((1 - s) * p) ^ 2) :
    endNumber ℓ (withValue ℓ a ![1, 0]) (withValue (-ℓ) b ![p, q]) =
      (if a < 0 then 2 else 1) + if b < 0 then 1 else 0 := by
  obtain ⟨ε, hε, hεq⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ 0 ≤ ε * q := by
    rcases le_total 0 q with hq | hq
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  let t (s : ℝ) : Fin 2 → ℝ := ![(1 - s) * p, (1 - s) * q + s * ε]
  have ht : ContDiff ℝ ∞ t := contDiff_pi.2 fun j => by
    fin_cases j
    · change ContDiff ℝ ∞ fun s : ℝ => (1 - s) * p
      fun_prop
    · change ContDiff ℝ ∞ fun s : ℝ => (1 - s) * q + s * ε
      fun_prop
  have h1 := endNumber_withValue_eq hℓ.ne' (a := fun _ => a) (b := fun _ => b) contDiff_const
    contDiff_const ht (fun s hs => ?_) fun s hs => ?_
  · have h2 : t 0 = ![p, q] := by simp [t]
    have h3 : t 1 = ![0, ε] := by simp [t]
    have h4 : a * b ≠ 0 := by simpa using h 1 (right_mem_Icc.2 zero_le_one)
    have h5 : endValue ℓ (withValue ℓ a ![1, 0]).1 ![1, 0] = a :=
      endValue_withValue hℓ.ne' (by simp [Fin.sum_univ_two]) _
    have h6 : endValue (-ℓ) (withValue (-ℓ) b ![0, ε]).1 ![0, ε] = b :=
      endValue_withValue (neg_ne_zero.2 hℓ.ne') (by simp [Fin.sum_univ_two, hε]) _
    rw [h2, h3] at h1
    have h7 := endNumber_axes hℓ (h5.trans_ne (left_ne_zero_of_mul h4))
      (h6.trans_ne (right_ne_zero_of_mul h4))
    rw [h5, h6] at h7
    exact h1.trans h7
  · have h2 : ∑ j, t s j ^ 2 = (1 - s) ^ 2 * (p ^ 2 + q ^ 2) + 2 * (s * (1 - s)) * (ε * q) +
        s ^ 2 * ε ^ 2 := by
      simp only [t, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [h2, hpq, hε]
    have h3 := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2)) hεq
    nlinarith [sq_nonneg (2 * s - 1)]
  · exact h s hs

/-- **The index for unit vectors** of which one is on the first axis. -/
theorem endNumber_unit (hℓ : 0 < ℓ) {a b p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1)
    (h : a * b - p ^ 2 ≠ 0) :
    endNumber ℓ (withValue ℓ a ![1, 0]) (withValue (-ℓ) b ![p, q]) =
      if a * b - p ^ 2 < 0 then 2 else if a + b < 0 then 3 else 1 := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 ≤ r * (a - b) ∧ a * b < r ^ 2 := by
      have h2 : a * b < (1 + |a * b|) ^ 2 := by nlinarith [le_abs_self (a * b), abs_nonneg (a * b)]
      rcases le_total b a with h3 | h3
      · exact ⟨_, mul_nonneg (by positivity) (sub_nonneg.2 h3), h2⟩
      · exact ⟨-(1 + |a * b|), by nlinarith [abs_nonneg (a * b)], by rwa [neg_sq]⟩
    have h2 : (a + r) * (b - r) < 0 := by linarith
    have h3 := endNumber_withValue_eq hℓ.ne' (a := fun s => a + s * r) (b := fun s => b - s * r)
      (t := fun _ => ![p, q]) (by fun_prop) (by fun_prop) contDiff_const
      (fun s _ => by simp [Fin.sum_univ_two, hpq]) fun s hs h3 => by
        have h4 : (a + s * r) * (b - s * r) = p ^ 2 := h3
        nlinarith [mul_nonneg hs.1 hr, sq_nonneg (s * r)]
    simp only [zero_mul, add_zero, sub_zero, one_mul] at h3
    rw [h3, endNumber_of_forall_ne hℓ hpq fun s _ h4 => by nlinarith [sq_nonneg ((1 - s) * p)],
      if_pos h1]
    rcases lt_or_ge (a + r) 0 with h4 | h4
    · rw [if_pos h4, if_neg (by nlinarith)]
      rfl
    · rw [if_neg h4.not_gt, if_pos (by nlinarith)]
      rfl
  · rw [endNumber_of_forall_ne hℓ hpq fun s hs h2 => by
      nlinarith [mul_nonneg (mul_nonneg hs.1 (by linarith [hs.2] : 0 ≤ 2 - s)) (sq_nonneg p)],
      if_neg h1.not_gt]
    have h2 : 0 < a * b := by nlinarith [sq_nonneg p]
    rcases lt_or_ge a 0 with h3 | h3
    · have h4 : b < 0 := by nlinarith
      rw [if_pos h3, if_pos h4, if_pos (add_neg h3 h4)]
      rfl
    · have h4 : 0 < b := by nlinarith
      rw [if_neg h3.not_gt, if_neg h4.not_gt, if_neg (by linarith)]
      rfl

section Main

variable {E : ℝ → (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ} {m : ℝ → ℝ} {t : ℝ → Fin 2 → ℝ}

/-- The index of a path of frames of conormal planes is that of its ends. -/
theorem isTamePath_and_endIndex_eq_endNumber (hℓ : ℓ ≠ 0)
    (hm : ContDiffOn ℝ ∞ m (Icc 0 Real.pi)) (ht : ContDiffOn ℝ ∞ t (Icc 0 Real.pi))
    (hE : ContDiffOn ℝ ∞ E (Icc 0 Real.pi))
    (htame : ∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
      0 < Continuation.standardForm 2 (E θ v) (E θ (Complex.I • v)))
    (hreal : ∀ θ ∈ Icc 0 Real.pi, ∀ a : Fin 2 → ℝ,
      E θ (fun i => (a i : ℂ)) = conormalFrame (ℓ * θ / Real.pi) (m θ) (t θ) a)
    (h : IsTransverse ℓ (m 0, t 0) (m Real.pi, t Real.pi)) :
    IsTamePath E ∧
      endIndex (twistTerm E) = endNumber ℓ (m 0, t 0) (m Real.pi, t Real.pi) := by
  have h1 (θ : ℝ) (hθ : θ ∈ Icc 0 Real.pi) (a : Fin 2 → ℂ) (ha : a ∈ CR.realSubspace 2) :
      E θ a = conormalPath ℓ (fun θ => (m θ, t θ)) θ a := by
    obtain ⟨a, rfl⟩ := exists_ofReal_eq ha
    exact (hreal θ hθ a).trans (conormalMap_ofReal _ _ _ _).symm
  have hf := hm.prodMk ht
  have h2 := isTamePath_conormalPath hℓ hf h
  have h0 := left_mem_Icc.2 Real.pi_pos.le
  have hπ := right_mem_Icc.2 Real.pi_pos.le
  obtain ⟨h3, h4⟩ := isTamePath_and_endIndex_eq hE htame (fun θ hθ a ha b hb => by
    rw [h1 θ hθ a ha, h1 θ hθ b hb]
    exact standardForm_conormalMap _ _ _ ha hb) (fun a ha b hb hab => by
      rw [h1 0 h0 a ha, h1 _ hπ b hb] at hab
      exact h2.transverse a ha b hb hab) (E' := conormalPath ℓ fun θ => (m θ, t θ))
    fun θ hθ v => by
      rw [h1 θ hθ _ (reVector_mem v), h1 θ hθ _ (imVector_mem v), conormalPath,
        ← conormalMap_I_smul, ← map_add, reVector_add_imVector]
  exact ⟨h3, h4.trans (endIndex_eq_endNumber hℓ hf h)⟩

/-- A chord between two conormals: the index is the Morse index of the chord, raised by one. -/
theorem endIndex_of_conormal_conormal (hℓ : 0 < ℓ) (hm : ContDiffOn ℝ ∞ m (Icc 0 Real.pi))
    (ht : ContDiffOn ℝ ∞ t (Icc 0 Real.pi)) (hE : ContDiffOn ℝ ∞ E (Icc 0 Real.pi))
    (htame : ∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
      0 < Continuation.standardForm 2 (E θ v) (E θ (Complex.I • v)))
    (hreal : ∀ θ ∈ Icc 0 Real.pi, ∀ a : Fin 2 → ℝ,
      E θ (fun i => (a i : ℂ)) = conormalFrame (ℓ * θ / Real.pi) (m θ) (t θ) a)
    (h0 : ∑ j, t 0 j ^ 2 = 1) (h1 : ∑ j, t Real.pi j ^ 2 = 1) {α β c : ℝ}
    (hα : α = 1 - ℓ * (m 0 - 1)) (hβ : β = 1 + ℓ * (m Real.pi - 1))
    (hc : c = ∑ j, t 0 j * t Real.pi j) (hd : α * β - c ^ 2 ≠ 0) :
    IsTamePath E ∧ endIndex (twistTerm E) =
      if α * β - c ^ 2 < 0 then 2 else if α + β < 0 then 3 else 1 := by
  have hα' : endValue ℓ (m 0) (t 0) = α := by rw [endValue, h0, hα]; ring
  have hβ' : endValue (-ℓ) (m Real.pi) (t Real.pi) = β := by rw [endValue, h1, hβ]; ring
  have h2 : IsTransverse ℓ (m 0, t 0) (m Real.pi, t Real.pi) := by
    rw [IsTransverse, hα', hβ', ← hc]
    exact sub_ne_zero.1 hd
  obtain ⟨h3, h4⟩ :=
    isTamePath_and_endIndex_eq_endNumber hℓ.ne' hm ht hE htame hreal h2
  refine ⟨h3, h4.trans ?_⟩
  obtain ⟨a, ha⟩ := (exists_planeTurn_eq h0).1
  have h5 : ∑ j, planeTurn a (t Real.pi) j ^ 2 = 1 := by
    have := sum_planeTurn_mul a (t Real.pi) (t Real.pi)
    simp only [← pow_two] at this
    rw [this, h1]
  have h6 : planeTurn a (t Real.pi) 0 = c := by
    rw [hc, ← sum_planeTurn_mul a, ha]
    simp [Fin.sum_univ_two]
  have h7 : planeTurn a (t Real.pi) = ![c, planeTurn a (t Real.pi) 1] := funext fun j => by
    fin_cases j
    · exact h6
    · rfl
  have h8 : (m 0, (![1, 0] : Fin 2 → ℝ)) = withValue ℓ α ![1, 0] := by
    rw [← hα', ← endValue_planeTurn a, ha]
    exact (withValue_endValue hℓ.ne' (by simp [Fin.sum_univ_two]) _).symm
  have h9 : (m Real.pi, planeTurn a (t Real.pi)) = withValue (-ℓ) β (planeTurn a (t Real.pi)) := by
    rw [← hβ', ← endValue_planeTurn a]
    exact (withValue_endValue (neg_ne_zero.2 hℓ.ne') (by rw [h5]; exact one_ne_zero) _).symm
  rw [endNumber_planeTurn hℓ.ne' h2 a, ha, h8, h9, h7]
  refine endNumber_unit hℓ ?_ hd
  rw [← h5, Fin.sum_univ_two, h6]

/-- A chord from a fibre to a conormal. -/
theorem endIndex_of_fibre_conormal (hℓ : 0 < ℓ) (hm : ContDiffOn ℝ ∞ m (Icc 0 Real.pi))
    (ht : ContDiffOn ℝ ∞ t (Icc 0 Real.pi)) (hE : ContDiffOn ℝ ∞ E (Icc 0 Real.pi))
    (htame : ∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
      0 < Continuation.standardForm 2 (E θ v) (E θ (Complex.I • v)))
    (hreal : ∀ θ ∈ Icc 0 Real.pi, ∀ a : Fin 2 → ℝ,
      E θ (fun i => (a i : ℂ)) = conormalFrame (ℓ * θ / Real.pi) (m θ) (t θ) a)
    (h0 : t 0 = 0) (h1 : ∑ j, t Real.pi j ^ 2 = 1) {β : ℝ} (hβ : β = 1 + ℓ * (m Real.pi - 1))
    (hd : β ≠ 0) :
    IsTamePath E ∧ endIndex (twistTerm E) = if β < 0 then 2 else 1 := by
  have hα' : endValue ℓ (m 0) (t 0) = ℓ := by simp [endValue, h0]
  have hβ' : endValue (-ℓ) (m Real.pi) (t Real.pi) = β := by rw [endValue, h1, hβ]; ring
  have h2 : IsTransverse ℓ (m 0, t 0) (m Real.pi, t Real.pi) := by
    rw [IsTransverse, hα', hβ', h0]
    simpa using ⟨hℓ.ne', hd⟩
  obtain ⟨h3, h4⟩ :=
    isTamePath_and_endIndex_eq_endNumber hℓ.ne' hm ht hE htame hreal h2
  refine ⟨h3, h4.trans ?_⟩
  obtain ⟨a, ha⟩ := (exists_planeTurn_eq h1).2
  have h5 : planeTurn a (t 0) = ![0, 0] := by simp [planeTurn, h0]
  rw [← endValue_planeTurn a, h5] at hα'
  rw [← endValue_planeTurn a, ha] at hβ'
  rw [endNumber_planeTurn hℓ.ne' h2 a, ha, h5, endNumber_axes hℓ (hα'.trans_ne hℓ.ne')
    (hβ'.trans_ne hd), hα', hβ', if_neg hℓ.not_gt]
  split_ifs <;> rfl

/-- A chord from a conormal to a fibre. -/
theorem endIndex_of_conormal_fibre (hℓ : 0 < ℓ) (hm : ContDiffOn ℝ ∞ m (Icc 0 Real.pi))
    (ht : ContDiffOn ℝ ∞ t (Icc 0 Real.pi)) (hE : ContDiffOn ℝ ∞ E (Icc 0 Real.pi))
    (htame : ∀ θ ∈ Icc 0 Real.pi, ∀ v, v ≠ 0 →
      0 < Continuation.standardForm 2 (E θ v) (E θ (Complex.I • v)))
    (hreal : ∀ θ ∈ Icc 0 Real.pi, ∀ a : Fin 2 → ℝ,
      E θ (fun i => (a i : ℂ)) = conormalFrame (ℓ * θ / Real.pi) (m θ) (t θ) a)
    (h0 : ∑ j, t 0 j ^ 2 = 1) (h1 : t Real.pi = 0) {α : ℝ} (hα : α = 1 - ℓ * (m 0 - 1))
    (hd : α ≠ 0) :
    IsTamePath E ∧ endIndex (twistTerm E) = if α < 0 then 3 else 2 := by
  have hα' : endValue ℓ (m 0) (t 0) = α := by rw [endValue, h0, hα]; ring
  have hβ' : endValue (-ℓ) (m Real.pi) (t Real.pi) = -ℓ := by simp [endValue, h1]
  have h2 : IsTransverse ℓ (m 0, t 0) (m Real.pi, t Real.pi) := by
    rw [IsTransverse, hα', hβ', h1]
    simpa using ⟨hd, hℓ.ne'⟩
  obtain ⟨h3, h4⟩ :=
    isTamePath_and_endIndex_eq_endNumber hℓ.ne' hm ht hE htame hreal h2
  refine ⟨h3, h4.trans ?_⟩
  obtain ⟨a, ha⟩ := (exists_planeTurn_eq h0).1
  have h5 : planeTurn a (t Real.pi) = ![0, 0] := by simp [planeTurn, h1]
  rw [← endValue_planeTurn a, ha] at hα'
  rw [← endValue_planeTurn a, h5] at hβ'
  rw [endNumber_planeTurn hℓ.ne' h2 a, ha, h5, endNumber_axes hℓ (hα'.trans_ne hd)
    (hβ'.trans_ne (neg_ne_zero.2 hℓ.ne')), hα', hβ', if_pos (neg_neg_of_pos hℓ)]
  split_ifs <;> rfl

end Main

end ScaledHalfPlane

end
