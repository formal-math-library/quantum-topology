/-
A reflection of the ring around the crossing of two sheets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingSheets

/-!
# A reflection of the ring

The ring is a circle times a ball, and its boundary meets the holes in four circles.  A reflection
of the circle, with a reflection of the ball which is followed by half a turn on one side, is a map
of the ring that preserves the orientation and exchanges two of the four circles.

## Main definition

* `FurtherProofs.PropertyP.ringFlip`: the map.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.IsRing.comp_ringFlip`: the reflected ring.
* `FurtherProofs.PropertyP.HoledCylinder.IsRing.withHole`: other holes in a ring.
* `FurtherProofs.PropertyP.isSquareTimes_foldHole`: the reflection respects the fold.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A path around zero in the lower half of the plane. -/
def sidePath (x β : ℝ) : ℂ := x - β * Complex.I

/-- A function which is `1` at zero and `0` far away. -/
def sideBump (x : ℝ) : ℝ := Real.smoothTransition (1 - 4 * x ^ 2)

/-- Half a turn, from `1` to `-1`. -/
def flipTurn (x : ℝ) : ℂ := -(sidePath x (sideBump x) / ‖sidePath x (sideBump x)‖)

/-- **The reflection of the ring.** -/
def ringFlip (q : ℂ × ℂ) : ℂ × ℂ := (conj q.1, flipTurn (Real.log ‖q.1‖) * conj q.2)

theorem sidePath_ne_zero {x β : ℝ} (h : x = 0 → β ≠ 0) : sidePath x β ≠ 0 := fun h0 => by
  have h1 : x = 0 := by simpa [sidePath] using congrArg Complex.re h0
  exact h h1 (by simpa [sidePath] using congrArg Complex.im h0)

theorem sideBump_zero : sideBump 0 = 1 := by
  simp [sideBump]

theorem sideBump_of_le {x : ℝ} (h : 1 / 2 ≤ |x|) : sideBump x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])

theorem sidePath_sideBump_ne_zero (x : ℝ) : sidePath x (sideBump x) ≠ 0 :=
  sidePath_ne_zero fun h => by
    rw [h, sideBump_zero]
    exact one_ne_zero

@[simp] theorem norm_flipTurn (x : ℝ) : ‖flipTurn x‖ = 1 := by
  rw [flipTurn, norm_neg, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 (sidePath_sideBump_ne_zero x))]

theorem flipTurn_of_le {x : ℝ} (h : x ≤ -(1 / 2)) : flipTurn x = 1 := by
  have h1 : sidePath x (sideBump x) = x := by
    rw [sideBump_of_le (le_abs.2 (.inr (by linarith))), sidePath]
    simp
  have h2 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  rw [flipTurn, h1, Complex.norm_real, Real.norm_of_nonpos (by linarith), Complex.ofReal_neg,
    div_neg, div_self h2, neg_neg]

theorem flipTurn_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : flipTurn x = -1 := by
  have h1 : sidePath x (sideBump x) = x := by
    rw [sideBump_of_le (le_abs.2 (.inl h)), sidePath]
    simp
  have h2 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  rw [flipTurn, h1, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_self h2]

theorem contDiff_flipTurn : ContDiff ℝ ∞ flipTurn := by
  have h1 : ContDiff ℝ ∞ fun x => sidePath x (sideBump x) := by
    unfold sidePath sideBump
    exact Complex.ofRealCLM.contDiff.sub ((Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp (by fun_prop))).mul contDiff_const)
  unfold flipTurn
  simp only [div_eq_mul_inv]
  exact (h1.mul ((Complex.ofRealCLM.contDiff.comp (h1.norm ℝ sidePath_sideBump_ne_zero)).inv
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sidePath_sideBump_ne_zero x)))).neg

@[simp] theorem norm_ringFlip_fst (q : ℂ × ℂ) : ‖(ringFlip q).1‖ = ‖q.1‖ := Complex.norm_conj _

@[simp] theorem norm_ringFlip_snd (q : ℂ × ℂ) : ‖(ringFlip q).2‖ = ‖q.2‖ := by
  rw [ringFlip, norm_mul, norm_flipTurn, one_mul, Complex.norm_conj]

/-- The reflection is an involution. -/
@[simp] theorem ringFlip_ringFlip (q : ℂ × ℂ) : ringFlip (ringFlip q) = q := by
  have h1 := norm_ringFlip_fst q
  refine Prod.ext (Complex.conj_conj _) ?_
  show flipTurn (Real.log ‖(ringFlip q).1‖) * conj (flipTurn (Real.log ‖q.1‖) * conj q.2) = q.2
  rw [h1, map_mul, Complex.conj_conj, ← mul_assoc, Complex.mul_conj', norm_flipTurn]
  simp

theorem ringFlip_mem_iff {q : ℂ × ℂ} {r : ℝ} : ringFlip q ∈ ring r ↔ q ∈ ring r := by
  have h1 := norm_ringFlip_fst q
  rw [ring, mem_ofPred_eq, mem_ofPred_eq, ← norm_ne_zero_iff, ← norm_ne_zero_iff (a := q.1),
    norm_ringFlip_fst, norm_ringFlip_snd]

@[simp] theorem ringBump_ringFlip (q : ℂ × ℂ) : ringBump (ringFlip q) = ringBump q := by
  rw [ringBump, ringBump, norm_ringFlip_fst, norm_ringFlip_snd]

theorem contDiffOn_ringFlip : ContDiffOn ℝ ∞ ringFlip {q | q.1 ≠ 0} :=
  (Complex.conjCLE.contDiff.comp contDiff_fst).contDiffOn.prodMk
    ((contDiff_flipTurn.comp_contDiffOn contDiffOn_log_norm).mul
      (Complex.conjCLE.contDiff.comp contDiff_snd).contDiffOn)

/-- The reflection preserves the orientation. -/
theorem exists_fderiv_ringFlip {q : ℂ × ℂ} (hq : q.1 ≠ 0) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧ ∀ i, fderiv ℝ ringFlip q
      ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i) =
        ∑ k, B i k • (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) k := by
  have h1 : DifferentiableAt ℝ (fun u : ℂ => flipTurn (Real.log ‖u‖)) q.1 :=
    (contDiff_flipTurn.contDiffAt.comp q.1 ((contDiffAt_id.norm ℝ hq).log
      (norm_ne_zero_iff.2 hq))).differentiableAt (by simp)
  have h2 := (Complex.conjCLE.hasFDerivAt.comp q hasFDerivAt_fst).prodMk
    ((h1.hasFDerivAt.comp q hasFDerivAt_fst).mul
      (Complex.conjCLE.hasFDerivAt.comp q hasFDerivAt_snd))
  set g := fderiv ℝ (fun u : ℂ => flipTurn (Real.log ‖u‖)) q.1
  have h3 : fderiv ℝ ringFlip q = _ := h2.fderiv
  let w := flipTurn (Real.log ‖q.1‖)
  have hw : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_flipTurn, one_pow]
  refine ⟨!![1, 0, (conj q.2 * g 1).re, (conj q.2 * g 1).im;
    0, -1, (conj q.2 * g Complex.I).re, (conj q.2 * g Complex.I).im; 0, 0, w.re, w.im;
    0, 0, w.im, -w.re], ?_, fun i => ?_⟩
  · have h4 : ∀ a b c d : ℝ, (!![1, 0, a, b; 0, -1, c, d; 0, 0, w.re, w.im;
        0, 0, w.im, -w.re] : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := fun a b c d => by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      linarith
    rw [h4]
    exact one_pos
  · rw [h3, Fin.sum_univ_four]
    fin_cases i <;> simp [Complex.ext_iff, w]

/-- A complex number and its conjugate. -/
theorem norm_div_sq_mul {z : ℂ} (hz : z ≠ 0) : (‖z‖ / z) ^ 2 * z = conj z := by
  rw [div_pow, ← Complex.conj_mul' z]
  field_simp

namespace HoledCylinder.IsRing

variable {C : HoledCylinder} {κ : ℂ × ℂ → ℝ × C} {f g : ℂ × ℂ → ℂ}

/-- **The reflected ring.** -/
theorem comp_ringFlip (h : C.IsRing κ f) : C.IsRing (κ ∘ ringFlip) (f ∘ ringFlip) := by
  have hD : MapsTo ringFlip (ring 3) (ring 3) := fun q hq => ringFlip_mem_iff.2 hq
  have hDs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ ringFlip (ring 3) :=
    (contDiffOn_ringFlip.mono fun q hq => hq.1).contMDiffOn
  have hρ : ContinuousOn (fun q : ℂ × ℂ => ‖q.1‖ / q.1) (ring 3) :=
    (Complex.continuous_ofReal.comp continuous_fst.norm).continuousOn.div continuousOn_fst
      fun q hq => hq.1
  refine ⟨h.contMDiffOn.comp hDs hD, h.injOn.comp
    (Function.LeftInverse.injective ringFlip_ringFlip).injOn hD, h.mapsTo.comp hD,
    fun {q} hq => ?_, ?_, ?_, fun hq => h.hole_eq_zero (hD hq)⟩
  · obtain ⟨A, hA, hA'⟩ := h.exists_matrix (hD hq)
    obtain ⟨B, hB, hB'⟩ := exists_fderiv_ringFlip hq.1
    refine ⟨B * A, by rw [Matrix.det_mul]; exact mul_pos hB hA, fun i => ?_⟩
    have h1 := mfderiv_comp_apply q (((h.contMDiffOn _ (hD hq)).contMDiffAt
      ((isOpen_ring 3).mem_nhds (hD hq))).mdifferentiableAt (by simp))
      (((hDs q hq).contMDiffAt ((isOpen_ring 3).mem_nhds hq)).mdifferentiableAt (by simp))
      ((![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) i)
    let L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) κ (ringFlip q)
    let e : Fin 4 → ℂ × ℂ := ![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
    let F : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3) := fun k =>
      InstantonFloer.cylinderFrame C.frame k (κ (ringFlip q))
    have h2 : ∀ k, L (e k) = ∑ l, A k l • F l := hA'
    have h3 : L (∑ k, B i k • e k) = ∑ l, (B * A) i l • F l := by
      simp only [map_sum, map_smul, h2, Finset.smul_sum, smul_smul, Matrix.mul_apply,
        Finset.sum_smul]
      exact Finset.sum_comm
    exact h1.trans ((congrArg L ((DFunLike.congr_fun mfderiv_eq_fderiv _).trans (hB' i))).trans h3)
  · obtain ⟨s, hs, hs'⟩ := h.exists_right
    refine ⟨fun q => s (ringFlip q) * (‖q.1‖ / q.1), (hs.comp hDs.continuousOn hD).mul hρ,
      fun q hq => (hs' _ (hD hq)).trans ?_⟩
    rw [mul_pow, mul_assoc, norm_div_sq_mul hq.1]
    rfl
  · obtain ⟨r, m, hr, hr'⟩ := h.exists_left
    refine ⟨fun q => r (ringFlip q) * (‖q.1‖ / q.1) ^ m, m, (hr.comp (hDs.continuousOn.mono
      inter_subset_left) fun q hq => ⟨hD hq.1, hq.2⟩).mul ((hρ.mono inter_subset_left).pow m),
      fun q hq h0 => (hr' _ (hD hq) h0).trans ?_⟩
    have h1 : (ringFlip q).1 = (‖q.1‖ / q.1) ^ 2 * q.1 := (norm_div_sq_mul hq.1).symm
    rw [h1, Function.comp_apply]
    ring

/-- **Other holes in a ring.**  In the ring they are the holes of the cylinder, moved by `u`. -/
theorem withHole (h : C.IsRing κ f) {u : ℂ × ℂ → ℂ × ℂ} (hu : ContinuousOn u (ring 3))
    (hu3 : MapsTo u (ring 3) (ring 3)) {H : ℝ × C → ℂ}
    (hH : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ H C.region)
    (hHu : ∀ q ∈ ring 3, H (κ q) = C.hole (κ (u q))) (h0 : ∀ q ∈ ring 3, f (u q) = 0 ↔ g q = 0)
    (hfg : IsSquareTimes (ring 3 ∩ {q | g q ≠ 0}) g fun q => f (u q)) :
    (C.withHole H hH).IsRing κ g := by
  obtain ⟨r, m, hr, hr'⟩ := h.exists_left
  obtain ⟨ρ, hρ, hρ'⟩ := hfg
  have hκ2 : ContinuousOn (fun q => (κ q).2) (ring 3) :=
    continuous_snd.comp_continuousOn h.contMDiffOn.continuousOn
  refine isRing_withHole h.contMDiffOn h.injOn h.mapsTo (fun q => h.exists_matrix) h.exists_right hH
    (U := fun q => (C.left (κ (u q)).2)⁻¹ * (u q).1 ^ m) (V := fun q => r (u q) * ρ q) ?_
    (fun q hq => mul_ne_zero (inv_ne_zero (C.left_ne_zero _)) (pow_ne_zero _ (hu3 hq).1)) ?_
    (fun q hq h1 => ?_) fun q hq => ?_
  · exact ((C.contMDiff_left.continuous.comp_continuousOn (hκ2.comp hu hu3)).inv₀ fun q _ =>
      C.left_ne_zero _).mul ((continuous_fst.comp_continuousOn hu).pow m)
  · have h1 : MapsTo u (ring 3 ∩ {q | g q ≠ 0}) (ring 3 ∩ {q | f q ≠ 0}) := fun q hq =>
      ⟨hu3 hq.1, fun h1 => hq.2 ((h0 q hq.1).1 h1)⟩
    exact (hr.comp (hu.mono inter_subset_left) h1).mul hρ
  · have h2 := hr' _ (hu3 hq) fun h2 => h1 ((h0 q hq).1 h2)
    have h3 : f (u q) = ρ q ^ 2 * g q := (hρ' q ⟨hq, h1⟩).2
    rw [h3] at h2
    rw [hHu q hq, ← mul_right_inj' (C.left_ne_zero (κ (u q)).2), h2]
    field_simp [C.left_ne_zero (κ (u q)).2]
  · rw [hHu q hq, h.hole_eq_zero (hu3 hq), h0 q hq]

end HoledCylinder.IsRing

/-- The quotient of two numbers in the right half of the plane. -/
theorem div_mem_slitPlane_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a / b ∈ Complex.slitPlane := by
  have h0 : 0 < Complex.normSq b := Complex.normSq_pos.2 fun h0 => by simp [h0] at hb
  rw [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, ← add_div, ← sub_div,
    div_pos_iff_of_pos_right h0, div_ne_zero_iff, and_iff_left h0.ne']
  by_contra! h
  have h1 : (a.re * b.re + a.im * b.im) * b.re = a.re * Complex.normSq b := by
    rw [Complex.normSq_apply]
    linear_combination b.im * h.2
  exact (mul_pos ha h0).not_ge (h1 ▸ mul_nonpos_of_nonpos_of_nonneg h.1 hb.le)

private theorem re_foldHole (q : ℂ × ℂ) :
    (foldHole q).re = ‖q.2‖ ^ 2 - Real.log ‖q.1‖ ^ 2 + ringBump q / 2 := by
  simp [foldHole, ← Complex.ofReal_pow]

private theorem im_foldHole (q : ℂ × ℂ) : (foldHole q).im = -2 * Real.log ‖q.1‖ * q.2.re := by
  simp [foldHole, ← Complex.ofReal_pow]

private theorem re_foldHole_pos {q : ℂ × ℂ} (h : |Real.log ‖q.1‖| ≤ 1 / 2) :
    0 < (foldHole q).re := by
  have h1 : Real.log ‖q.1‖ ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have h2 : 0 ≤ ringBump q := Real.smoothTransition.nonneg _
  rw [re_foldHole]
  rcases le_or_gt (Real.log ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) 1 with h3 | h3
  · have h4 : ringBump q = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    nlinarith [sq_nonneg ‖q.2‖]
  · linarith

private theorem foldHole_ringFlip {q : ℂ × ℂ} : foldHole (ringFlip q) =
    ⟨(foldHole q).re, -2 * Real.log ‖q.1‖ * (flipTurn (Real.log ‖q.1‖) * conj q.2).re⟩ := by
  apply Complex.ext
  · rw [re_foldHole, re_foldHole, norm_ringFlip_fst, norm_ringFlip_snd, ringBump_ringFlip]
  · rw [im_foldHole, norm_ringFlip_fst]
    rfl

private theorem foldHole_ringFlip_of_le {q : ℂ × ℂ} (h : Real.log ‖q.1‖ ≤ -(1 / 2)) :
    foldHole (ringFlip q) = foldHole q := by
  rw [foldHole_ringFlip, flipTurn_of_le h, one_mul, Complex.conj_re, ← im_foldHole]

private theorem foldHole_ringFlip_of_ge {q : ℂ × ℂ} (h : 1 / 2 ≤ Real.log ‖q.1‖) :
    foldHole (ringFlip q) = conj (foldHole q) := by
  rw [foldHole_ringFlip, flipTurn_of_ge h]
  apply Complex.ext
  · rfl
  · rw [Complex.conj_im, im_foldHole]
    simp

/-- The reflection carries the fold to itself. -/
theorem foldHole_ringFlip_eq_zero {q : ℂ × ℂ} : foldHole (ringFlip q) = 0 ↔ foldHole q = 0 := by
  rcases le_total (Real.log ‖q.1‖) (-(1 / 2)) with h | h
  · rw [foldHole_ringFlip_of_le h]
  rcases le_total (1 / 2) (Real.log ‖q.1‖) with h' | h'
  · rw [foldHole_ringFlip_of_ge h', map_eq_zero]
  have h1 := re_foldHole_pos (abs_le.2 ⟨h, h'⟩)
  refine iff_of_false (fun h0 => ?_) fun h0 => ?_
  · rw [foldHole_ringFlip] at h0
    exact h1.ne' (congrArg Complex.re h0)
  · exact h1.ne' (congrArg Complex.re h0)

/-- **The reflection respects the fold.** -/
theorem isSquareTimes_foldHole :
    IsSquareTimes (ring 3 ∩ {q | foldHole q ≠ 0}) foldHole fun q => foldHole (ringFlip q) := by
  set U := ring 3 ∩ {q | foldHole q ≠ 0}
  have hf : ContinuousOn foldHole U := continuousOn_foldHole.mono inter_subset_left
  have hg : ContinuousOn (fun q => foldHole (ringFlip q)) U :=
    continuousOn_foldHole.comp (contDiffOn_ringFlip.continuousOn.mono fun q hq => hq.1.1)
      fun q hq => ringFlip_mem_iff.2 hq.1
  let ρ : ℂ × ℂ → ℂ := fun q => if ‖q.1‖ ≤ 1 then 1 else ‖foldHole q‖ / foldHole q
  have hρ : ContinuousOn ρ U := by
    refine ContinuousOn.if (fun q hq => ?_) continuousOn_const (.mono ?_ inter_subset_left)
    · have h1 : ‖q.1‖ = 1 := frontier_le_subset_eq continuous_fst.norm continuous_const hq.2
      have h2 : foldHole q = (foldHole q).re := by
        refine Complex.ext rfl ?_
        rw [im_foldHole, h1]
        simp
      have h3 : 0 < (foldHole q).re := re_foldHole_pos (by rw [h1]; norm_num)
      rw [h2, Complex.norm_real, Real.norm_of_nonneg h3.le,
        div_self (Complex.ofReal_ne_zero.2 h3.ne')]
    · exact (Complex.continuous_ofReal.comp_continuousOn hf.norm).div hf fun q hq => hq.2
  have h1 : ∀ q ∈ U, ρ q ≠ 0 ∧
      ρ q ^ 2 * foldHole q = if ‖q.1‖ ≤ 1 then foldHole q else conj (foldHole q) := fun q hq => by
    by_cases h : ‖q.1‖ ≤ 1
    · simp only [ρ, if_pos h]
      simp
    · simp only [ρ, if_neg h]
      exact ⟨div_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq.2)) hq.2,
        norm_div_sq_mul hq.2⟩
  refine IsSquareTimes.trans ⟨ρ, hρ, fun q hq => ⟨(h1 q hq).1, rfl⟩⟩
    (.of_slitPlane ((hρ.pow 2).mul hf) hg fun q hq => ?_)
  rw [(h1 q hq).2]
  have h2 : Real.log ‖q.1‖ ≤ 0 ↔ ‖q.1‖ ≤ 1 := Real.log_nonpos_iff (norm_nonneg _)
  by_cases h3 : |Real.log ‖q.1‖| ≤ 1 / 2
  · have h4 := re_foldHole_pos h3
    refine div_mem_slitPlane_of_re_pos (by rwa [foldHole_ringFlip]) ?_
    split_ifs <;> simpa
  · rw [abs_le, not_and_or, not_le, not_le] at h3
    rcases h3 with h3 | h3
    · rw [if_pos (h2.1 (by linarith)), foldHole_ringFlip_of_le h3.le, div_self hq.2]
      exact Complex.one_mem_slitPlane
    · rw [if_neg fun h => by linarith [h2.2 h], foldHole_ringFlip_of_ge h3.le,
        div_self ((map_ne_zero _).2 hq.2)]
      exact Complex.one_mem_slitPlane

end FurtherProofs.PropertyP
