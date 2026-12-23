/-
Ends in a frame whose first vector turns.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeLinear
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Gauged
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Index
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TwistTerm

/-!
# Turns of the first coordinate

A loop of invertible complex linear maps on the real line, the identity far out, extends to the half
plane by a field that turns the first coordinate far out.  Such a turn by `- 2 k π` adds `2 k` to the
index of every end.

## Main definitions

* `KnotContact.headProj`: the projection to the first coordinate.
* `KnotContact.headTurn k`: the turn of the first coordinate.

## Main results

* `KnotContact.IsSlowEnd.headTurn`: the index of an end in the turned frame.
* `KnotContact.exists_filling`: loops extend to the half plane.
-/

open Set Filter Topology
open scoped ContDiff
open FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace KnotContact

open ScaledHalfPlane

/-- The projection to the first coordinate. -/
def headProj : Vec →L[ℂ] Vec :=
  (ContinuousLinearMap.single ℂ (fun _ => ℂ) 0).comp (.proj 0)

/-- The first coordinate turned by the angle `- 2 k θ`. -/
def headTurn (k : ℤ) (θ : ℝ) : Vec →L[ℂ] Vec :=
  .id ℂ Vec + (Complex.exp (-(2 * k * θ) * Complex.I) - 1) • headProj

/-- The coordinates of a vector in the turned frame. -/
theorem headTurn_apply (k : ℤ) (θ : ℝ) (v : Vec) (i : Fin 3) : headTurn k θ v i =
    (if i = 0 then Complex.exp (-(2 * k * θ) * Complex.I) else 1) * v i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [headTurn, headProj]
    ring
  · simp [headTurn, headProj]

/-- Turns make loops of frames. -/
theorem isFrameLoop_headTurn (k : ℤ) : IsFrameLoop (headTurn k) where
  contDiff := by
    have h : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (-(2 * k * θ) * Complex.I) - 1 :=
      ((((contDiff_const.mul Complex.ofRealCLM.contDiff).neg).mul contDiff_const).cexp).sub
        contDiff_const
    exact contDiff_const.add (h.smul contDiff_const)
  bijective θ := by
    have h (j : ℤ) (v) : headTurn (-j) θ (headTurn j θ v) = v := by
      funext i
      rw [headTurn_apply, headTurn_apply]
      split_ifs
      · rw [← mul_assoc, ← Complex.exp_add]
        simp
      · simp
    exact Function.bijective_iff_has_inverse.2 ⟨headTurn (-k) θ, h k, fun v => by
      simpa using h (-k) v⟩
  apply_zero := ContinuousLinearMap.ext fun v => funext fun i => by simp [headTurn_apply]
  apply_pi := ContinuousLinearMap.ext fun v => funext fun i => by
    rw [headTurn_apply, Complex.exp_eq_one_iff.2 ⟨-k, by push_cast; ring⟩]
    simp

/-- A constant end in the turned frame. -/
theorem framedTerm_headTurn (k : ℤ) (c θ : ℝ) :
    framedTerm (headTurn k) (fun _ => c • .id ℝ Vec) θ =
      consTerm (c + 2 * k) (fun _ => c • .id ℝ (Fin 2 → ℂ)) θ := by
  have h1 : HasDerivAt (headTurn k)
      ((Complex.exp (-(2 * k * θ) * Complex.I) * (-(2 * k) * Complex.I)) • headProj) θ := by
    have h2 := (((((hasDerivAt_id (θ : ℂ)).const_mul (2 * (k : ℂ))).neg.mul_const
      Complex.I).cexp).sub_const 1).comp_ofReal.smul_const headProj
    exact (h2.const_add (.id ℂ Vec)).congr_deriv (congrArg (· • headProj) (by simp))
  refine ContinuousLinearMap.ext fun v => ?_
  refine ((isInvertible_of_bijective ((isFrameLoop_headTurn k).bijective θ)).inverse_apply_eq).2 ?_
  rw [h1.deriv]
  refine funext fun i => Fin.cases ?_ (fun j => ?_) i
  · simp [headTurn_apply, consTerm_apply, headProj]
    linear_combination (-(Complex.exp (-(2 * k * θ * Complex.I)) * (2 * k) * v 0)) *
      Complex.I_mul_I
  · simp [headTurn_apply, consTerm_apply, headProj, Fin.tail]

/-- A constant end as a sum of constant ends. -/
theorem const_eq_consTerm (d : ℕ) (c : ℝ) : (fun _ => c • .id ℝ (Fin (d + 1) → ℂ)) =
    consTerm c fun _ => c • .id ℝ (Fin d → ℂ) := by
  refine funext fun θ => ContinuousLinearMap.ext fun v => ?_
  rw [consTerm_apply]
  refine funext fun i => Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

variable {T : ℝ → Vec →L[ℝ] Vec}

/-- **A turn of the first coordinate** adds an even number to the index of an end. -/
theorem endIndex_headTurn (k : ℤ) (hT : IsInvertibleEnd T) :
    IsInvertibleEnd (framedTerm (headTurn k) T) ∧
      endIndex (framedTerm (headTurn k) T) = endIndex T + 2 * k := by
  have hc (n : ℤ) : (1 / 2 : ℝ) ≠ n := fun h => by
    have h1 : (1 : ℝ) = (2 * n : ℤ) := by
      push_cast
      linarith
    have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
    omega
  have hc' (n : ℤ) : (1 / 2 + 2 * k : ℝ) ≠ n := fun h => hc (n - 2 * k) (by
    push_cast
    linarith)
  have h1 := const_eq_consTerm 1 _ ▸ (endIndex_consTerm hc (isInvertibleEnd_const hc)).1
  have h2 := const_eq_consTerm 2 _ ▸ (endIndex_consTerm hc h1).1
  obtain ⟨h3, h4⟩ := (isFrameLoop_headTurn k).exists_endIndex h2 hT
  refine ⟨h3, ?_⟩
  rw [funext (framedTerm_headTurn k _), const_eq_consTerm 2, (endIndex_consTerm hc h1).2,
    (endIndex_consTerm hc' h1).2] at h4
  have h5 : ⌊(1 / 2 + 2 * k : ℝ)⌋ = ⌊(1 / 2 : ℝ)⌋ + 2 * k := by
    exact_mod_cast Int.floor_add_intCast (1 / 2 : ℝ) (2 * k)
  linarith

/-- Shifts commute with changes of frame. -/
theorem framedTerm_add_smul {H : ℝ → Vec →L[ℂ] Vec} {θ : ℝ} (h : Function.Bijective (H θ)) (s : ℝ) :
    framedTerm H (fun θ => T θ + s • .id ℝ Vec) θ = framedTerm H T θ + s • .id ℝ Vec := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [framedTerm, (isInvertible_of_bijective h).inverse_apply_self, add_assoc]

/-- A shifted end in the turned frame. -/
theorem endIndex_headTurn_add (k : ℤ) {s : ℝ} (h : IsInvertibleEnd fun θ => T θ + s • .id ℝ Vec) :
    IsInvertibleEnd (fun θ => framedTerm (headTurn k) T θ + s • .id ℝ Vec) ∧
      endIndex (fun θ => framedTerm (headTurn k) T θ + s • .id ℝ Vec) =
        endIndex (fun θ => T θ + s • .id ℝ Vec) + 2 * k := by
  rw [show (fun θ => framedTerm (headTurn k) T θ + s • .id ℝ Vec) =
      framedTerm (headTurn k) fun θ => T θ + s • .id ℝ Vec from
    funext fun θ => (framedTerm_add_smul ((isFrameLoop_headTurn k).bijective θ) s).symm]
  exact endIndex_headTurn k h

/-- Slow ends in the turned frame. -/
theorem IsSlowEnd.headTurn (k : ℤ) {n : ℤ} (h : IsSlowEnd T n) :
    IsSlowEnd (framedTerm (headTurn k) T) (n + 2 * k) := by
  have h0 (T : ℝ → Vec →L[ℝ] Vec) (s : ℝ) : (fun θ => T θ - s • .id ℝ Vec) =
      fun θ => T θ + -s • .id ℝ Vec :=
    funext fun θ => ContinuousLinearMap.ext fun v => by simp [sub_eq_add_neg]
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun s hs => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := h s hs
  rw [h0] at h4 h5 ⊢
  rw [(endIndex_headTurn_add k h2).2, (endIndex_headTurn_add k h4).2, h3, h5]
  exact ⟨(endIndex_headTurn_add k h2).1, rfl, (endIndex_headTurn_add k h4).1, by ring⟩

/-- **Loops extend to the half plane** by fields that turn the first coordinate far out. -/
theorem exists_filling {L : ℝ → Vec →L[ℂ] Vec} (hL : ContDiff ℝ ∞ L)
    (hb : ∀ s, Function.Bijective (L s)) {R : ℝ} (h1 : ∀ s, R ≤ |s| → L s = .id ℂ Vec) :
    ∃ (k : ℤ) (N : ℂ → Vec →L[ℂ] Vec), ContDiffOn ℝ ∞ N upperHalf ∧
      (∀ z ∈ upperHalf, Function.Bijective (N z)) ∧ (∀ s : ℝ, N s = L s) ∧
        ∃ R' : ℝ, ∀ z ∈ upperHalf, R' ≤ ‖z‖ → N z = headTurn k z.arg := by
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
  have hχ : ContDiffOn ℝ ∞ (fun z => 1 - (cutLog z).im / Real.pi) upperHalf :=
    contDiffOn_const.sub ((Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_cutLog).div_const _)
  obtain ⟨k, P, hP, hPu, hP0, hP1, hPR⟩ := exists_loop_homotopy (T := max R 2)
    (L := fun s => (L s).restrictScalars ℝ)
    ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp hL)
    (fun s => ContinuousLinearMap.isUnit_iff_bijective.2 (hb s))
    (fun s => ContinuousLinearMap.ext fun v => (L s).map_smul _ _)
    (fun s hs => congrArg (ContinuousLinearMap.restrictScalars ℝ)
      (h1 s ((le_max_left _ _).trans hs)))
    (hχ.comp_contDiff Complex.ofRealCLM.contDiff hreal)
    (fun t ht => by
      simp [cutLog_im_neg (ht.trans (neg_le_neg (le_max_right R 2))), Real.pi_ne_zero])
    fun t ht => by simp [cutLog_im_pos ((le_max_right R 2).trans ht)]
  have hT : ContDiff ℝ ∞ fun c : ℝ => TR.endRotation (c • shiftEnd k 0 : Fin 3 → ℝ) 1 :=
    contDiff_endRotation' (contDiff_id.smul contDiff_const) contDiff_const
  have hA : ContDiffOn ℝ ∞ (fun z : ℂ => (P (Real.smoothTransition (1 - z.im), z.re)).comp
      (TR.endRotation ((1 - (cutLog z).im / Real.pi) • shiftEnd k 0 : Fin 3 → ℝ) 1)) upperHalf :=
    (hP.comp ((Real.smoothTransition.contDiff.comp (contDiff_const.sub
      Complex.imCLM.contDiff)).prodMk Complex.reCLM.contDiff)).contDiffOn.clm_comp
        (hT.comp_contDiffOn hχ)
  have hc {z : ℂ} (v : Vec) := map_complex_smul
    (((hPu (Real.smoothTransition (1 - z.im), z.re)).2).mul_left (commute_endRotation
      ((1 - (cutLog z).im / Real.pi) • shiftEnd k 0 : Fin 3 → ℝ) 1)) Complex.I v
  obtain ⟨N, hN, hNA⟩ := exists_restrictScalars_eq hA fun z _ v => hc v
  have hNv {z : ℂ} (hz : z ∈ upperHalf) (v : Vec) := DFunLike.congr_fun (hNA z hz) v
  refine ⟨k, N, hN, fun z hz => ?_, fun s => ContinuousLinearMap.ext fun v => ?_, max R 2 + 1,
    fun z hz hR => ContinuousLinearMap.ext fun v => ?_⟩
  · exact (funext (hNv hz) : ⇑(N z) = _) ▸ ContinuousLinearMap.isUnit_iff_bijective.1
      ((hPu _).1.mul (isUnit_endRotation _ 1))
  · refine (hNv (hreal s) v).trans ?_
    have h2 (c : ℝ) : TR.endRotation (c • shiftEnd (-k) 0 : Fin 3 → ℝ) 1
        (TR.endRotation (c • shiftEnd k 0 : Fin 3 → ℝ) 1 v) = v := by
      funext i
      have h3 : shiftEnd (-k) (0 : Fin 3 → ℝ) i = -shiftEnd k 0 i := by
        simp only [shiftEnd]
        split_ifs <;> simp
      simp [← mul_assoc, ← Complex.exp_add, h3]
    have h3 : Real.smoothTransition (1 - (s : ℂ).im) = 1 := by simp
    rw [ContinuousLinearMap.comp_apply, h3, Complex.ofReal_re, hP1]
    exact congrArg (L s) (h2 _)
  · refine (hNv hz v).trans ?_
    have hz0 := Complex.norm_le_abs_re_add_abs_im z
    have h2 : 2 ≤ ‖z‖ := by linarith [le_max_right R 2]
    have h3 : P (Real.smoothTransition (1 - z.im), z.re) = 1 := by
      obtain h | h := le_total (max R 2) |z.re|
      · exact hPR _ _ h
      · rw [abs_of_nonneg (a := z.im) hz] at hz0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
        exact hP0 _
    rw [ContinuousLinearMap.comp_apply, h3, cutLog_of_two_le h2, halfLog_im hz (by
      rintro rfl
      norm_num at h2)]
    funext i
    rw [headTurn_apply]
    refine congrArg (· * v i) ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      simp [shiftEnd]
      field_simp
      ring
    · simp [shiftEnd]

end KnotContact

end
