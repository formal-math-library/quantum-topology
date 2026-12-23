/-
The new level of a birth near the ball as two graphs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Plane
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs

/-!
# The new level of a birth as two graphs

In the ball of radius `32` the zero level of the birth of indices one and two is, off the plane
`p₃ = 0`, the union of the graphs of `± √(-coreHeight)`.  The last coordinate has on the level only
the two critical points `(1, 0, 0, ± √(2/3))`.  The pit is put on the lower graph by adding
`pitShift` to the last coordinate.

## Main definitions and results

* `HandleCalculus.BirthSide.sideLift σ`, `HandleCalculus.BirthSide.pitShift κ`;
* `HandleCalculus.BirthSide.eq_saddle`: the critical points of the last coordinate;
* `HandleCalculus.BirthSide.fderiv_sqrt_neg`: critical points of a root.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace HandleCalculus.BirthSide

open BirthModel
open Canon (morseSign)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates other than the last. -/
def baseCoord : Space 3 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin 3 => EuclideanSpace.proj i.castSucc)

/-- The point of the graph over a point of space. -/
def sideLift (σ : ℝ) (x : E3) : Space 3 := !₂[x 0, x 1, x 2, σ * √(-coreHeight x)]

/-- Where the graphs are in the ball of radius `32`. -/
def sideDomain : Set E3 := {x | coreHeight x < 0 ∧ ‖x‖ ^ 2 - coreHeight x < 1024}

theorem baseCoord_apply (p : Space 3) (i : Fin 3) : baseCoord p i = p i.castSucc := by
  simp [baseCoord]

theorem isOpen_sideDomain : IsOpen sideDomain :=
  (isOpen_lt contDiff_coreHeight.continuous continuous_const).inter
    (isOpen_lt ((continuous_norm.pow 2).sub contDiff_coreHeight.continuous) continuous_const)

theorem sideLift_apply (σ : ℝ) (x : E3) :
    sideLift σ x 0 = x 0 ∧ sideLift σ x 1 = x 1 ∧ sideLift σ x 2 = x 2 ∧
      sideLift σ x 3 = σ * √(-coreHeight x) := by
  simp [sideLift]

theorem baseCoord_sideLift (σ : ℝ) (x : E3) : baseCoord (sideLift σ x) = x := by
  ext i
  fin_cases i <;> simp [baseCoord_apply, sideLift]

theorem sideLift_last_sq {σ : ℝ} (hσ : σ ^ 2 = 1) {x : E3} (hx : coreHeight x ≤ 0) :
    sideLift σ x 3 ^ 2 = -coreHeight x := by
  rw [(sideLift_apply σ x).2.2.2, mul_pow, hσ, sq_sqrt (by linarith), one_mul]

theorem norm_sq_sideLift {σ : ℝ} (hσ : σ ^ 2 = 1) {x : E3} (hx : coreHeight x ≤ 0) :
    ‖sideLift σ x‖ ^ 2 = ‖x‖ ^ 2 - coreHeight x := by
  obtain ⟨h0, h1, h2, -⟩ := sideLift_apply σ x
  have h3 := sideLift_last_sq hσ hx
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]
  linarith

/-- In the ball the new height is the height of the side plus the last square. -/
theorem height_eq {p : Space 3} (hp : ‖p‖ ^ 2 ≤ 1024) :
    height (morseSign 1) 0 p = coreHeight (baseCoord p) + p 3 ^ 2 := by
  simp [height, coeff, cutoff_eq_one hp, transForm, Fin.sum_univ_three, morseSign, coreHeight,
    planeHeight, baseCoord_apply]
  ring

/-- The graphs lie in the level. -/
theorem height_sideLift {σ : ℝ} (hσ : σ ^ 2 = 1) {x : E3} (hx : x ∈ sideDomain) :
    height (morseSign 1) 0 (sideLift σ x) = 0 := by
  rw [height_eq (by rw [norm_sq_sideLift hσ hx.1.le]; exact hx.2.le), baseCoord_sideLift,
    sideLift_last_sq hσ hx.1.le]
  ring

/-- Off the plane the level in the ball is on the graphs. -/
theorem eq_sideLift {p : Space 3} (hp : ‖p‖ ^ 2 < 1024) (h0 : height (morseSign 1) 0 p = 0)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hp3 : 0 < σ * p 3) :
    baseCoord p ∈ sideDomain ∧ sideLift σ (baseCoord p) = p := by
  have hc : coreHeight (baseCoord p) = -p 3 ^ 2 := by
    rw [height_eq hp.le] at h0; linarith
  have h3 : 0 < p 3 ^ 2 := by
    have : p 3 ≠ 0 := fun e => by rw [e, mul_zero] at hp3; exact lt_irrefl _ hp3
    positivity
  have hn : ‖baseCoord p‖ ^ 2 + p 3 ^ 2 = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [baseCoord_apply]
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hs : √(-coreHeight (baseCoord p)) = σ * p 3 := by
    rw [hc, neg_neg, show p 3 ^ 2 = (σ * p 3) ^ 2 by rw [mul_pow, hσ, one_mul], sqrt_sq hp3.le]
  obtain ⟨e0, e1, e2, e3⟩ := sideLift_apply σ (baseCoord p)
  ext i
  fin_cases i
  · exact e0.trans (baseCoord_apply p 0)
  · exact e1.trans (baseCoord_apply p 1)
  · exact e2.trans (baseCoord_apply p 2)
  · refine e3.trans ?_
    rw [hs, ← mul_assoc, ← sq, hσ, one_mul]
    rfl

/-- The graphs are smooth. -/
theorem contDiffOn_sideLift (σ : ℝ) : ContDiffOn ℝ ∞ (sideLift σ) sideDomain := fun x hx => by
  have hs : ContDiffAt ℝ ∞ (fun z : E3 => σ * √(-coreHeight z)) x :=
    contDiffAt_const.mul (contDiff_coreHeight.neg.contDiffAt.sqrt (neg_ne_zero.2 hx.1.ne))
  refine (contDiffAt_euclidean.2 fun i => ?_).contDiffWithinAt
  fin_cases i
  · exact (contDiff_piLp_apply 2 (i := (0 : Fin 3))).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (sideLift_apply σ z).1)
  · exact (contDiff_piLp_apply 2 (i := (1 : Fin 3))).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (sideLift_apply σ z).2.1)
  · exact (contDiff_piLp_apply 2 (i := (2 : Fin 3))).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => (sideLift_apply σ z).2.2.1)
  · exact hs.congr_of_eventuallyEq (Eventually.of_forall fun z => (sideLift_apply σ z).2.2.2)

/-- The graphs are immersed. -/
theorem injective_fderiv_sideLift (σ : ℝ) {x : E3} (hx : x ∈ sideDomain) :
    Function.Injective (fderiv ℝ (sideLift σ) x) := by
  have h := baseCoord.hasFDerivAt.comp x
    (((contDiffOn_sideLift σ).differentiableOn (by simp)).differentiableAt
      (isOpen_sideDomain.mem_nhds hx)).hasFDerivAt
  have he := h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq
    (Eventually.of_forall fun z => baseCoord_sideLift σ z))
  intro u v huv
  have key : ∀ w, baseCoord (fderiv ℝ (sideLift σ) x w) = w := fun w => DFunLike.congr_fun he w
  rw [← key u, huv, key]

/-- **The critical points of the last coordinate on the new level.** -/
theorem eq_saddle {p : Space 3} (h0 : height (morseSign 1) 0 p = 0)
    (hD : ∀ v, fderiv ℝ (height (morseSign 1) 0) p v = 0 → v 3 = 0) :
    p 0 = 1 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 ^ 2 = 2 / 3 := by
  set D := fderiv ℝ (height (morseSign 1) 0) p
  have hl : ∀ l : Fin 4, l ≠ 3 → D (EuclideanSpace.single l 1) = 0 := fun l hl => by
    have := hD (D (EuclideanSpace.single l 1) • EuclideanSpace.single 3 1 -
      D (EuclideanSpace.single 3 1) • EuclideanSpace.single l 1) (by
        simp only [map_sub, map_smul, smul_eq_mul]; ring)
    simpa [hl.symm] using this
  set E := deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024) with hE
  have hcut : ∀ v, fderiv ℝ cutoff p v = -(E / 512) * inner ℝ p v := fun v => by
    have hN : HasFDerivAt (fun q : Space 3 => 2 - ‖q‖ ^ 2 / 1024)
        (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
      refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
        (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
      ext q; simp; ring
    have hd := ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
      (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
    rw [show fderiv ℝ cutoff p = _ from hd.fderiv]
    simp
    ring
  have hval : ∀ l : Fin 4, D (EuclideanSpace.single l 1) =
      (p 0 ^ 2 + coeff 0 p) * (EuclideanSpace.single l (1 : ℝ) : Space 3) 0 +
        p 0 * (E / 256) * p l + transFormD (morseSign 1) p (EuclideanSpace.single l 1) := fun l => by
    simp only [D, (hasFDerivAt_height (morseSign 1) 0 p).fderiv, add_apply, smul_apply,
      PiLp.proj_apply, smul_eq_mul, hcut]
    rw [EuclideanSpace.inner_single_right]
    simp
    ring
  have d0 := hl 0 (by decide)
  have d1 := hl 1 (by decide)
  have d2 := hl 2 (by decide)
  rw [hval] at d0 d1 d2
  simp [transFormD_apply, Fin.sum_univ_three, morseSign] at d0 d1 d2
  have hE0 : 0 ≤ E := smoothTransition.monotone.deriv_nonneg
  have hE2 : E ≤ 2 := Canon.deriv_smoothTransition_le_two _
  -- the derivative of the cut-off is zero outside a ball
  have hpE : |p 0 * (E / 256)| < 2 := by
    rcases eq_or_ne E 0 with h | h
    · simp [h]
    have hn : ‖p‖ ^ 2 ≤ 2048 := by
      by_contra! hlt
      refine h (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z => ?_))
      rw [smoothTransition.zero_of_nonpos (x := 2 - ‖p‖ ^ 2 / 1024) (by linarith)]
      exact smoothTransition.nonneg z
    have h0' : p 0 ^ 2 ≤ 2048 := by linarith [norm_sq_eq p, transSq_nonneg p]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ E / 256)]
    nlinarith [sq_abs (p 0), abs_nonneg (p 0), sq_nonneg (|p 0| - 64)]
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hpE
  have h1 : p 1 = 0 := by
    have : p 1 * (p 0 * (E / 256) - 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e <;> linarith
  have h2 : p 2 = 0 := by
    have : p 2 * (p 0 * (E / 256) + 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e <;> linarith
  -- so the first coordinate is at most one in absolute value
  obtain ⟨hc0, hc1⟩ := cutoff_mem_Icc p
  have hc : coeff 0 p = 1 - 2 * cutoff p := by simp [coeff]
  have hu2 : p 0 ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (p 0)) hE0) (show (0 : ℝ) ≤ 1 by norm_num)]
  have hu : |p 0| ≤ 1 := abs_le_of_sq_le_sq (by linarith) zero_le_one
  have hh : height (morseSign 1) 0 p = p 0 ^ 3 / 3 + coeff 0 p * p 0 + p 3 ^ 2 := by
    simp [height, transForm, Fin.sum_univ_three, morseSign, h1, h2]
  rw [hh] at h0
  have habs : |coeff 0 p| ≤ 1 := abs_le.2 ⟨by rw [hc]; linarith, by rw [hc]; linarith⟩
  have h3 : p 3 ^ 2 ≤ 2 := by
    have a1 : |p 0 ^ 3 / 3| ≤ 1 := by
      rw [abs_div, abs_pow, show |(3 : ℝ)| = 3 by norm_num, div_le_one (by norm_num)]
      exact (pow_le_one₀ (abs_nonneg _) hu).trans (by norm_num)
    have a2 : |coeff 0 p * p 0| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ habs (abs_nonneg _) hu
    linarith [(abs_le.1 a1).1, (abs_le.1 a2).1]
  have hn : ‖p‖ ^ 2 < 1024 := by
    rw [norm_sq_eq, transSq, Fin.sum_univ_three]
    simp [h1, h2]
    linarith
  have hE' : E = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun z => by
    rw [smoothTransition.one_of_one_le (x := 2 - ‖p‖ ^ 2 / 1024) (by linarith)]
    exact smoothTransition.le_one z)
  have hc' : coeff 0 p = -1 := by rw [hc, cutoff_eq_one hn.le]; norm_num
  rw [hE', hc'] at d0
  rw [hc'] at h0
  rcases sq_eq_one_iff.1 (show p 0 ^ 2 = 1 by linarith) with e | e
  · exact ⟨e, h1, h2, by rw [e] at h0; linarith⟩
  · rw [e] at h0; nlinarith [sq_nonneg (p 3)]

/-- An affine function of the root of a negative function has the critical points of the
function, and there a multiple of its second derivative. -/
theorem fderiv_sqrt_neg {F : E3 → ℝ} (hF : ContDiff ℝ ∞ F) {b C : ℝ} (hb : b ≠ 0) {y : E3}
    (hy : F y < 0) :
    (fderiv ℝ (fun z => b * √(-F z) + C) y = 0 ↔ fderiv ℝ F y = 0) ∧
      (fderiv ℝ F y = 0 → ∀ u v, fderiv ℝ (fderiv ℝ fun z => b * √(-F z) + C) y u v =
        -(b / (2 * √(-F y))) * fderiv ℝ (fderiv ℝ F) y u v) := by
  set G : E3 → ℝ := fun z => -(b / (2 * √(-F z)))
  have hd : ∀ z, F z < 0 →
      HasFDerivAt (fun z => b * √(-F z) + C) (G z • fderiv ℝ F z) z := fun z hz => by
    refine ((((hF.differentiable (by simp) z).hasFDerivAt.neg).sqrt
      (neg_ne_zero.2 hz.ne)).const_mul b).add_const C |>.congr_fderiv ?_
    ext u
    simp [G]
    ring
  have hG0 : G y ≠ 0 := by
    have : 0 < √(-F y) := sqrt_pos.2 (by linarith)
    simp only [G, neg_ne_zero]
    positivity
  refine ⟨by rw [(hd y hy).fderiv]; exact smul_eq_zero_iff_right hG0, fun h0 u v => ?_⟩
  have hev : fderiv ℝ (fun z => b * √(-F z) + C) =ᶠ[𝓝 y] fun z => G z • fderiv ℝ F z :=
    (hF.continuous.continuousAt.eventually (eventually_lt_nhds hy)).mono fun z hz =>
      (hd z hz).fderiv
  have hGd : DifferentiableAt ℝ G y := by
    have h1 : DifferentiableAt ℝ (fun z => 2 * √(-F z)) y :=
      ((hF.differentiable (by simp) y).neg.sqrt (neg_ne_zero.2 hy.ne)).const_mul 2
    have h2 : (fun z => 2 * √(-F z)) y ≠ 0 := by
      have : 0 < √(-F y) := sqrt_pos.2 (by linarith)
      exact (mul_pos two_pos this).ne'
    simp only [G]
    fun_prop (disch := assumption)
  have h2 := (hGd.hasFDerivAt.smul
    (((contDiff_infty_iff_fderiv.1 hF).2.differentiable (by simp) y).hasFDerivAt))
  rw [hev.fderiv_eq, show fderiv ℝ (fun z => G z • fderiv ℝ F z) y = _ from h2.fderiv, h0]
  simp [G]

/-- The height of the side at the saddle. -/
theorem coreHeight_saddle :
    (!₂[1, 0, 0] : E3) ∈ sideDomain ∧ fderiv ℝ coreHeight !₂[1, 0, 0] = 0 ∧
      ∀ u v, fderiv ℝ (fderiv ℝ coreHeight) (!₂[1, 0, 0] : E3) u v =
        ∑ l, (![2, -2, 2] : Fin 3 → ℝ) l * u l * v l := by
  have hp : ∀ (i : Fin 3) (y : E3), HasFDerivAt (fun z : E3 => z i)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) y := fun i y =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd : ∀ y : E3, HasFDerivAt coreHeight
      (∑ l, ![y 0 ^ 2 - 1, -2 * y 1, 2 * y 2] l • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) y := by
    intro y
    refine ((((((hp 0 y).pow 3).mul_const (3 : ℝ)⁻¹).sub (hp 0 y)).sub ((hp 1 y).pow 2)).add
      ((hp 2 y).pow 2)).congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        simp [coreHeight, planeHeight, div_eq_mul_inv])
    ext v
    simp [Fin.sum_univ_three]
    ring
  refine ⟨⟨?_, ?_⟩, by rw [(hd _).fderiv]; simp [Fin.sum_univ_three], fun u v => ?_⟩
  · simp [coreHeight, planeHeight]; norm_num
  · simp [coreHeight, planeHeight, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
  rw [fderiv_fderiv_eq_of_coordinates (G := fun l z => ![z 0 ^ 2 - 1, -2 * z 1, 2 * z 2] l)
    (G' := fun l => (![2, -2, 2] : Fin 3 → ℝ) l • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ))
    (Eventually.of_forall hd) fun l => ?_]
  · simp
  fin_cases l
  · refine (((hp 0 _).pow 2).sub_const 1).congr_fderiv ?_
    ext q
    simp
  · simpa using (hp 1 (!₂[1, 0, 0] : E3)).const_mul (-2 : ℝ)
  · simpa using (hp 2 (!₂[1, 0, 0] : E3)).const_mul (2 : ℝ)

/-- One on `[-2, -7/100]`, zero outside `(-3, -3/100)`. -/
def shiftCut (w : ℝ) : ℝ := smoothTransition (25 * -w - 3 / 4) * smoothTransition (3 + w)

/-- The change of the last coordinate which puts the pit on the lower graph. -/
def pitShift (κ : ℝ) (p : Space 3) : ℝ :=
  -(shiftCut (p 3) * (√(p 3 ^ 2 - pitChange κ (baseCoord p)) + p 3))

theorem pitShift_eq_zero {κ : ℝ} {p : Space 3} (h : p 3 ∉ Ioo (-3 : ℝ) (-3 / 100)) :
    pitShift κ p = 0 := by
  rcases le_or_gt (p 3) (-3) with h' | h'
  · simp [pitShift, shiftCut, smoothTransition.zero_of_nonpos (x := 3 + p 3) (by linarith)]
  · have : -3 / 100 ≤ p 3 := not_lt.1 fun hlt => h ⟨h', hlt⟩
    rw [pitShift, shiftCut,
      smoothTransition.zero_of_nonpos (x := 25 * -p 3 - 3 / 4) (by linarith), zero_mul, zero_mul,
      neg_zero]

theorem pitShift_support {κ : ℝ} {p : Space 3} (h : pitShift κ p ≠ 0) :
    p 3 < 0 ∧ pitChange κ (baseCoord p) ≠ 0 ∧ ‖p‖ ^ 2 < 25 := by
  have h3 : p 3 ∈ Ioo (-3 : ℝ) (-3 / 100) := by_contra fun h' => h (pitShift_eq_zero h')
  have hc : pitChange κ (baseCoord p) ≠ 0 := fun e => h (by
    rw [pitShift, e, sub_zero, show p 3 ^ 2 = (-p 3) ^ 2 by ring,
      sqrt_sq (by linarith [h3.2]), neg_add_cancel, mul_zero, neg_zero])
  refine ⟨by linarith [h3.2], hc, ?_⟩
  obtain ⟨ht, hu, hu', -, -, hv⟩ := pitChange_support hc
  simp only [baseCoord_apply] at ht hu hu' hv
  have e0 : (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 := rfl
  have e1 : (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 := rfl
  have e2 : (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 := rfl
  rw [e2] at ht; rw [e0] at hu hu'; rw [e1] at hv
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h3.1, h3.2]

theorem contDiff_pitShift {κ : ℝ} (hκ : 0 ≤ κ) : ContDiff ℝ ∞ (pitShift κ) :=
  contDiff_iff_contDiffAt.2 fun p => by
  rcases lt_or_ge (p 3) 0 with h | h
  · have hp : ContDiff ℝ ∞ fun q : Space 3 => q 3 := contDiff_piLp_apply 2
    have hpos : p 3 ^ 2 - pitChange κ (baseCoord p) ≠ 0 := by
      have := pitChange_nonpos hκ (baseCoord p)
      have : 0 < p 3 ^ 2 := by nlinarith
      intro e; linarith
    have hχ : ContDiff ℝ ∞ shiftCut :=
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_neg).sub contDiff_const)).mul
        (smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))
    exact ((hχ.comp hp).contDiffAt.mul ((((hp.pow 2).sub
      ((contDiff_pitChange κ).comp baseCoord.contDiff)).contDiffAt.sqrt hpos).add
        hp.contDiffAt)).neg
  · refine contDiffAt_const.congr_of_eventuallyEq (show pitShift κ =ᶠ[𝓝 p] fun _ => 0 from ?_)
    filter_upwards [(show ContinuousAt (fun q : Space 3 => q 3) p by fun_prop).eventually
      (eventually_gt_nhds (show -3 / 100 < p 3 by linarith))] with q hq
    exact pitShift_eq_zero fun h' => h'.2.not_gt hq

/-- On the lower graph the shifted coordinate is minus the root of the height with the pit. -/
theorem pitShift_sideLift (κ : ℝ) (x : E3) :
    sideLift (-1) x 3 + pitShift κ (sideLift (-1) x) = -√(-pitHeight κ x) := by
  have h3 : sideLift (-1) x 3 = -√(-coreHeight x) := by simp [(sideLift_apply _ x).2.2.2]
  by_cases hc : pitChange κ x = 0
  · have h0 : pitShift κ (sideLift (-1) x) = 0 := by_contra fun h =>
      (pitShift_support h).2.1 (by rwa [baseCoord_sideLift])
    rw [h0, add_zero, h3, pitHeight, hc, add_zero]
  obtain ⟨ht, -, -, h4, h5, -⟩ := pitChange_support hc
  have hlo : coreHeight x < -1 / 200 := by unfold coreHeight; linarith
  have hhi : -7 / 4 < coreHeight x := by unfold coreHeight; linarith [sq_nonneg (x 2)]
  have hs1 : 7 / 100 ≤ √(-coreHeight x) := le_sqrt_of_sq_le (by linarith)
  have hs2 : √(-coreHeight x) ≤ 2 := sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have hcut : shiftCut (sideLift (-1) x 3) = 1 := by
    rw [shiftCut, h3, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), one_mul]
  rw [pitShift, hcut, baseCoord_sideLift, h3, neg_sq, sq_sqrt (by linarith),
    show -coreHeight x - pitChange κ x = -pitHeight κ x by rw [pitHeight]; ring]
  ring

end HandleCalculus.BirthSide

end
