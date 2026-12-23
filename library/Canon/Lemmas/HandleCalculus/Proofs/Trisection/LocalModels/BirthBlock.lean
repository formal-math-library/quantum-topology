/-
The birth of zeros of index one and two as a model of a stabilisation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.FlatCoord
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.ModelBlocks

/-!
# The block of a birth

In coordinates in which the regular model of a birth is `x₂` and the last coordinate of the model
is `x₃ + ε`, the difference of the two models is the defect of model walls.  For small `ε` and
slopes above `3 ε` they are regular, and on the four-sphere a trisection of genus one.

## Main definitions and results

* `HandleCalculus.Trisect.birthPoint`, `HandleCalculus.Trisect.birthDefect`: the birth.
* `HandleCalculus.Trisect.exists_birth_block`: the birth is a block.
-/

noncomputable section

open Set Filter Canon HandleCalculus.SphereExample
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open _root_.HandleCalculus.BirthModel

/-- The coordinates of the model of a birth. -/
def birthPoint (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : BirthModel.Space 3 :=
  (flatCoord (morseSign 1)).symm !₂[x 2, x 1, x 0, x 3 + ε]

/-- The difference of the model with a birth and the regular model. -/
def birthDefect (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  height (morseSign 1) 0 (birthPoint ε x) - x 2

/-- The point with given coordinates of the model. -/
def birthParam (ε : ℝ) (y : BirthModel.Space 3) : EuclideanSpace ℝ (Fin 4) :=
  !₂[y 2, y 1, flat (morseSign 1) y, y 3 - ε]

theorem birthPoint_birthParam (ε : ℝ) (y : BirthModel.Space 3) :
    birthPoint ε (birthParam ε y) = y := by
  rw [birthPoint, Homeomorph.symm_apply_eq]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [birthParam]
  · rw [flatCoord_apply_succ]
    fin_cases i <;> simp [birthParam]

theorem birthParam_birthPoint (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    birthParam ε (birthPoint ε x) = x := by
  have h := congrArg (fun v : BirthModel.Space 3 => v 0)
    ((flatCoord (morseSign 1)).apply_symm_apply !₂[x 2, x 1, x 0, x 3 + ε])
  simp only [flatCoord_apply_zero] at h
  ext i
  fin_cases i
  · exact flatCoord_symm_apply_succ (s := morseSign 1) !₂[x 2, x 1, x 0, x 3 + ε] 1
  · exact flatCoord_symm_apply_succ (s := morseSign 1) !₂[x 2, x 1, x 0, x 3 + ε] 0
  · simpa [birthParam, birthPoint] using h
  · have h3 := flatCoord_symm_apply_succ (s := morseSign 1) !₂[x 2, x 1, x 0, x 3 + ε] 2
    simp [birthParam, birthPoint] at h3 ⊢
    linarith

theorem contDiff_birthPoint :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => birthPoint q.1 q.2 :=
  (contDiff_flatCoord_symm (morseSign 1)).comp (contDiff_piLp' 2 fun i => by
    have hp : ∀ j : Fin 4, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => q.2 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp contDiff_snd
    fin_cases i <;> simp
    exacts [hp 2, hp 1, hp 0, (hp 3).add contDiff_fst])

theorem contDiff_birthDefect :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => birthDefect q.1 q.2 :=
  ((contDiff_height _ 0).comp contDiff_birthPoint).sub
    ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp contDiff_snd)

theorem contDiff_birthDefect_const (ε : ℝ) : ContDiff ℝ ∞ (birthDefect ε) :=
  ContDiff.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin 4) => birthDefect q.1 q.2)
    (f := fun x : EuclideanSpace ℝ (Fin 4) => (ε, x)) contDiff_birthDefect
    (contDiff_const.prodMk contDiff_id)

/-- The birth vanishes outside a ball. -/
theorem birthDefect_eq_zero {ε : ℝ} (hε : |ε| ≤ 1) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 50000 < ‖x‖) : birthDefect ε x = 0 := by
  have e := birthParam_birthPoint ε x
  set y := birthPoint ε x
  rw [birthDefect, height_zero_eq_flat _ ?_, sub_eq_zero]
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) e
  by_contra! hy
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at hy
  rw [← e] at hx
  have hn : ‖birthParam ε y‖ ^ 2 ≤ 50000 ^ 2 := by
    have hu : |y 0| ≤ 46 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    obtain ⟨a1, a2⟩ := abs_le.1 hu
    obtain ⟨b1, b2⟩ := abs_le.1 hε
    have hc : |y 0 ^ 3| ≤ 46 ^ 3 := by rw [abs_pow]; gcongr
    obtain ⟨c1, c2⟩ := abs_le.1 hc
    have hw : |y 3| ≤ 46 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    obtain ⟨d1, d2⟩ := abs_le.1 hw
    have hf : |flat (morseSign 1) y| ≤ 45000 := by
      rw [flat, transForm, Fin.sum_univ_three, abs_le]
      simp [morseSign]
      constructor <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp [birthParam]
    nlinarith [sq_abs (flat (morseSign 1) y), abs_nonneg (flat (morseSign 1) y)]
  nlinarith [norm_nonneg (birthParam ε y)]

theorem birthDefect_reflect (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    birthDefect ε (reflect x) = birthDefect ε x := by
  have e0 : ∀ x, birthPoint ε x 0 =
      Canon.BirthModel.cubicRoot (x 2 - (-x 1 ^ 2 + x 0 ^ 2 + (x 3 + ε) ^ 2)) := fun x => by
    rw [birthPoint, flatCoord_symm_apply_zero]
    simp [transForm, Fin.sum_univ_three, morseSign]
  have es : ∀ x (i : Fin 3), birthPoint ε x i.succ = !₂[x 2, x 1, x 0, x 3 + ε] i.succ :=
    fun x i => flatCoord_symm_apply_succ _ i
  have hz : birthPoint ε (reflect x) 0 = birthPoint ε x 0 := by
    rw [e0, e0]; simp [reflect_apply]; ring_nf
  have hsq : ∀ i : Fin 3, birthPoint ε (reflect x) i.succ ^ 2 = birthPoint ε x i.succ ^ 2 :=
    fun i => by rw [es, es]; fin_cases i <;> simp [reflect_apply]; ring
  have hn : ‖birthPoint ε (reflect x)‖ ^ 2 = ‖birthPoint ε x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ (f := fun i => birthPoint ε (reflect x) i ^ 2),
      Fin.sum_univ_succ (f := fun i => birthPoint ε x i ^ 2), hz]
    simp only [hsq]
  simp only [birthDefect, height, coeff, cutoff, transForm, hn, hz, hsq]
  simp [reflect_apply]

/-- The rate of the cut-off along a coordinate is a multiple of it, zero outside a ball. -/
theorem exists_fderiv_cutoff_eq (y : BirthModel.Space 3) :
    ∃ K : ℝ, 0 ≤ K ∧ K * |y 0| ≤ 92 ∧
      ∀ i, fderiv ℝ cutoff y (EuclideanSpace.single i 1) = -K * y i / 512 := by
  rcases lt_or_ge 2048 (‖y‖ ^ 2) with h | h
  · exact ⟨0, le_rfl, by norm_num, fun i => by simp [fderiv_cutoff_eq_zero (Or.inr h)]⟩
  refine ⟨deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / 1024),
    Real.smoothTransition.monotone.deriv_nonneg, ?_, fun i => ?_⟩
  · have hu : |y 0| ≤ 46 := abs_le_of_sq_le_sq (by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]) (by norm_num)
    calc deriv Real.smoothTransition (2 - ‖y‖ ^ 2 / 1024) * |y 0| ≤ 2 * 46 := by
          exact mul_le_mul (Canon.deriv_smoothTransition_le_two _) hu (abs_nonneg _) zero_le_two
      _ = 92 := by norm_num
  have hN : HasFDerivAt (fun q : BirthModel.Space 3 => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ y) y := by
    refine ((((hasStrictFDerivAt_norm_sq y).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  have hd := ((Real.smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖y‖ ^ 2 / 1024)).comp_hasFDerivAt y hN
  rw [show fderiv ℝ cutoff y = _ from hd.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

/-- The rates of the model with a birth along the coordinates. -/
theorem exists_fderiv_height_eq (y : BirthModel.Space 3) :
    ∃ K : ℝ, 0 ≤ K ∧ K * |y 0| ≤ 92 ∧
      fderiv ℝ (height (morseSign 1) 0) y (EuclideanSpace.single 0 1) =
        y 0 ^ 2 + coeff 0 y + K * y 0 ^ 2 / 256 ∧
      fderiv ℝ (height (morseSign 1) 0) y (EuclideanSpace.single 1 1) =
        y 1 * (-2 + K * y 0 / 256) ∧
      fderiv ℝ (height (morseSign 1) 0) y (EuclideanSpace.single 2 1) =
        y 2 * (2 + K * y 0 / 256) ∧
      fderiv ℝ (height (morseSign 1) 0) y (EuclideanSpace.single 3 1) =
        y 3 * (2 + K * y 0 / 256) := by
  obtain ⟨K, h0, h1, hK⟩ := exists_fderiv_cutoff_eq y
  refine ⟨K, h0, h1, ?_, ?_, ?_, ?_⟩ <;>
    rw [(hasFDerivAt_height _ 0 y).fderiv] <;>
    simp [transFormD_apply, Fin.sum_univ_three, morseSign, hK] <;> ring

/-- A direction of the model gives one of the walls. -/
theorem exists_direction (ε : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    ∃ v : EuclideanSpace ℝ (Fin 4), v 3 = (EuclideanSpace.single i (1 : ℝ) : BirthModel.Space 3) 3 ∧
      v 2 + fderiv ℝ (birthDefect ε) x v =
        fderiv ℝ (height (morseSign 1) 0) (birthPoint ε x) (EuclideanSpace.single i 1) := by
  have hD := contDiff_birthDefect_const ε
  set y := birthPoint ε x with hy
  have hP : ContDiff ℝ ∞ (birthParam ε) := by
    refine contDiff_piLp' 2 fun j => ?_
    have := contDiff_flat (morseSign (n := 3) 1)
    fin_cases j <;> simp [birthParam] <;> fun_prop
  have hPd := (hP.differentiable (by simp) y).hasFDerivAt
  refine ⟨fderiv ℝ (birthParam ε) y (EuclideanSpace.single i 1), ?_, ?_⟩
  · have h3 := (((EuclideanSpace.proj 3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt).comp y
      hPd).unique (((EuclideanSpace.proj 3 : BirthModel.Space 3 →L[ℝ] ℝ).hasFDerivAt.sub_const
        ε).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [birthParam]))
    exact DFunLike.congr_fun h3 _
  · have hx : birthParam ε y = x := birthParam_birthPoint ε x
    have heq : (⇑(EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) + birthDefect ε) ∘
        birthParam ε = height (morseSign 1) 0 := funext fun z => by
      simp [birthDefect, birthPoint_birthParam]
    have hg : HasFDerivAt (⇑(EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
        birthDefect ε) ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
          fderiv ℝ (birthDefect ε) x) (birthParam ε y) := by
      rw [hx]
      exact (ContinuousLinearMap.hasFDerivAt _).add (hD.differentiable (by simp) x).hasFDerivAt
    have hch := hg.comp y hPd
    rw [heq] at hch
    simp [hch.fderiv]

/-- The zero level of the model is transverse to the slices near the middle one. -/
theorem exists_rate_ne_zero {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) {y : BirthModel.Space 3}
    (hy3 : y 3 = ε) (hh : height (morseSign 1) 0 y = 0) :
    ∃ i : Fin 4, i ≠ 3 ∧
      fderiv ℝ (height (morseSign 1) 0) y (EuclideanSpace.single i 1) ≠ 0 := by
  by_contra! hz
  obtain ⟨K, hK0, hK, e0, e1, e2, -⟩ := exists_fderiv_height_eq y
  obtain ⟨k1, k2⟩ := abs_le.1 (show |K * y 0| ≤ 92 by rwa [abs_mul, abs_of_nonneg hK0])
  have hy1 : y 1 = 0 :=
    (mul_eq_zero.1 (e1 ▸ hz 1 (by decide))).resolve_right fun h => by linarith
  have hy2 : y 2 = 0 :=
    (mul_eq_zero.1 (e2 ▸ hz 2 (by decide))).resolve_right fun h => by linarith
  have h0 := e0 ▸ hz 0 (by decide)
  have hform : y 0 ^ 3 / 3 + coeff 0 y * y 0 + ε ^ 2 = 0 := by
    rw [height, transForm, Fin.sum_univ_three] at hh
    simp [morseSign, hy1, hy2, hy3] at hh ⊢
    linarith
  have hkey : y 0 ^ 3 * (2 / 3 + K / 256) = ε ^ 2 := by linear_combination y 0 * h0 - hform
  have hpos : 0 < 2 / 3 + K / 256 := by linarith
  have hnn : 0 ≤ y 0 ^ 3 := (mul_nonneg_iff_of_pos_right hpos).1 (hkey ▸ sq_nonneg ε)
  have hle : y 0 ^ 3 ≤ 3 / 8 := by nlinarith [mul_nonneg hK0 hnn]
  have hu0 : 0 ≤ y 0 := (Odd.pow_nonneg_iff (by decide)).1 hnn
  have hu1 : y 0 < 1 := by
    by_contra! h
    linarith [one_le_pow₀ h (n := 3)]
  have hn : ‖y‖ ^ 2 < 1024 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hy1, hy2, hy3]
    nlinarith
  have hc : coeff 0 y = -1 := by rw [coeff, cutoff_eq_one hn.le]; norm_num
  have hK1 : fderiv ℝ (height (morseSign 1) 0) y (EuclideanSpace.single 0 1) =
      y 0 ^ 2 + coeff 0 y := by
    rw [(hasFDerivAt_height _ 0 y).fderiv]
    simp [transFormD_apply, fderiv_cutoff_eq_zero (Or.inl hn)]
  rw [hz 0 (by decide), hc] at hK1
  nlinarith

/-- Small shifts and slopes above three times the shift give regular walls. -/
theorem isRegular_birthWalls {ε b : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hb : 0 < b)
    (hεb : 3 * ε ≤ b) : (modelWalls b (birthDefect ε)).IsRegular := by
  have hw : ∀ x, birthPoint ε x 3 = x 3 + ε := fun x =>
    flatCoord_symm_apply_succ (s := morseSign 1) !₂[x 2, x 1, x 0, x 3 + ε] 2
  have hrate : ∀ x, ∃ v, v 3 = (1 : ℝ) ∧ ∃ k : ℝ, 8 / 5 ≤ k ∧ k ≤ 12 / 5 ∧
      v 2 + fderiv ℝ (birthDefect ε) x v = (x 3 + ε) * k := fun x => by
    obtain ⟨K, hK0, hK, -, -, -, e3⟩ := exists_fderiv_height_eq (birthPoint ε x)
    obtain ⟨k1, k2⟩ := abs_le.1
      (show |K * birthPoint ε x 0| ≤ 92 by rwa [abs_mul, abs_of_nonneg hK0])
    obtain ⟨v, hv3, hv⟩ := exists_direction ε x 3
    exact ⟨v, by simpa using hv3, 2 + K * birthPoint ε x 0 / 256, by linarith, by linarith,
      by rw [hv, e3, hw]⟩
  refine isRegular_modelWalls hb (contDiff_birthDefect_const ε) (fun x _ h3 => ?_)
    (fun x _ h3 => ?_) fun x hx h3 => ?_
  · obtain ⟨v, hv3, k, hk, -, hv⟩ := hrate x
    refine ⟨v, ?_⟩
    rw [hv, hv3]
    nlinarith [mul_nonneg (add_nonneg h3 hε) (le_trans (by norm_num) hk)]
  · obtain ⟨v, hv3, k, hk, hk', hv⟩ := hrate x
    refine ⟨v, ?_⟩
    rw [hv, hv3]
    nlinarith
  · have hh : height (morseSign 1) 0 (birthPoint ε x) = 0 := by
      rw [birthDefect] at hx
      linarith
    obtain ⟨i, hi, hne⟩ := exists_rate_ne_zero hε hε' (by rw [hw, h3, zero_add]) hh
    obtain ⟨v, hv3, hv⟩ := exists_direction ε x i
    exact ⟨v, by rw [hv3]; simp [hi.symm], by rwa [hv]⟩

/-- On the slice `x₃ = 0` the birth without shift is the bend. -/
theorem birthDefect_zero_slice {x : EuclideanSpace ℝ (Fin 4)} (hx : x 3 = 0) :
    birthDefect 0 x = bendBump x := by
  have hu : birthPoint 0 x 0 = bendPoint x 0 := by
    simp [birthPoint, bendPoint, flatCoord_symm_apply_zero, transForm, Fin.sum_univ_three,
      morseSign, hx]
    ring_nf
  have es : ∀ i : Fin 3, birthPoint 0 x i.succ = !₂[x 2, x 1, x 0, x 3 + 0] i.succ :=
    fun i => flatCoord_symm_apply_succ _ i
  have hn : ‖birthPoint 0 x‖ ^ 2 = ‖bendPoint x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ,
      Fin.sum_univ_three, hu]
    simp only [Fin.sum_univ_three, es]
    simp [bendPoint, hx]
    ring
  simp only [birthDefect, height, coeff, cutoff, transForm, hn, Fin.sum_univ_three, es, hu]
  simp [bendBump, Canon.BirthModel.height, Canon.BirthModel.coeff, Canon.BirthModel.cutoff,
    morseSign, hx]
  simp [bendPoint]
  ring

/-- **The birth is a block**: for small shifts and all slopes above three times the shift its model
walls are regular and on the sphere a trisection of genus one. -/
theorem exists_birth_block : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ ε ∈ Ioc 0 e₀, ∀ b, 3 * ε ≤ b →
    (modelWalls b (birthDefect ε)).IsRegular ∧
      IsTrisection 1 (Pi.single 0 1) (sphereWalls b (birthDefect ε)).piece := by
  refine ⟨1 / 2, by norm_num, fun ε hε b hb => ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos (by norm_num) hε.1) hb
  set e : ℝ → ℝ := fun u => ε * (1 - Real.smoothTransition u)
  have he : ∀ u, 0 ≤ e u ∧ e u ≤ ε := fun u =>
    ⟨mul_nonneg hε.1.le (sub_nonneg.2 (Real.smoothTransition.le_one u)),
      mul_le_of_le_one_right hε.1.le (sub_le_self _ (Real.smoothTransition.nonneg u))⟩
  have hcar := isCarried_sphereWalls (b := fun _ => b) (D := fun u => birthDefect (e u))
    contDiff_const (ContDiff.comp
      (g := fun q : ℝ × EuclideanSpace ℝ (Fin 4) => birthDefect q.1 q.2)
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin 4) => (e q.1, q.2)) contDiff_birthDefect
      (((contDiff_const.mul (contDiff_const.sub Real.smoothTransition.contDiff)).comp
        contDiff_fst).prodMk contDiff_snd))
    (R := 50000) (fun u x hx => birthDefect_eq_zero
      (abs_le.2 ⟨by linarith [(he u).1], by linarith [(he u).2, hε.2]⟩) hx)
    (fun _ _ => hb0)
    (fun u _ => isRegular_birthWalls (he u).1 ((he u).2.trans hε.2) hb0
      ((mul_le_mul_of_nonneg_left (he u).2 (by norm_num)).trans hb))
    (Manifold.sphereOrientation 4)
  simp only [e, Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, mul_one,
    sub_self, mul_zero] at hcar
  exact ⟨isRegular_birthWalls hε.1.le hε.2 hb0 hb, hcar.symm.isTrisection
    (isTrisection_sphereWalls hb0 (contDiff_birthDefect_const 0)
      (fun x hx => birthDefect_eq_zero (by norm_num) hx) (fun x hx => birthDefect_zero_slice hx)
      fun b' hb' => isRegular_birthWalls le_rfl (by norm_num) (hb0.trans_le hb')
        (by rw [mul_zero]; exact (hb0.trans_le hb').le))⟩

end HandleCalculus.Trisect

end
