/-
The standard surface without its hole circles and lowest middle point, drawn in the plane.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Planar.Immersion
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The plane chart of the cut standard surface

The opened map on the upper sheet and its inversion on the lower one draw the standard surface of
genus `g`, off the `g` hole circles and off the lowest point over the middle, in the plane: an
injective immersion that sends that point to infinity and leaves out `2 g` discs, the two sides of
each circle going to their round rims.

## Main definitions

* `FloerTheory.AbsoluteGrading.Planar.planeChart g`: the map.
* `FloerTheory.AbsoluteGrading.Planar.chartDomain g`: where it is used.

## Main results

* `FloerTheory.AbsoluteGrading.Planar.injOn_planeChart`: it is injective there.
* `FloerTheory.AbsoluteGrading.Planar.contMDiffAt_planeChart`,
  `FloerTheory.AbsoluteGrading.Planar.injective_mfderiv_planeChart`: it is an immersion.
-/

open Set Real Canon Canon.HandlebodyProfile Canon.RegularFunction Filter
open scoped ContDiff Topology ComplexConjugate Manifold

noncomputable section

namespace FloerTheory.AbsoluteGrading.Planar

variable {g : ℕ} {p : EuclideanSpace ℝ (Fin 3)}

/-- The squared radius of the inversion that exchanges the sheets. -/
def inversionPower (g : ℕ) : ℝ := (outerRadius g * exp 1) ^ 2

/-- The reflection in the plane of the circles. -/
def flipHeight : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (2 : Fin 3)).smulRight ((2 : ℝ) • EuclideanSpace.single (2 : Fin 3) 1)

/-- The formula of the chart on space. -/
def planeMap (g : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if 0 ≤ p 2 then upperMap g p
  else (inversionPower g : ℂ) / conj (upperMap g (flipHeight p))

/-- The chart. -/
def planeChart (g : ℕ) (x : HandlebodyProfile.Surface g) : ℂ := planeMap g (incl x)

/-- The surface off the hole circles and off the lowest middle point. -/
def chartDomain (g : ℕ) : Set (HandlebodyProfile.Surface g) :=
  {x | ¬ (planeCoord (incl x) = 0 ∧ incl x 2 ≤ 0) ∧
    ¬ (incl x 2 = 0 ∧ 1 / 8 ≤ factor g none (incl x))}

/-- The coordinates of the reflection. -/
theorem flipHeight_apply (p : EuclideanSpace ℝ (Fin 3)) :
    flipHeight p 0 = p 0 ∧ flipHeight p 1 = p 1 ∧ flipHeight p 2 = -p 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [flipHeight]
  ring

/-- The reflection keeps the factors. -/
theorem factor_flipHeight (k : Option (Fin g)) (p : EuclideanSpace ℝ (Fin 3)) :
    factor g k (flipHeight p) = factor g k p := by
  obtain ⟨h0, h1, -⟩ := flipHeight_apply p
  cases k <;> simp [factor, h0, h1]

/-- The reflection keeps the plane coordinate. -/
theorem planeCoord_flipHeight (p : EuclideanSpace ℝ (Fin 3)) :
    planeCoord (flipHeight p) = planeCoord p := by
  obtain ⟨h0, h1, -⟩ := flipHeight_apply p
  rw [planeCoord_apply, planeCoord_apply, h0, h1]

/-- The reflection keeps the surface. -/
theorem rounded_flipHeight (p : EuclideanSpace ℝ (Fin 3)) :
    rounded g (flipHeight p) = rounded g p := by
  obtain ⟨h0, h1, h2⟩ := flipHeight_apply p
  simp [rounded, profile_congr h0 h1, h2]

/-- Twice reflected is unmoved. -/
theorem flipHeight_flipHeight (p : EuclideanSpace ℝ (Fin 3)) :
    flipHeight (flipHeight p) = p := by
  ext k
  fin_cases k
  · exact ((flipHeight_apply _).1).trans (flipHeight_apply p).1
  · exact ((flipHeight_apply _).2.1).trans (flipHeight_apply p).2.1
  · exact ((flipHeight_apply _).2.2).trans (by rw [(flipHeight_apply p).2.2, neg_neg]; rfl)

/-- The opened map vanishes only over the middle. -/
theorem upperMap_ne_zero (h : rounded g p = 0) (hp : 0 ≤ p 2) (hq : planeCoord p ≠ 0) :
    upperMap g p ≠ 0 := by
  intro e
  set m : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, √edge] with hm
  have hq0 : planeCoord m = 0 := by simp [hm, planeCoord_apply, Complex.ext_iff]
  have hf : ∀ k, 1 / 2 ≤ factor g k m := by
    rintro (_ | i)
    · rw [factor_none, hq0, map_zero, sub_zero]
      nlinarith [two_le_outerRadius g]
    · rw [factor_some, hq0, zero_sub, Complex.normSq_neg, Complex.normSq_eq_norm_sq]
      nlinarith [(norm_holeCentre i).2.1]
  have hmr : rounded g m = 0 := by
    rw [rounded, profile_eq_edge hf]
    simp [hm, sq_sqrt edge_pos.le]
  have he : upperMap g m = 0 := by
    rw [(upperMap_eventuallyEq_of_eq_zero hq0).eq_of_nhds, hq0]
  have := upperMap_injOn ⟨h, hp⟩ ⟨hmr, by simp [hm]⟩ (e.trans he.symm)
  exact hq (this ▸ hq0)

/-- **Next to the outer circle the upper formula serves both sheets.** -/
theorem planeMap_eq_upperMap (h : rounded g p = 0) (hf : factor g none p < 1 / 8) :
    planeMap g p = upperMap g p := by
  rw [planeMap]
  split_ifs with hp
  · rfl
  have hR := two_le_outerRadius g
  have hf0 := factor_nonneg_of_rounded h none
  obtain ⟨-, -, h2⟩ := flipHeight_apply p
  have hsq := sq_height h (show factor g none p < 1 / 2 by linarith)
  have hlt : -√edge < p 2 := by
    have hb : 0 < bump (1 - 2 * factor g none p) := bump_pos (by linarith)
    nlinarith [sqrt_edge_pos, sq_sqrt edge_pos.le]
  have hne : planeCoord p ≠ 0 := fun e => by
    rw [factor_none, e, map_zero, sub_zero] at hf
    nlinarith
  rw [upperMap_of_rim (show factor g none (flipHeight p) < 1 / 2 by rw [factor_flipHeight]; linarith),
    upperMap_of_rim (by linarith), factor_flipHeight, planeCoord_flipHeight, h2, rimScale, rimScale,
    rimRadius_of_le hf.le, rimRadius_of_le hf.le, collarHeight_eq hlt hsq,
    collarHeight_eq (by linarith [sqrt_edge_pos]) (by rw [neg_sq, hsq])]
  set s := √(outerRadius g ^ 2 - factor g none p)
  have hs : 0 < s := sqrt_pos.2 (by nlinarith)
  have hn : (planeCoord p) * conj (planeCoord p) = ((s ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, sq_sqrt (by nlinarith), factor_none]
    push_cast
    ring
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, inversionPower,
    div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
      ((map_ne_zero _).2 hne))]
  rw [mul_mul_mul_comm, hn]
  norm_cast
  rw [div_mul_div_comm, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hs.ne'), mul_mul_mul_comm,
    ← exp_add, show 1 - p 2 / √edge + (1 - -p 2 / √edge) = 1 + 1 by ring, exp_add]
  ring

/-- The norm on the inverted sheet. -/
theorem lt_norm_planeMap (h : rounded g p = 0) (hp : p 2 < 0) (hq : planeCoord p ≠ 0) :
    outerRadius g * exp 1 < ‖planeMap g p‖ := by
  obtain ⟨-, -, h2⟩ := flipHeight_apply p
  have hr := (rounded_flipHeight p).trans h
  have hu := upperMap_ne_zero hr (by linarith) (by rwa [planeCoord_flipHeight])
  have hlt := (norm_upperMap_le hr (by linarith)).2 fun e => by
    have := sq_height hr (k := none) (by rw [e]; norm_num)
    rw [e, h2] at this
    simp [edge] at this
    exact hp.ne this
  rw [planeMap, if_neg hp.not_ge, norm_div, Complex.norm_conj, Complex.norm_real, inversionPower,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), lt_div_iff₀ (norm_pos_iff.2 hu), sq]
  exact mul_lt_mul_of_pos_left hlt (mul_pos (by linarith [two_le_outerRadius g]) (exp_pos 1))

/-- **The chart is injective.** -/
theorem injOn_planeChart (g : ℕ) : InjOn (planeChart g) (chartDomain g) := by
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩ e
  refine isEmbedding_incl.injective ?_
  have hr : rounded g (incl x) = 0 := toFun_incl x
  have hr' : rounded g (incl y) = 0 := toFun_incl y
  have key : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, rounded g p = 0 → rounded g q = 0 →
      0 ≤ p 2 → q 2 < 0 → planeCoord q ≠ 0 → planeMap g p ≠ planeMap g q :=
    fun {p q} hp hq hp2 hq2 hq0 eq => by
      have h1 := (norm_upperMap_le hp hp2).1
      have h2 := lt_norm_planeMap hq hq2 hq0
      rw [← eq, planeMap, if_pos hp2] at h2
      linarith
  rcases le_or_gt 0 (incl x 2) with h | h <;> rcases le_or_gt 0 (incl y 2) with h' | h'
  · simp only [planeChart, planeMap, if_pos h, if_pos h'] at e
    exact upperMap_injOn ⟨hr, h⟩ ⟨hr', h'⟩ e
  · exact absurd e (key hr hr' h h' fun e0 => hy ⟨e0, h'.le⟩)
  · exact absurd e.symm (key hr' hr h' h fun e0 => hx ⟨e0, h.le⟩)
  · simp only [planeChart, planeMap, if_neg h.not_ge, if_neg h'.not_ge] at e
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' (Complex.ofReal_ne_zero.2
      (show inversionPower g ≠ 0 from pow_ne_zero 2 (mul_ne_zero
        (by linarith [two_le_outerRadius g]) (exp_pos 1).ne'))), inv_inj] at e
    have hfl : flipHeight (incl x) = flipHeight (incl y) := upperMap_injOn
      ⟨(rounded_flipHeight _).trans hr, by rw [(flipHeight_apply _).2.2]; linarith⟩
      ⟨(rounded_flipHeight _).trans hr', by rw [(flipHeight_apply _).2.2]; linarith⟩
      ((starRingEnd ℂ).injective e)
    simpa [flipHeight_flipHeight] using congrArg flipHeight hfl

/-- The inverted map is smooth, and its differential kills what that of the opened map kills. -/
theorem contDiffAt_inverted (h : rounded g p = 0) (hp : p 2 ≤ 0) (hq : planeCoord p ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => (inversionPower g : ℂ) / conj (upperMap g (flipHeight x))) p ∧
      ∀ v, fderiv ℝ (fun x => (inversionPower g : ℂ) / conj (upperMap g (flipHeight x))) p v = 0 →
        fderiv ℝ (upperMap g) (flipHeight p) (flipHeight v) = 0 := by
  have hr : rounded g (flipHeight p) = 0 := (rounded_flipHeight p).trans h
  have hp' : 0 ≤ flipHeight p 2 := by rw [(flipHeight_apply _).2.2]; linarith
  have hu := upperMap_ne_zero hr hp' (by rwa [planeCoord_flipHeight])
  have hU := contDiffAt_upperMap hr hp'
  have hcomp : ContDiffAt ℝ ∞ (fun x => conj (upperMap g (flipHeight x))) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p (hU.comp p flipHeight.contDiff.contDiffAt)
  refine ⟨(contDiffAt_const.mul (hcomp.inv ((map_ne_zero _).2 hu))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => div_eq_mul_inv _ _), fun v hv => ?_⟩
  have hne : conj (upperMap g (flipHeight p)) ≠ 0 := (map_ne_zero _).2 hu
  have h1 := (hU.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt.comp p
    flipHeight.hasFDerivAt
  have h2 := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p h1)
  have h3 := ((hasFDerivAt_inv hne).restrictScalars ℝ).comp p h2
  have h4 := h3.const_mul (inversionPower g : ℂ)
  have e := (h4.congr_of_eventuallyEq (f₁ := fun x => (inversionPower g : ℂ) /
    conj (upperMap g (flipHeight x))) (Filter.Eventually.of_forall fun x =>
      div_eq_mul_inv _ _)).fderiv
  rw [e] at hv
  simpa [inversionPower, hne, (exp_pos 1).ne',
    (show outerRadius g ≠ 0 by linarith [two_le_outerRadius g])] using hv

/-- Near each point of the domain the chart is a regular formula of space. -/
theorem exists_formula {x : HandlebodyProfile.Surface g} (hx : x ∈ chartDomain g) :
    ∃ F : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiffAt ℝ ∞ F (incl x) ∧
      planeChart g =ᶠ[𝓝 x] F ∘ incl ∧
      ∀ v, fderiv ℝ (rounded g) (incl x) v = 0 → fderiv ℝ F (incl x) v = 0 → v = 0 := by
  have hc := isEmbedding_incl (f := regular g) |>.continuous
  have hh : Continuous fun y : HandlebodyProfile.Surface g => incl y 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hc
  have hr : rounded g (incl x) = 0 := toFun_incl x
  rcases lt_or_ge (incl x 2) 0 with hneg | hpos
  · have hq : planeCoord (incl x) ≠ 0 := fun e => hx.1 ⟨e, hneg.le⟩
    obtain ⟨hs, hk⟩ := contDiffAt_inverted hr hneg.le hq
    refine ⟨_, hs, ((hh.continuousAt).eventually_lt continuousAt_const hneg).mono fun y hy => ?_,
      fun v hker hv => ?_⟩
    · show planeMap g (incl y) = _
      rw [planeMap, if_neg (not_le.2 hy)]
      rfl
    · have hker' : fderiv ℝ (rounded g) (flipHeight (incl x)) (flipHeight v) = 0 := by
        have hd := (contDiff_rounded g).differentiable (by simp)
        have := ((hd (flipHeight (incl x))).hasFDerivAt.comp (incl x)
          flipHeight.hasFDerivAt).congr_of_eventuallyEq (f₁ := rounded g)
            (Filter.Eventually.of_forall fun y => (rounded_flipHeight y).symm)
        rw [this.fderiv] at hker
        exact hker
      have := eq_zero_of_fderiv_upperMap ((rounded_flipHeight _).trans hr)
        (by rw [(flipHeight_apply _).2.2]; linarith) hker' (hk v hv)
      simpa [flipHeight_flipHeight] using congrArg flipHeight this
  refine ⟨_, contDiffAt_upperMap hr hpos, ?_, fun v => eq_zero_of_fderiv_upperMap hr hpos⟩
  rcases hpos.lt_or_eq with hlt | he
  · exact ((continuousAt_const).eventually_lt hh.continuousAt hlt).mono fun y hy =>
      (if_pos hy.le : planeMap g (incl y) = _)
  · have hf : factor g none (incl x) < 1 / 8 := not_le.1 fun hge => hx.2 ⟨he.symm, hge⟩
    exact (((contDiff_factor g none).continuous.comp hc).continuousAt.eventually_lt
      continuousAt_const hf).mono fun y hy => planeMap_eq_upperMap (toFun_incl y) hy

/-- **The chart is smooth.** -/
theorem contMDiffAt_planeChart {x : HandlebodyProfile.Surface g} (hx : x ∈ chartDomain g) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (planeChart g) x := by
  obtain ⟨F, hF, he, -⟩ := exists_formula hx
  exact (hF.contMDiffAt.comp x contMDiff_incl.contMDiffAt).congr_of_eventuallyEq he

/-- **The chart is an immersion.** -/
theorem injective_mfderiv_planeChart {x : HandlebodyProfile.Surface g} (hx : x ∈ chartDomain g) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (planeChart g) x) := by
  obtain ⟨F, hF, he, hinj⟩ := exists_formula hx
  have hi : MDifferentiableAt (𝓡 2) (𝓡 3) (incl (f := regular g)) x :=
    contMDiff_incl.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ F (incl x) :=
    hF.differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [he.mfderiv_eq, mfderiv_comp x hd.mdifferentiableAt hi, mfderiv_eq_fderiv]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have hker : fderiv ℝ (rounded g) (incl x) (differential (𝓡 2) (𝓡 3) (incl (f := regular g)) x u) =
      0 := by
    have hdr := ((contDiff_rounded g).differentiable (by simp) (incl x)).mdifferentiableAt
    have := mfderiv_comp x hdr hi
    rw [show rounded g ∘ incl (f := regular g) = fun _ => (0 : ℝ) from
      funext fun y => toFun_incl y, mfderiv_const, mfderiv_eq_fderiv] at this
    exact (congrArg (fun D => D u) this).symm
  exact (injective_iff_map_eq_zero _).1 (injective_differential_incl x) u (hinj _ hker hu)

end FloerTheory.AbsoluteGrading.Planar
