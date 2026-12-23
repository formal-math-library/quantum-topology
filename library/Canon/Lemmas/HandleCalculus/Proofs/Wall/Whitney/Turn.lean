/-
Turning the normal plane of a sheet over the middle of an arc.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Push
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Turns of the normal planes

Over the middle of the lower arc of the model the normal plane of the first sheet is turned
through `i` full turns, in a thin box about the arc; outside the box nothing moves.  The exchange
of the two sheets gives the same over the upper arc.  Near the two arcs both maps are
diffeomorphisms which keep the two sheets, so a model composed with them is a model.

## Main definitions

* `HandleCalculus.Wall.sheetTurn`, `HandleCalculus.Wall.sheetSwap`: the turn and the exchange.
* `HandleCalculus.Wall.doubleTurn`: the turns over both arcs.
* `HandleCalculus.Wall.turnNhd`: the neighbourhood on which they act.

## Main results

* `HandleCalculus.Wall.IsWhitneyModel.comp_doubleTurn`: the new models.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The coordinates normal to the first sheet. -/
def normalPart : ℂ × ℂ →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))

/-- The normal coordinates of a point. -/
theorem normalPart_apply (z : ℂ × ℂ) : normalPart z = ⟨z.1.im, z.2.im⟩ :=
  rfl

/-- The first sheet is where the normal coordinates vanish. -/
theorem mem_sheet_iff {z : ℂ × ℂ} : z ∈ sheet ↔ normalPart z = 0 := by
  simp [sheet, normalPart_apply, Complex.ext_iff]

/-- A point with other normal coordinates. -/
def withNormal (z : ℂ × ℂ) (v : ℂ) : ℂ × ℂ :=
  (⟨z.1.re, v.re⟩, ⟨z.2.re, v.im⟩)

/-- The new normal coordinates. -/
theorem normalPart_withNormal (z : ℂ × ℂ) (v : ℂ) : normalPart (withNormal z v) = v :=
  rfl

/-- A point has its own normal coordinates. -/
theorem withNormal_normalPart (z : ℂ × ℂ) : withNormal z (normalPart z) = z :=
  rfl

/-- The normal coordinates, as a linear map of point and coordinates. -/
def withNormalL : (ℂ × ℂ) × ℂ →L[ℝ] ℂ × ℂ :=
  ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℂ))).prod
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℂ)))).prod
  ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((Complex.reCLM.comp ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℝ (ℂ × ℂ) ℂ))).prod
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) ℂ))))

/-- It is `withNormal`. -/
theorem withNormalL_apply (z : ℂ × ℂ) (v : ℂ) : withNormalL (z, v) = withNormal z v :=
  rfl

/-- The linear map which turns the normal plane by `w` after a shear along the arc by `k`. -/
def normalLinear (w : Circle) (k : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  withNormalL.comp ((ContinuousLinearMap.id ℝ (ℂ × ℂ)).prod ((w : ℂ) • (normalPart +
    (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight k)))

/-- The linear map on a vector. -/
theorem normalLinear_apply (w : Circle) (k : ℂ) (v : ℂ × ℂ) :
    normalLinear w k v = withNormal v ((w : ℂ) * (normalPart v + v.1.re • k)) :=
  rfl

/-- Without turn and shear nothing moves. -/
theorem normalLinear_one_zero : normalLinear 1 0 = ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [normalLinear_apply, smul_zero, add_zero, Circle.coe_one, one_mul, withNormal_normalPart]
  rfl

/-- The linear maps depend continuously on turn and shear. -/
theorem continuous_normalLinear : Continuous fun p : Circle × ℂ => normalLinear p.1 p.2 := by
  have h1 : Continuous fun p : Circle × ℂ =>
      (p.1 : ℂ) • (normalPart + (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight
        p.2) :=
    (continuous_subtype_val.comp continuous_fst).smul (continuous_const.add
      ((ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) ℂ
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))).continuous.comp continuous_snd))
  exact continuous_const.clm_comp
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk h1))

/-- Their determinants are positive. -/
theorem det_normalLinear_pos (w : Circle) (k : ℂ) : 0 < (normalLinear w k).det := by
  have hne : ∀ w k, (normalLinear w k).det ≠ 0 := fun w k h => by
    have hinj : Injective (normalLinear w k) := fun u v huv => by
      simp only [normalLinear_apply, withNormal, Prod.mk.injEq, Complex.ext_iff] at huv
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := huv
      have h5 := mul_left_cancel₀ (Circle.coe_ne_zero w) (Complex.ext h2 h4)
      rw [h1, add_left_inj] at h5
      exact Prod.ext (Complex.ext h1 (congrArg Complex.re h5 :))
        (Complex.ext h3 (congrArg Complex.im h5 :))
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 hinj)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hc : Continuous fun p : Circle × ℂ => (normalLinear p.1 p.2).det :=
    ContinuousLinearMap.continuous_det.comp continuous_normalLinear
  by_contra! hle
  have h1 : (normalLinear 1 0).det = 1 := by
    rw [normalLinear_one_zero]
    exact LinearMap.det_id
  obtain ⟨p, hp⟩ := intermediate_value_univ (w, k) (1, 0) hc ⟨hle, h1 ▸ zero_le_one⟩
  exact hne p.1 p.2 hp

/-- The size of a point, off the middle of the lower arc. -/
def turnGauge (z : ℂ × ℂ) : ℝ :=
  max ‖normalPart z‖ |z.2.re|

/-- The size is continuous. -/
theorem continuous_turnGauge : Continuous turnGauge :=
  normalPart.continuous.norm.max ((Complex.continuous_re.comp continuous_snd).abs)

/-- The angle of the turn along the arc: it rises by `2π` over the middle. -/
def turnPhase (s : ℝ) : ℝ :=
  2 * Real.pi * Real.smoothTransition (2 * s + 1 / 2)

/-- The angle of the turn is smooth. -/
theorem contDiff_turnPhase : ContDiff ℝ ∞ turnPhase :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

/-- Away from the middle the turn is whole. -/
theorem exp_turnPhase {s : ℝ} (hs : 1 / 4 ≤ |s|) : Circle.exp (turnPhase s) = 1 := by
  rcases le_abs'.1 hs with h | h
  · rw [turnPhase, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Circle.exp_zero]
  · rw [turnPhase, Real.smoothTransition.one_of_one_le (by linarith), mul_one, Circle.exp_two_pi]

/-- The factor by which the normal plane over a point is turned. -/
def turnMultiplier (η : ℝ) (z : ℂ × ℂ) : Circle :=
  if turnGauge z < η then Circle.exp (turnPhase z.1.re) else 1

/-- The turn over the middle of the lower arc. -/
def sheetTurn (η : ℝ) (i : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  normalLinear (turnMultiplier η z ^ i) 0 z

/-- On the arc the size vanishes. -/
theorem turnGauge_eq_zero {z : ℂ × ℂ} (h : z ∈ sheet) (ht : z.2.re = 0) : turnGauge z = 0 := by
  rw [turnGauge, mem_sheet_iff.1 h, norm_zero, ht, abs_zero, max_self]

/-- The box about the middle of the lower arc. -/
def turnBox (η : ℝ) : Set (ℂ × ℂ) :=
  {z | |z.1.re| ≤ 1 / 4 ∧ turnGauge z < η}

/-- A turned point. -/
theorem sheetTurn_apply (η : ℝ) (i : ℤ) (z : ℂ × ℂ) : sheetTurn η i z =
    withNormal z (((turnMultiplier η z ^ i : Circle) : ℂ) * normalPart z) := by
  rw [sheetTurn, normalLinear_apply, smul_zero, add_zero]

/-- The turn keeps the size. -/
theorem turnGauge_sheetTurn (η : ℝ) (i : ℤ) (z : ℂ × ℂ) :
    turnGauge (sheetTurn η i z) = turnGauge z := by
  rw [sheetTurn_apply, turnGauge, normalPart_withNormal, norm_mul, Circle.norm_coe, one_mul]
  rfl

/-- The turn keeps the factor. -/
theorem turnMultiplier_sheetTurn (η : ℝ) (i : ℤ) (z : ℂ × ℂ) :
    turnMultiplier η (sheetTurn η i z) = turnMultiplier η z := by
  rw [turnMultiplier, turnGauge_sheetTurn, turnMultiplier, sheetTurn_apply]
  rfl

/-- Turns add. -/
theorem sheetTurn_sheetTurn (η : ℝ) (i j : ℤ) (z : ℂ × ℂ) :
    sheetTurn η i (sheetTurn η j z) = sheetTurn η (i + j) z := by
  rw [sheetTurn_apply η i, turnMultiplier_sheetTurn, sheetTurn_apply η j, sheetTurn_apply,
    normalPart_withNormal, zpow_add, Circle.coe_mul, mul_assoc]
  rfl

/-- The turn through nothing. -/
theorem sheetTurn_zero (η : ℝ) (z : ℂ × ℂ) : sheetTurn η 0 z = z := by
  rw [sheetTurn, zpow_zero, normalLinear_one_zero]
  rfl

/-- A turn is injective. -/
theorem injective_sheetTurn (η : ℝ) (i : ℤ) : Injective (sheetTurn η i) := fun x y h => by
  simpa [sheetTurn_sheetTurn, sheetTurn_zero] using congrArg (sheetTurn η (-i)) h

/-- Outside the box the factor is one. -/
theorem turnMultiplier_eq_one_or (η : ℝ) (z : ℂ × ℂ) :
    turnMultiplier η z = 1 ∨ z ∈ turnBox η := by
  rw [turnMultiplier]
  split_ifs with h
  · by_cases hs : |z.1.re| ≤ 1 / 4
    · exact Or.inr ⟨hs, h⟩
    · exact Or.inl (exp_turnPhase (le_of_lt (not_le.1 hs)))
  · exact Or.inl rfl

/-- A point is fixed or lies in the box. -/
theorem sheetTurn_eq_or (η : ℝ) (i : ℤ) (z : ℂ × ℂ) :
    sheetTurn η i z = z ∨ z ∈ turnBox η :=
  (turnMultiplier_eq_one_or η z).imp_left fun h => by
    rw [sheetTurn, h, one_zpow, normalLinear_one_zero]
    rfl

/-- The box is preconnected, being convex. -/
theorem isPreconnected_turnBox (η : ℝ) : IsPreconnected (turnBox η) := by
  refine Convex.isPreconnected ?_
  have h1 : Convex ℝ {z : ℂ × ℂ | |z.1.re| ≤ 1 / 4} := by
    simpa [Set.preimage, abs_le] using (convex_Icc (-(1 / 4 : ℝ)) (1 / 4)).linear_preimage
      (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℂ))
  have h2 : Convex ℝ {z : ℂ × ℂ | turnGauge z < η} := by
    have ha := (convex_ball (0 : ℂ) η).linear_preimage (normalPart : ℂ × ℂ →ₗ[ℝ] ℂ)
    have hb := (convex_Ioo (-η) η).linear_preimage
      (Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ))
    rw [show {z : ℂ × ℂ | turnGauge z < η} =
        (normalPart : ℂ × ℂ →ₗ[ℝ] ℂ) ⁻¹' ball 0 η ∩
          (Complex.reLm.comp (LinearMap.snd ℝ ℂ ℂ)) ⁻¹' Ioo (-η) η by
      ext y
      simp [turnGauge, abs_lt]]
    exact ha.inter hb
  exact h1.inter h2

/-- The turn keeps the box. -/
theorem sheetTurn_mem_turnBox {η : ℝ} (i : ℤ) {z : ℂ × ℂ} (hz : z ∈ turnBox η) :
    sheetTurn η i z ∈ turnBox η := by
  refine ⟨?_, (turnGauge_sheetTurn η i z).trans_lt hz.2⟩
  rw [sheetTurn_apply]
  exact hz.1

/-- The turn fixes the first sheet and, the box being thin, the second. -/
theorem sheetTurn_of_mem_sheets {η : ℝ} (hη : η ≤ 1 / 4) (i : ℤ) {z : ℂ × ℂ}
    (hz : z ∈ sheet ∪ sheet') : sheetTurn η i z = z := by
  rcases hz with hz | hz
  · rw [sheetTurn_apply, mem_sheet_iff.1 hz, mul_zero, ← mem_sheet_iff.1 hz, withNormal_normalPart]
  · refine (sheetTurn_eq_or η i z).resolve_right fun ⟨hs, hg⟩ => ?_
    have h1 : |z.1.im| < η := (Complex.abs_re_le_norm (normalPart z)).trans_lt
      ((le_max_left _ _).trans_lt hg)
    have h2 : z.1.im = 1 - z.1.re ^ 2 := hz.1
    nlinarith [abs_le.1 hs, (abs_lt.1 h1).2]

/-- A turned point is on a sheet when the point is. -/
theorem sheetTurn_mem_iff {η : ℝ} (hη : η ≤ 1 / 4) (i : ℤ) (z : ℂ × ℂ) :
    (sheetTurn η i z ∈ sheet ↔ z ∈ sheet) ∧ (sheetTurn η i z ∈ sheet' ↔ z ∈ sheet') := by
  have key : sheetTurn η i z ∈ sheet ∪ sheet' → sheetTurn η i z = z := fun h =>
    (injective_sheetTurn η i) (sheetTurn_of_mem_sheets hη i h)
  exact ⟨⟨fun h => key (Or.inl h) ▸ h,
      fun h => (sheetTurn_of_mem_sheets hη i (Or.inl h)).symm ▸ h⟩,
    fun h => key (Or.inr h) ▸ h, fun h => (sheetTurn_of_mem_sheets hη i (Or.inr h)).symm ▸ h⟩

/-- The exchange of the two sheets. -/
def sheetSwap (z : ℂ × ℂ) : ℂ × ℂ :=
  (⟨z.1.re, 1 - z.1.re ^ 2 - z.1.im⟩, ⟨z.2.im, z.2.re⟩)

/-- Exchanging twice changes nothing. -/
theorem sheetSwap_sheetSwap (z : ℂ × ℂ) : sheetSwap (sheetSwap z) = z :=
  Prod.ext (Complex.ext rfl (by simp [sheetSwap])) rfl

/-- The exchange is smooth. -/
theorem contDiff_sheetSwap : ContDiff ℝ ∞ sheetSwap := by
  have h : ∀ L : ℂ × ℂ →L[ℝ] ℝ, ContDiff ℝ ∞ L := fun L => L.contDiff
  have hre := h (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))
  exact ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp (hre.prodMk
      ((contDiff_const.sub (hre.pow 2)).sub
        (h (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)))))).prodMk
    ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff.comp
      ((h (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).prodMk
        (h (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))))

/-- The exchange as a diffeomorphism. -/
def sheetSwapDiffeo : Diffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ) ∞ where
  toFun := sheetSwap
  invFun := sheetSwap
  left_inv := sheetSwap_sheetSwap
  right_inv := sheetSwap_sheetSwap
  contMDiff_toFun := contDiff_sheetSwap.contMDiff
  contMDiff_invFun := contDiff_sheetSwap.contMDiff

/-- The exchange exchanges the sheets. -/
theorem sheetSwap_mem_iff (z : ℂ × ℂ) :
    (sheetSwap z ∈ sheet ↔ z ∈ sheet') ∧ (sheetSwap z ∈ sheet' ↔ z ∈ sheet) := by
  simp only [sheet, sheet', sheetSwap, mem_ofPred_eq]
  constructor <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- The turn over the middle of the upper arc. -/
def sheetTurn' (η : ℝ) (j : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  sheetSwap (sheetTurn η j (sheetSwap z))

/-- The turns over both arcs. -/
def doubleTurn (η : ℝ) (i j : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  sheetTurn η i (sheetTurn' η j z)

/-- Where the turns are smooth. -/
def turnDomain (η : ℝ) : Set (ℂ × ℂ) :=
  {z | 1 / 4 < |z.1.re| ∨ turnGauge z < η ∨ turnGauge (sheetSwap z) < η}

/-- The domain is open. -/
theorem isOpen_turnDomain (η : ℝ) : IsOpen (turnDomain η) :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst).abs).union
    ((isOpen_lt continuous_turnGauge continuous_const).union
      (isOpen_lt (continuous_turnGauge.comp contDiff_sheetSwap.continuous) continuous_const))

/-- The exchange keeps the domain. -/
theorem sheetSwap_mem_turnDomain {η : ℝ} {z : ℂ × ℂ} (hz : z ∈ turnDomain η) :
    sheetSwap z ∈ turnDomain η := by
  rcases hz with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (by rwa [sheetSwap_sheetSwap]))
  · exact Or.inr (Or.inl h)

/-- The turn keeps the domain. -/
theorem sheetTurn_mem_turnDomain {η : ℝ} (i : ℤ) {z : ℂ × ℂ} (hz : z ∈ turnDomain η) :
    sheetTurn η i z ∈ turnDomain η := by
  rcases sheetTurn_eq_or η i z with h | h
  · rwa [h]
  · exact Or.inr (Or.inl (sheetTurn_mem_turnBox i h).2)

/-- On the domain the turn has a differential which is a turn after a shear. -/
theorem exists_hasFDerivAt_sheetTurn {η : ℝ} (hη : η ≤ 1 / 4) (i : ℤ) {z : ℂ × ℂ}
    (hz : z ∈ turnDomain η) : ∃ k,
      HasFDerivAt (sheetTurn η i) (normalLinear (turnMultiplier η z ^ i) k) z ∧
        ContDiffAt ℝ ∞ (sheetTurn η i) z := by
  by_cases hg : turnGauge z < η
  · -- the turn is a smooth formula
    let g : ℂ × ℂ → ℂ × ℂ := fun y => withNormalL (y,
      Complex.exp ((((i : ℝ) * turnPhase y.1.re : ℝ) : ℂ) * Complex.I) * normalPart y)
    have hev : sheetTurn η i =ᶠ[𝓝 z] g := by
      filter_upwards [(isOpen_lt continuous_turnGauge continuous_const).mem_nhds hg] with y hy
      rw [sheetTurn_apply, turnMultiplier, if_pos hy, ← Circle.exp_intCast_mul, Circle.coe_exp]
      rfl
    have hs : HasFDerivAt (fun y : ℂ × ℂ => (i : ℝ) * turnPhase y.1.re)
        (((i : ℝ) * deriv turnPhase z.1.re) •
          Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) z := by
      have := ((contDiff_turnPhase.differentiable (by simp) z.1.re).hasDerivAt.const_mul
        (i : ℝ)).comp_hasFDerivAt z
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
      exact this
    have he := ((Complex.ofRealCLM.hasFDerivAt.comp z hs).mul_const Complex.I).cexp
    have hd := withNormalL.hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (he.mul normalPart.hasFDerivAt))
    have hgs : ContDiff ℝ ∞ g := withNormalL.contDiff.comp (contDiff_id.prodMk
      ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_turnPhase.comp
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).contDiff))).mul
          contDiff_const).cexp).mul normalPart.contDiff))
    refine ⟨(((i : ℝ) * deriv turnPhase z.1.re : ℝ) : ℂ) * (Complex.I * normalPart z),
      (hd.congr_fderiv ?_).congr_of_eventuallyEq hev, hgs.contDiffAt.congr_of_eventuallyEq hev⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [normalLinear_apply, turnMultiplier, if_pos hg, ← Circle.exp_intCast_mul, Circle.coe_exp]
    show withNormal _ _ = withNormal _ _
    congr 1
    simp [Complex.real_smul]
    ring
  · -- nothing moves nearby
    have hev : sheetTurn η i =ᶠ[𝓝 z] id := by
      have : ∀ᶠ y in 𝓝 z, 1 / 4 < |y.1.re| ∨ turnGauge (sheetSwap y) < η := by
        refine ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst).abs).union
          (isOpen_lt (continuous_turnGauge.comp contDiff_sheetSwap.continuous)
            continuous_const)).mem_nhds ?_
        exact hz.imp_right fun h => h.resolve_left hg
      filter_upwards [this] with y hy
      refine (sheetTurn_eq_or η i y).resolve_right fun ⟨hs, hy'⟩ => ?_
      rcases hy with h | h
      · exact h.not_ge hs
      · have h1 := (Complex.abs_re_le_norm (normalPart y)).trans_lt ((le_max_left _ _).trans_lt hy')
        have h2 := (Complex.abs_re_le_norm (normalPart (sheetSwap y))).trans_lt
          ((le_max_left _ _).trans_lt h)
        have h1' : y.1.im < η := (abs_lt.1 h1).2
        have h2' : 1 - y.1.re ^ 2 - y.1.im < η := (abs_lt.1 h2).2
        nlinarith [abs_le.1 hs]
    have hw : turnMultiplier η z = 1 := if_neg hg
    refine ⟨0, ?_, contDiffAt_id.congr_of_eventuallyEq hev⟩
    rw [hw, one_zpow, normalLinear_one_zero]
    exact (hasFDerivAt_id z).congr_of_eventuallyEq hev

/-- The turn is a local diffeomorphism on the domain. -/
theorem isLocalDiffeomorphAt_sheetTurn {η : ℝ} (hη : η ≤ 1 / 4) (i : ℤ) {z : ℂ × ℂ}
    (hz : z ∈ turnDomain η) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (sheetTurn η i) z :=
  ⟨{ toFun := sheetTurn η i
     invFun := sheetTurn η (-i)
     source := turnDomain η
     target := turnDomain η
     map_source' := fun _ => sheetTurn_mem_turnDomain i
     map_target' := fun _ => sheetTurn_mem_turnDomain (-i)
     left_inv' := fun x _ => by simp [sheetTurn_sheetTurn, sheetTurn_zero]
     right_inv' := fun x _ => by simp [sheetTurn_sheetTurn, sheetTurn_zero]
     open_source := isOpen_turnDomain η
     open_target := isOpen_turnDomain η
     contMDiffOn_toFun := fun _ hx =>
       (exists_hasFDerivAt_sheetTurn hη i hx).choose_spec.2.contMDiffAt.contMDiffWithinAt
     contMDiffOn_invFun := fun _ hx =>
       (exists_hasFDerivAt_sheetTurn hη (-i) hx).choose_spec.2.contMDiffAt.contMDiffWithinAt },
    hz, fun _ _ => rfl⟩

/-- The double turn is a local diffeomorphism on the domain. -/
theorem isLocalDiffeomorphAt_doubleTurn {η : ℝ} (hη : η ≤ 1 / 4) (i j : ℤ) {z : ℂ × ℂ}
    (hz : z ∈ turnDomain η) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (doubleTurn η i j) z :=
  IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (sheetSwapDiffeo.isLocalDiffeomorph z)
        (isLocalDiffeomorphAt_sheetTurn hη j (sheetSwap_mem_turnDomain hz)))
      (sheetSwapDiffeo.isLocalDiffeomorph _))
    (isLocalDiffeomorphAt_sheetTurn hη i
      (sheetSwap_mem_turnDomain (sheetTurn_mem_turnDomain j (sheetSwap_mem_turnDomain hz))))

/-- The double turn is injective. -/
theorem injective_doubleTurn (η : ℝ) (i j : ℤ) : Injective (doubleTurn η i j) :=
  (injective_sheetTurn η i).comp (sheetSwapDiffeo.injective.comp
    ((injective_sheetTurn η j).comp sheetSwapDiffeo.injective))

/-- A doubly turned point is on a sheet when the point is. -/
theorem doubleTurn_mem_iff {η : ℝ} (hη : η ≤ 1 / 4) (i j : ℤ) (z : ℂ × ℂ) :
    (doubleTurn η i j z ∈ sheet ↔ z ∈ sheet) ∧ (doubleTurn η i j z ∈ sheet' ↔ z ∈ sheet') := by
  constructor
  · rw [doubleTurn, (sheetTurn_mem_iff hη i _).1, sheetTurn', (sheetSwap_mem_iff _).1,
      (sheetTurn_mem_iff hη j _).2, (sheetSwap_mem_iff _).2]
  · rw [doubleTurn, (sheetTurn_mem_iff hη i _).2, sheetTurn', (sheetSwap_mem_iff _).2,
      (sheetTurn_mem_iff hη j _).1, (sheetSwap_mem_iff _).1]

/-- The double turn fixes both sheets. -/
theorem doubleTurn_of_mem_sheets {η : ℝ} (hη : η ≤ 1 / 4) (i j : ℤ) {z : ℂ × ℂ}
    (hz : z ∈ sheet ∪ sheet') : doubleTurn η i j z = z := by
  have h : sheetSwap z ∈ sheet ∪ sheet' :=
    hz.symm.imp (sheetSwap_mem_iff z).1.2 (sheetSwap_mem_iff z).2.2
  rw [doubleTurn, sheetTurn', sheetTurn_of_mem_sheets hη j h, sheetSwap_sheetSwap,
    sheetTurn_of_mem_sheets hη i hz]

/-- The turns act on the component of the left corner in the part of `N` where they are smooth. -/
def turnNhd (N : Set (ℂ × ℂ)) (η : ℝ) : Set (ℂ × ℂ) :=
  connectedComponentIn (N ∩ turnDomain η) ((-1 : ℂ), 0)

variable {N : Set (ℂ × ℂ)} {η : ℝ}

/-- The neighbourhood is inside `N` and the domain. -/
theorem turnNhd_subset : turnNhd N η ⊆ N ∩ turnDomain η :=
  connectedComponentIn_subset _ _

/-- The left corner is in `N` and the domain. -/
theorem corner_mem (hη0 : 0 < η) (he : whitneyEdge ×ˢ {0} ⊆ N) :
    ((-1 : ℂ), (0 : ℂ)) ∈ N ∩ turnDomain η :=
  ⟨he ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩, rfl⟩,
    Or.inr (Or.inl ((turnGauge_eq_zero (by simp [sheet]) (by simp)).trans_lt hη0))⟩

/-- The two arcs are in the neighbourhood. -/
theorem edge_subset_turnNhd (hη0 : 0 < η) (he : whitneyEdge ×ˢ {0} ⊆ N) :
    whitneyEdge ×ˢ {0} ⊆ turnNhd N η := by
  refine (isPreconnected_whitneyEdge.prod isPreconnected_singleton).subset_connectedComponentIn
    ⟨⟨⟨by norm_num, by norm_num⟩, Or.inl (by norm_num)⟩, rfl⟩ fun z hz => ⟨he hz, ?_⟩
  obtain ⟨⟨-, hx⟩, hy⟩ := hz
  have hy0 : z.2 = 0 := hy
  rcases hx with hx | hx
  · exact Or.inr (Or.inl ((turnGauge_eq_zero ⟨hx, by simp [hy0]⟩ (by simp [hy0])).trans_lt hη0))
  · exact Or.inr (Or.inr ((turnGauge_eq_zero ((sheetSwap_mem_iff z).1.2 ⟨hx, by simp [hy0]⟩)
      (by simp [sheetSwap, hy0])).trans_lt hη0))

/-- Both boxes inside `N` are in the neighbourhood. -/
theorem turnBox_subset_turnNhd (hη0 : 0 < η) (he : whitneyEdge ×ˢ {0} ⊆ N)
    (hb : turnBox η ⊆ N) : turnBox η ⊆ turnNhd N η := by
  intro z hz
  have h0 : ((0 : ℂ), (0 : ℂ)) ∈ turnBox η :=
    ⟨by norm_num, (turnGauge_eq_zero (by simp [sheet]) (by simp)).trans_lt hη0⟩
  have hmid := edge_subset_turnNhd hη0 he
    (show ((0 : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ {0} from
      ⟨⟨⟨le_rfl, by norm_num⟩, Or.inl rfl⟩, rfl⟩)
  rw [turnNhd, connectedComponentIn_eq hmid]
  exact (isPreconnected_turnBox η).subset_connectedComponentIn h0
    (show turnBox η ⊆ N ∩ turnDomain η from fun y hy => ⟨hb hy, Or.inr (Or.inl hy.2)⟩) hz

/-- The turn keeps `N` and the domain. -/
theorem sheetTurn_mem_inter (hb : turnBox η ⊆ N) (i : ℤ) {z : ℂ × ℂ}
    (hz : z ∈ N ∩ turnDomain η) : sheetTurn η i z ∈ N ∩ turnDomain η := by
  refine ⟨?_, sheetTurn_mem_turnDomain i hz.2⟩
  rcases sheetTurn_eq_or η i z with h | h
  · rw [h]; exact hz.1
  · exact hb (sheetTurn_mem_turnBox i h)

/-- The double turn keeps `N` and the domain. -/
theorem doubleTurn_mem_inter (hb : turnBox η ⊆ N) (hb' : sheetSwap '' turnBox η ⊆ N) (i j : ℤ)
    {z : ℂ × ℂ} (hz : z ∈ N ∩ turnDomain η) : doubleTurn η i j z ∈ N ∩ turnDomain η := by
  refine sheetTurn_mem_inter hb i ⟨?_,
    sheetSwap_mem_turnDomain (sheetTurn_mem_turnDomain j (sheetSwap_mem_turnDomain hz.2))⟩
  rcases sheetTurn_eq_or η j (sheetSwap z) with h | h
  · rw [sheetTurn', h, sheetSwap_sheetSwap]; exact hz.1
  · exact hb' ⟨_, sheetTurn_mem_turnBox j h, rfl⟩

/-- The double turn keeps the neighbourhood. -/
theorem mapsTo_doubleTurn (hη0 : 0 < η) (hη : η ≤ 1 / 4) (he : whitneyEdge ×ˢ {0} ⊆ N)
    (hb : turnBox η ⊆ N) (hb' : sheetSwap '' turnBox η ⊆ N) (i j : ℤ) :
    MapsTo (doubleTurn η i j) (turnNhd N η) (turnNhd N η) := fun z hz => by
  have hc : ContinuousOn (doubleTurn η i j) (turnNhd N η) := fun y hy =>
    (isLocalDiffeomorphAt_doubleTurn hη i j (turnNhd_subset hy).2).contMDiffAt.continuousAt
      |>.continuousWithinAt
  refine (isPreconnected_connectedComponentIn.image _ hc).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (corner_mem hη0 he),
      doubleTurn_of_mem_sheets hη i j (Or.inl (by simp [sheet]))⟩ ?_ (mem_image_of_mem _ hz)
  rintro _ ⟨y, hy, rfl⟩
  exact doubleTurn_mem_inter hb hb' i j (turnNhd_subset hy)

/-- Thin boxes about the middles of the arcs lie in a neighbourhood of the arcs. -/
theorem exists_turnBox_subset (hN : IsOpen N) (he : whitneyEdge ×ˢ {0} ⊆ N) :
    ∃ η, 0 < η ∧ η ≤ 1 / 4 ∧ turnBox η ⊆ N ∧ sheetSwap '' turnBox η ⊆ N := by
  obtain ⟨δ, hδ, hδN⟩ :=
    (isCompact_whitneyEdge.prod isCompact_singleton).exists_thickening_subset_open hN he
  refine ⟨min (1 / 4) (δ / 4), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_, ?_⟩
  all_goals
    intro z hz
    refine hδN (mem_thickening_iff.2 ?_)
  · obtain ⟨hs, hg⟩ := hz
    have hg' := hg.trans_le (min_le_right _ _)
    have h1 := (Complex.abs_re_le_norm (normalPart z)).trans_lt ((le_max_left _ _).trans_lt hg')
    have h2 := (Complex.abs_im_le_norm (normalPart z)).trans_lt ((le_max_left _ _).trans_lt hg')
    have h3 := (le_max_right _ _).trans_lt hg'
    rw [normalPart_apply] at h1 h2
    have hx := z.2.norm_le_abs_re_add_abs_im
    refine ⟨((⟨z.1.re, 0⟩ : ℂ), 0), ⟨⟨⟨le_rfl, show (0 : ℝ) ≤ 1 - z.1.re ^ 2 by
      nlinarith [abs_le.1 hs]⟩, Or.inl rfl⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    refine max_lt ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_) (by linarith)
    simp only [Complex.sub_re, Complex.sub_im, sub_self, abs_zero, sub_zero, zero_add]
    linarith
  · obtain ⟨y, ⟨hs, hg⟩, rfl⟩ := hz
    have hg' := hg.trans_le (min_le_right _ _)
    have h1 := (Complex.abs_re_le_norm (normalPart y)).trans_lt ((le_max_left _ _).trans_lt hg')
    have h2 := (Complex.abs_im_le_norm (normalPart y)).trans_lt ((le_max_left _ _).trans_lt hg')
    have h3 := (le_max_right _ _).trans_lt hg'
    rw [normalPart_apply] at h1 h2
    have hx := (sheetSwap y).2.norm_le_abs_re_add_abs_im
    have hre : (sheetSwap y).2.re = y.2.im := rfl
    have him : (sheetSwap y).2.im = y.2.re := rfl
    rw [hre, him] at hx
    refine ⟨((⟨y.1.re, 1 - y.1.re ^ 2⟩ : ℂ), 0), ⟨⟨⟨show (0 : ℝ) ≤ 1 - y.1.re ^ 2 by
      nlinarith [abs_le.1 hs], le_rfl⟩, Or.inr rfl⟩, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
    refine max_lt ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_) (by linarith)
    simp only [sheetSwap, Complex.sub_re, Complex.sub_im, sub_self, abs_zero, zero_add,
      sub_sub_cancel_left, abs_neg]
    linarith

variable {M : ClosedFour} {F F' : SphereModel → M.carrier}
  {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → M.carrier}

/-- **The turned models.** -/
theorem IsWhitneyModel.comp_doubleTurn (h : IsWhitneyModel F F' p q Θ N) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hb : turnBox η ⊆ N) (hb' : sheetSwap '' turnBox η ⊆ N) (i j : ℤ) :
    IsWhitneyModel F F' p q (Θ ∘ doubleTurn η i j) (turnNhd N η) := by
  have hmaps := mapsTo_doubleTurn hη0 hη h.edge_subset hb hb' i j
  have hN : ∀ z ∈ turnNhd N η, doubleTurn η i j z ∈ N := fun z hz =>
    (turnNhd_subset (hmaps hz)).1
  refine ⟨(h.isOpen.inter (isOpen_turnDomain η)).connectedComponentIn,
    edge_subset_turnNhd hη0 h.edge_subset, fun z hz => IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_doubleTurn hη i j (turnNhd_subset hz).2)
      (h.isLocalDiffeomorphAt _ (hN z hz)),
    fun x hx y hy hxy => injective_doubleTurn η i j (h.injOn (hN x hx) (hN y hy) hxy),
    fun z hz => (h.mem_core_iff _ (hN z hz)).trans (doubleTurn_mem_iff hη i j z).1,
    fun z hz => (h.mem_core_iff' _ (hN z hz)).trans (doubleTurn_mem_iff hη i j z).2, ?_, ?_⟩
  · rw [comp_apply, doubleTurn_of_mem_sheets hη i j (Or.inl (by simp [sheet]))]
    exact h.apply_left
  · rw [comp_apply, doubleTurn_of_mem_sheets hη i j (Or.inl (by simp [sheet]))]
    exact h.apply_right

end HandleCalculus.Wall
