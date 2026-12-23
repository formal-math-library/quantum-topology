/-
Balls about the sides of the model with a prescribed field at the rim of their discs.
-/
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ball

/-!
# The balls of the sides

On each side of the model a ball of radius `√(3/10)` in the plane of the sheet and `7/20` across it is
centred at the flat disc.  Near its rim the normal plane is stretched by a map that keeps the unit
disc, so that the framing of the round unknot goes to any given vector.

## Main definitions and results

* `Lasagna.TwistModel.normalStretch`: the map that keeps the unit disc.
* `Lasagna.TwistModel.sideBall`: the ball; `crosses_sideBall`: its rim is the round unknot.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A stretch of the plane by `k` at `0` that keeps the unit disc. -/
def normalStretch (k : ℝ) (ν : ℂ) : ℂ := (k / Real.sqrt (1 + (k ^ 2 - 1) * ‖ν‖ ^ 2)) • ν

/-- Where it is defined. -/
def stretchDen (k : ℝ) (ν : ℂ) : ℝ := 1 + (k ^ 2 - 1) * ‖ν‖ ^ 2

variable {k : ℝ} {ν : ℂ}

theorem stretchDen_pos (hk : 0 < k) (h : ‖ν‖ ≤ 1) : 0 < stretchDen k ν := by
  have h2 : ‖ν‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 h
  unfold stretchDen
  rcases eq_or_lt_of_le h2 with e | e
  · rw [e]; nlinarith
  · nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg ‖ν‖)]

theorem norm_sq_normalStretch (h : 0 < stretchDen k ν) :
    ‖normalStretch k ν‖ ^ 2 = k ^ 2 * ‖ν‖ ^ 2 / stretchDen k ν := by
  rw [normalStretch, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    show Real.sqrt (1 + (k ^ 2 - 1) * ‖ν‖ ^ 2) ^ 2 = stretchDen k ν from Real.sq_sqrt h.le]
  ring

/-- The stretch by `1 / k` undoes that by `k`. -/
theorem normalStretch_inv (hk : 0 < k) (h : 0 < stretchDen k ν) :
    stretchDen k⁻¹ (normalStretch k ν) = (stretchDen k ν)⁻¹ ∧
      normalStretch k⁻¹ (normalStretch k ν) = ν := by
  have hd : stretchDen k⁻¹ (normalStretch k ν) = (stretchDen k ν)⁻¹ := by
    rw [stretchDen, norm_sq_normalStretch h]
    field_simp
    rw [stretchDen]
    ring
  refine ⟨hd, ?_⟩
  conv_lhs => rw [normalStretch]
  rw [show 1 + (k⁻¹ ^ 2 - 1) * ‖normalStretch k ν‖ ^ 2 = (stretchDen k ν)⁻¹ from hd, normalStretch,
    smul_smul]
  conv_rhs => rw [← one_smul ℝ ν]
  congr 1
  rw [Real.sqrt_inv, show 1 + (k ^ 2 - 1) * ‖ν‖ ^ 2 = stretchDen k ν from rfl]
  have := (Real.sqrt_pos.2 h).ne'
  field_simp

/-- The stretch along the rim. -/
def sideGrowth (l u : ℝ) : ℝ := Real.exp (l * rise (9 / 10) (1 / 20) u)

theorem sideGrowth_pos (l u : ℝ) : 0 < sideGrowth l u := Real.exp_pos _

theorem contDiff_sideGrowth (l : ℝ) : ContDiff ℝ ∞ (sideGrowth l) :=
  (contDiff_const.mul contDiff_rise).exp

/-- The radius of the ball in the plane of the sheet, where the shift of the field begins. -/
def sideRadius : ℝ := Real.sqrt (3 / 10)

theorem sideRadius_sq : sideRadius ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)

theorem sideRadius_pos : 0 < sideRadius := Real.sqrt_pos.2 (by norm_num)

/-- The two planes of the parameter of a ball. -/
def flatSplit : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj 2).prod (EuclideanSpace.proj 3)))

theorem flatSplit_apply (e : EuclideanSpace ℝ (Fin 4)) :
    flatSplit e = (⟨e 0, e 1⟩, ⟨e 2, e 3⟩) := rfl

/-- The inverse of `flatSplit`. -/
def flatJoin (z : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[z.1.re, z.1.im, z.2.re, z.2.im]

theorem flatSplit_flatJoin (z : ℂ × ℂ) : flatSplit (flatJoin z) = z := by
  rw [flatSplit_apply]
  rfl

theorem flatJoin_flatSplit (e : EuclideanSpace ℝ (Fin 4)) : flatJoin (flatSplit e) = e := by
  ext i
  fin_cases i <;> rfl

theorem contDiff_flatJoin : ContDiff ℝ ∞ flatJoin := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [Complex.reCLM.contDiff.comp contDiff_fst, Complex.imCLM.contDiff.comp contDiff_fst,
    Complex.reCLM.contDiff.comp contDiff_snd, Complex.imCLM.contDiff.comp contDiff_snd]

theorem norm_sq_flatSplit (e : EuclideanSpace ℝ (Fin 4)) :
    ‖e‖ ^ 2 = ‖(flatSplit e).1‖ ^ 2 + ‖(flatSplit e).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, flatSplit_apply, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The sign of the orientation of the disc of a side. -/
def sideSign (β : Bool) : ℝ := if β then 1 else -1

theorem sideSign_cases (β : Bool) : sideSign β = 1 ∨ sideSign β = -1 := by
  cases β <;> simp [sideSign]

/-- The height of the disc of a side. -/
def sideHeight (β : Bool) : ℝ := if β then 3 / 8 else -(3 / 8)

/-- The ball of a side: the unit of the normal plane goes to the direction `u`, by `exp l / (20/7)`
at the rim. -/
def sideMap (β : Bool) (l : ℝ) (u : ℂ) (e : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  modelCoord (sideRadius • spin (sideSign β) (flatSplit e).1, (sideHeight β : ℂ) +
    (7 / 20 : ℝ) • (u * spin (sideSign β)
      (normalStretch (sideGrowth l (‖(flatSplit e).1‖ ^ 2)) (flatSplit e).2)))

/-- Its inverse. -/
def sideInv (β : Bool) (l : ℝ) (u : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  let z := spin (sideSign β) (sideRadius⁻¹ • (modelInv y).1)
  flatJoin (z, normalStretch (sideGrowth l (‖z‖ ^ 2))⁻¹
    (spin (sideSign β) (u⁻¹ * ((20 / 7 : ℝ) • ((modelInv y).2 - (sideHeight β : ℂ))))))

/-- The domain of the ball. -/
def sideDomain (l : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {e | 0 < stretchDen (sideGrowth l (‖(flatSplit e).1‖ ^ 2)) (flatSplit e).2}

variable {β : Bool} {l : ℝ} {u : ℂ} {e y : EuclideanSpace ℝ (Fin 4)}

theorem isOpen_sideDomain (l : ℝ) : IsOpen (sideDomain l) := by
  refine isOpen_lt continuous_const ?_
  exact continuous_const.add (((((contDiff_sideGrowth l).continuous.comp
    (flatSplit.continuous.fst.norm.pow 2)).pow 2).sub continuous_const).mul
      (flatSplit.continuous.snd.norm.pow 2))

theorem closedBall_subset_sideDomain (l : ℝ) : closedBall 0 1 ⊆ sideDomain l := fun e he => by
  refine stretchDen_pos (sideGrowth_pos _ _) ?_
  have h := norm_sq_flatSplit e
  nlinarith [mem_closedBall_zero_iff.1 he, norm_nonneg e, norm_nonneg (flatSplit e).2,
    sq_nonneg ‖(flatSplit e).1‖]

theorem sideInv_sideMap (hu : ‖u‖ = 1) (he : e ∈ sideDomain l) :
    sideInv β l u (sideMap β l u e) = e := by
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  simp only [sideInv, sideMap, modelInv_modelCoord, add_sub_cancel_left, smul_smul]
  rw [inv_mul_cancel₀ sideRadius_pos.ne', show (20 / 7 : ℝ) * (7 / 20) = 1 by norm_num, one_smul,
    one_smul]
  rw [spin_spin (sideSign_cases β), inv_mul_cancel_left₀ hu0, spin_spin (sideSign_cases β),
    (normalStretch_inv (sideGrowth_pos _ _) he).2, Prod.mk.eta, flatJoin_flatSplit]

theorem contDiffAt_normalStretch {z : EuclideanSpace ℝ (Fin 4)} (g : EuclideanSpace ℝ (Fin 4) → ℝ)
    (n : EuclideanSpace ℝ (Fin 4) → ℂ) (hg : ContDiffAt ℝ ∞ g z) (hn : ContDiffAt ℝ ∞ n z)
    (h : 0 < stretchDen (g z) (n z)) :
    ContDiffAt ℝ ∞ (fun y => normalStretch (g y) (n y)) z :=
  (hg.div ((contDiffAt_const.add (((hg.pow 2).sub contDiffAt_const).mul (hn.norm_sq ℝ))).sqrt h.ne')
    (Real.sqrt_pos.2 h).ne').smul hn

theorem contDiffAt_sideMap (he : e ∈ sideDomain l) : ContDiffAt ℝ ∞ (sideMap β l u) e := by
  have h1 : ContDiffAt ℝ ∞ (fun x => (flatSplit x).1) e :=
    contDiffAt_fst.comp e flatSplit.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x => (flatSplit x).2) e :=
    contDiffAt_snd.comp e flatSplit.contDiff.contDiffAt
  exact modelCoord.contDiff.contDiffAt.comp e
    ((((spin (sideSign β)).contDiff.contDiffAt.comp e h1).const_smul sideRadius).prodMk
      (contDiffAt_const.add ((contDiffAt_const.mul ((spin (sideSign β)).contDiff.contDiffAt.comp e
        (contDiffAt_normalStretch _ _ ((contDiff_sideGrowth l).contDiffAt.comp e (h1.norm_sq ℝ)) h2
          he))).const_smul (7 / 20 : ℝ))))

theorem injOn_sideMap (hu : ‖u‖ = 1) : InjOn (sideMap β l u) (sideDomain l) :=
  fun a ha b hb h => by rw [← sideInv_sideMap (β := β) hu ha, h, sideInv_sideMap hu hb]

theorem injective_fderiv_sideMap (hu : ‖u‖ = 1) (he : e ∈ sideDomain l) :
    Injective (fderiv ℝ (sideMap β l u) e) := by
  have hd : 0 < stretchDen (sideGrowth l (‖sideRadius⁻¹ • (modelInv (sideMap β l u e)).1‖ ^ 2))⁻¹
      ((20 / 7 : ℝ) • ((modelInv (sideMap β l u e)).2 - (sideHeight β : ℂ))) := by
    simp only [sideMap, modelInv_modelCoord, add_sub_cancel_left, smul_smul]
    rw [inv_mul_cancel₀ sideRadius_pos.ne', show (20 / 7 : ℝ) * (7 / 20) = 1 by norm_num, one_smul,
      one_smul]
    have := (normalStretch_inv (sideGrowth_pos l _) he).1
    unfold stretchDen at this ⊢
    rw [norm_spin (sideSign_cases β), norm_mul, hu, one_mul, norm_spin (sideSign_cases β), this]
    exact inv_pos.2 he
  have h1 : ContDiffAt ℝ ∞ (fun y => spin (sideSign β) (sideRadius⁻¹ • (modelInv y).1))
      (sideMap β l u e) :=
    (spin (sideSign β)).contDiff.contDiffAt.comp _
      ((contDiffAt_fst.comp _ modelInv.contDiff.contDiffAt).const_smul sideRadius⁻¹)
  have h2 : ContDiffAt ℝ ∞ (fun y => spin (sideSign β)
      (u⁻¹ * ((20 / 7 : ℝ) • ((modelInv y).2 - (sideHeight β : ℂ))))) (sideMap β l u e) :=
    (spin (sideSign β)).contDiff.contDiffAt.comp _ (contDiffAt_const.mul
      (((contDiffAt_snd.comp _ modelInv.contDiff.contDiffAt).sub contDiffAt_const).const_smul
        (20 / 7 : ℝ)))
  have hI : DifferentiableAt ℝ (sideInv β l u) (sideMap β l u e) := by
    refine ((contDiff_flatJoin.contDiffAt).comp _ (h1.prodMk (contDiffAt_normalStretch _ _
      (((contDiff_sideGrowth l).contDiffAt.comp _ (h1.norm_sq ℝ)).inv (sideGrowth_pos _ _).ne') h2
      ?_))).differentiableAt (by simp)
    unfold stretchDen at hd ⊢
    simpa only [Pi.inv_apply, Function.comp_apply, norm_spin (sideSign_cases β), norm_mul,
      norm_inv, hu, inv_one, one_mul] using hd
  have h := (hI.hasFDerivAt.comp e ((contDiffAt_sideMap (u := u) (β := β) he).differentiableAt
    (by simp)).hasFDerivAt).congr_of_eventuallyEq (f₁ := id) (eventually_of_mem
      ((isOpen_sideDomain l).mem_nhds he) fun x hx => (sideInv_sideMap hu hx).symm)
  intro a b hab
  have := h.unique (hasFDerivAt_id e)
  calc a = _ := (DFunLike.congr_fun this a).symm
    _ = _ := congrArg (fderiv ℝ (sideInv β l u) (sideMap β l u e)) hab
    _ = b := DFunLike.congr_fun this b

/-- At the middle the ball is linear and positive. -/
theorem det_fderiv_sideMap_zero_pos (hu : ‖u‖ = 1) :
    0 < (fderiv ℝ (sideMap β l u) (flatJoin 0)).det := by
  set P : ℂ × ℂ →L[ℝ] ℂ × ℂ := (sideRadius • spin (sideSign β)).prodMap
    ((7 / 20 : ℝ) • ((ContinuousLinearMap.mul ℝ ℂ u).comp (spin (sideSign β))))
  set J := modelCoord.comp (P.comp flatSplit)
  have h0 : flatJoin 0 = 0 := by rw [← map_zero flatSplit, flatJoin_flatSplit]
  have hJ : HasFDerivAt (sideMap β l u) J 0 := by
    have h : HasFDerivAt (fun x => normalStretch (sideGrowth l (‖(flatSplit x).1‖ ^ 2))
        (flatSplit x).2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp flatSplit) 0 := by
      have hs : (fun x : EuclideanSpace ℝ (Fin 4) => sideGrowth l (‖(flatSplit x).1‖ ^ 2) /
          Real.sqrt (1 + (sideGrowth l (‖(flatSplit x).1‖ ^ 2) ^ 2 - 1) *
            ‖(flatSplit x).2‖ ^ 2)) =ᶠ[𝓝 0] fun _ => 1 := by
        filter_upwards [(flatSplit.continuous.fst.norm.pow 2).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (show ‖(flatSplit (0 : EuclideanSpace ℝ (Fin 4))).1‖ ^ 2 < 9 / 10 by
            simp))] with x hx
        have hx' : ‖(flatSplit x).1‖ ^ 2 ≤ 9 / 10 := le_of_lt hx
        simp only [sideGrowth, rise_eq_zero (by norm_num : (0 : ℝ) < 1 / 20) hx', mul_zero,
          Real.exp_zero, one_pow, sub_self, zero_mul, add_zero, Real.sqrt_one, div_one]
      refine (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp flatSplit).hasFDerivAt).congr_of_eventuallyEq ?_
      filter_upwards [hs] with x hx
      simp [normalStretch, hx]
    exact modelCoord.hasFDerivAt.comp 0
      (((((spin (sideSign β)).hasFDerivAt.comp 0
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp flatSplit).hasFDerivAt)).const_smul sideRadius).prodMk
        (((((ContinuousLinearMap.mul ℝ ℂ u).hasFDerivAt.comp 0
          ((spin (sideSign β)).hasFDerivAt.comp 0 h))).const_smul (7 / 20 : ℝ)).const_add
            (sideHeight β : ℂ)))
  rw [h0, hJ.fderiv, ContinuousLinearMap.det]
  let E : (ℂ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    LinearEquiv.ofLinearMap modelCoord.toLinearMap modelInv.toLinearMap
      (LinearMap.ext modelCoord_modelInv) (LinearMap.ext modelInv_modelCoord)
  have hperm : (modelCoord.comp flatSplit).toLinearMap.det = 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    simp [LinearMap.toMatrix_apply, Matrix.det_succ_row_zero, Fin.sum_univ_succ, modelCoord,
      flatSplit_apply, Fin.succAbove]
  have hspin : (spin (sideSign β) : ℂ →ₗ[ℝ] ℂ).det = -sideSign β := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, spin_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have hmul : (ContinuousLinearMap.mul ℝ ℂ u : ℂ →ₗ[ℝ] ℂ).det = 1 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    have h := congrArg (· ^ 2) hu
    simp [Complex.sq_norm, Complex.normSq_apply] at h
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI,
      Complex.coe_basisOneI_repr]
    linear_combination h
  rw [show (J : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((E : ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ (P : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) ∘ₗ
        (E.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ)) ∘ₗ
        (modelCoord.comp flatSplit).toLinearMap from
    LinearMap.ext fun x => by simp [J, E, modelInv_modelCoord],
    LinearMap.det_comp, LinearMap.det_conj, hperm, mul_one,
    show (P : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) = LinearMap.prodMap
      (sideRadius • (spin (sideSign β) : ℂ →ₗ[ℝ] ℂ)) ((7 / 20 : ℝ) •
        ((ContinuousLinearMap.mul ℝ ℂ u : ℂ →ₗ[ℝ] ℂ) ∘ₗ (spin (sideSign β) : ℂ →ₗ[ℝ] ℂ))) from rfl,
    LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_comp, hspin,
    hmul, Complex.finrank_real_complex]
  rcases sideSign_cases β with h | h <;> rw [h] <;> norm_num <;> positivity [sideRadius_pos]

/-- The ball is positive. -/
theorem det_fderiv_sideMap_pos (hu : ‖u‖ = 1) (he : e ∈ sideDomain l) :
    0 < (fderiv ℝ (sideMap β l u) e).det := by
  have hne : ∀ x ∈ sideDomain l, (fderiv ℝ (sideMap β l u) x).det ≠ 0 := fun x hx h0 => by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    exact hw0 (injective_fderiv_sideMap hu hx (by
      rw [map_zero]; exact LinearMap.mem_ker.1 hw))
  have hon : ContDiffOn ℝ ∞ (sideMap β l u) (sideDomain l) := fun x hx =>
    (contDiffAt_sideMap hx).contDiffWithinAt
  have hcont := ContinuousLinearMap.continuous_det.comp_continuousOn
    (hon.continuousOn_fderiv_of_isOpen (isOpen_sideDomain l) (by simp))
  -- two segments lead to the middle: first down to the disc, then along it
  have key : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 4), Continuous γ →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ sideDomain l) → 0 < (fderiv ℝ (sideMap β l u) (γ 0)).det →
      0 < (fderiv ℝ (sideMap β l u) (γ 1)).det := fun γ hγ hmem h0 => by
    by_contra h1
    rw [not_lt] at h1
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one
      (hcont.comp hγ.continuousOn hmem) ⟨h1, h0.le⟩
    exact hne _ (hmem t ht) hzero
  set z := (flatSplit e).1
  have hdisc : 0 < (fderiv ℝ (sideMap β l u) (flatJoin (z, 0))).det := by
    have h := key (fun t => flatJoin (t • z, 0))
      (contDiff_flatJoin.continuous.comp ((continuous_id.smul continuous_const).prodMk
        continuous_const)) (fun t _ => by simp [sideDomain, flatSplit_flatJoin, stretchDen])
      (by simpa [Prod.mk_zero_zero] using det_fderiv_sideMap_zero_pos hu)
    simpa using h
  have h := key (fun t => flatJoin (z, t • (flatSplit e).2))
    (contDiff_flatJoin.continuous.comp (continuous_const.prodMk
      (continuous_id.smul continuous_const))) (fun t ⟨t0, t1⟩ => ?_) (by simpa using hdisc)
  · simpa [z, flatJoin_flatSplit] using h
  · have he' : 0 < stretchDen (sideGrowth l (‖z‖ ^ 2)) (flatSplit e).2 := he
    simp only [sideDomain, mem_ofPred_eq, flatSplit_flatJoin, stretchDen, norm_smul,
      Real.norm_of_nonneg t0] at he' ⊢
    have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff₀ t0).2 t1
    rcases eq_or_lt_of_le (sq_nonneg t) with h | h
    · rw [mul_pow, ← h]; simp
    · nlinarith [mul_pos h he']

/-- The exponent for which the framing of the round unknot goes to a vector of length `‖v‖`. -/
def sideExponent (v : ℂ) : ℝ := Real.log (20 / 7 * ‖v‖)

/-- The direction of a vector. -/
def sideDirection (v : ℂ) : ℂ := ‖v‖⁻¹ • v

theorem norm_sideDirection {v : ℂ} (hv : v ≠ 0) : ‖sideDirection v‖ = 1 :=
  norm_smul_inv_norm hv

/-- The ball of a side whose rim has the field `v`. -/
def sideBall (β : Bool) (v : ℂ) (hv : v ≠ 0) : Ball (Manifold.Orientation.euclidean 4) where
  toFun := sideMap β (sideExponent v) (sideDirection v)
  exists_open' := ⟨_, isOpen_sideDomain _, closedBall_subset_sideDomain _,
    fun _ he => (contMDiffAt_iff_contDiffAt.2 (contDiffAt_sideMap he)).contMDiffWithinAt,
    injOn_sideMap (norm_sideDirection hv),
    fun _ he => Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (det_fderiv_sideMap_pos (norm_sideDirection hv) he),
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩

theorem norm_normalStretch_le_one {k : ℝ} {ν : ℂ} (hk : 0 < k) (h : ‖ν‖ ≤ 1) :
    ‖normalStretch k ν‖ ≤ 1 := by
  have hd := stretchDen_pos hk h
  have h2 : ‖ν‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 h
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  rw [norm_sq_normalStretch hd, div_le_one hd, stretchDen]
  linarith [mul_comm (k ^ 2 - 1) (‖ν‖ ^ 2)]

/-- The coordinates of a point of the closed ball. -/
theorem exists_sideBall_coord {v : ℂ} (hv : v ≠ 0) {e : EuclideanSpace ℝ (Fin 4)}
    (he : ‖e‖ ≤ 1) : ∃ w δ : ℂ, (sideBall β v hv).toFun e =
      modelCoord (w, (sideHeight β : ℂ) + δ) ∧ ‖w‖ ^ 2 ≤ 3 / 10 ∧ ‖δ‖ ≤ 7 / 20 ∧
      (δ = 0 → (flatSplit e).2 = 0) := by
  have hn := norm_sq_flatSplit e
  have he2 : ‖e‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 he
  have h1 : ‖(flatSplit e).1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖(flatSplit e).2‖]
  have h2 : ‖(flatSplit e).2‖ ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [sq_nonneg ‖(flatSplit e).1‖])
  set k := sideGrowth (sideExponent v) (‖(flatSplit e).1‖ ^ 2)
  have hk : 0 < k := sideGrowth_pos _ _
  refine ⟨_, _, rfl, ?_, ?_, fun h => ?_⟩
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sideRadius_sq,
      norm_spin (sideSign_cases β)]
    linarith
  · rw [norm_smul, norm_mul, norm_sideDirection hv, one_mul, norm_spin (sideSign_cases β),
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_normalStretch_le_one hk h2]
  · have hne : sideDirection v ≠ 0 := fun e0 => by simpa [e0] using norm_sideDirection hv
    have h0 : normalStretch k (flatSplit e).2 = 0 := by
      rw [← norm_eq_zero, ← norm_spin (sideSign_cases β), norm_eq_zero]
      exact (mul_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (by norm_num))).resolve_left hne
    exact (smul_eq_zero.1 h0).resolve_left
      (div_pos hk (Real.sqrt_pos.2 (stretchDen_pos hk h2))).ne'

theorem sideBall_image_subset {v : ℂ} (hv : v ≠ 0) :
    (sideBall β v hv).image ⊆ Metric.ball 0 1 ∩ {y | if β then 0 < y 0 else y 0 < 0} := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨w, δ, hx, hw, hδ, -⟩ := exists_sideBall_coord (β := β) hv (mem_closedBall_zero_iff.1 he)
  have hre := abs_le.1 ((Complex.abs_re_le_norm δ).trans hδ)
  rw [hx]
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have h := norm_sq_modelCoord (w, (sideHeight β : ℂ) + δ)
    have hh : ‖(sideHeight β : ℂ) + δ‖ ≤ 29 / 40 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real]
      cases β <;> simp [sideHeight] <;> linarith
    nlinarith [norm_nonneg (modelCoord (w, (sideHeight β : ℂ) + δ)),
      norm_nonneg ((sideHeight β : ℂ) + δ)]
  · show if β then 0 < modelCoord (w, (sideHeight β : ℂ) + δ) 0 else _
    rw [(modelCoord_apply _).1]
    cases β <;> simp [sideHeight] <;> linarith

/-- On the disc the ball is linear. -/
theorem sideMap_flat (z : ℂ) :
    sideMap β l u (flatJoin (z, 0)) =
      modelCoord (sideRadius • spin (sideSign β) z, (sideHeight β : ℂ)) := by
  simp [sideMap, flatSplit_flatJoin, normalStretch]

theorem flatDisc_eq :
    flatDisc = (fun z : ℂ => flatJoin (z, 0)) '' closedBall 0 1 := by
  ext e
  constructor
  · rintro ⟨he, h2, h3⟩
    refine ⟨(flatSplit e).1, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have h := norm_sq_flatSplit e
      nlinarith [norm_nonneg (flatSplit e).1, norm_nonneg e, sq_nonneg ‖(flatSplit e).2‖]
    · have h0 : (flatSplit e).2 = 0 := by rw [flatSplit_apply]; exact Complex.ext h2 h3
      conv_rhs => rw [← flatJoin_flatSplit e, ← Prod.mk.eta (p := flatSplit e), h0]
  · rintro ⟨z, hz, rfl⟩
    have h := norm_sq_flatSplit (flatJoin (z, 0))
    rw [flatSplit_flatJoin, norm_zero] at h
    exact ⟨by nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg (flatJoin (z, 0)),
      norm_nonneg z], by simp [flatJoin], by simp [flatJoin]⟩

/-- A ball meets a set of the heights `±3/8` in its flat disc. -/
theorem sideBall_inter_of_flat {v : ℂ} (hv : v ≠ 0) {S : Set (EuclideanSpace ℝ (Fin 4))}
    (hS : ∀ y ∈ S, (modelInv y).2 = (sideHeight true : ℂ) ∨
      (modelInv y).2 = (sideHeight false : ℂ))
    (hS' : ∀ w : ℂ, ‖w‖ ^ 2 ≤ 3 / 10 → modelCoord (w, (sideHeight β : ℂ)) ∈ S) :
    (sideBall β v hv).image ∩ S = (sideBall β v hv).toFun '' flatDisc := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨e, he, rfl⟩, hy⟩
    have he' := mem_closedBall_zero_iff.1 he
    obtain ⟨w, δ, hx, -, hδ, hflat⟩ := exists_sideBall_coord (β := β) hv he'
    have h := hS _ hy
    rw [hx, modelInv_modelCoord] at h
    have hre := abs_le.1 ((Complex.abs_re_le_norm δ).trans hδ)
    have h0 : δ = 0 := by
      rcases h with h | h <;> have h' := congrArg Complex.re h <;>
        cases β <;> simp [sideHeight] at h' h ⊢ <;> first | exact h | linarith
    refine mem_image_of_mem _ ⟨he', ?_, ?_⟩
    · exact congrArg Complex.re (hflat h0)
    · exact congrArg Complex.im (hflat h0)
  · rintro _ ⟨e, he, rfl⟩
    refine ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 he.1), ?_⟩
    obtain ⟨z, hz, rfl⟩ := flatDisc_eq.le he
    show sideMap β _ _ _ ∈ S
    rw [sideMap_flat]
    refine hS' _ ?_
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sideRadius_sq,
      norm_spin (sideSign_cases β)]
    nlinarith [mem_closedBall_zero_iff.1 hz, norm_nonneg z]

/-- The differential at the rim, along the disc and on the framing of the round unknot. -/
theorem fderiv_sideBall_rim {v : ℂ} (hv : v ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) :
    (∀ a : ℂ, fderiv ℝ (sideBall β v hv).toFun (flatJoin (z, 0)) (flatJoin (a, 0)) =
        modelCoord (sideRadius • spin (sideSign β) a, 0)) ∧
      fderiv ℝ (sideBall β v hv).toFun (flatJoin (z, 0)) (flatJoin (0, 1)) =
        modelCoord (0, v) := by
  set p := flatJoin (z, 0)
  have hp : p ∈ sideDomain (sideExponent v) := by
    simp [p, sideDomain, flatSplit_flatJoin, stretchDen]
  have hd : HasFDerivAt (sideBall β v hv).toFun (fderiv ℝ (sideBall β v hv).toFun p) p :=
    ((contDiffAt_sideMap hp).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ c : ℂ × ℂ, HasDerivAt (fun t : ℝ => p + t • flatJoin c) (flatJoin c) 0 := fun c => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flatJoin c)).const_add p
  refine ⟨fun a => ?_, ?_⟩
  · refine (hd.comp_hasDerivAt_of_eq 0 (hline (a, 0)) (by simp)).unique ?_
    have h : HasDerivAt (fun t : ℝ => modelCoord (sideRadius • spin (sideSign β) (z + t • a),
        (sideHeight β : ℂ))) (modelCoord (sideRadius • spin (sideSign β) a, 0)) 0 := by
      refine modelCoord.hasFDerivAt.comp_hasDerivAt 0
        (((spin (sideSign β)).hasFDerivAt.comp_hasDerivAt 0 ?_).const_smul sideRadius |>.prodMk
          (hasDerivAt_const 0 _))
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have e : p + t • flatJoin (a, 0) = flatJoin (z + t • a, 0) := by
      ext i
      fin_cases i <;> simp [p, flatJoin]
    show sideMap β _ _ (p + t • flatJoin (a, 0)) = _
    rw [e, sideMap_flat]
  · refine (hd.comp_hasDerivAt_of_eq 0 (hline (0, 1)) (by simp)).unique ?_
    set k := 20 / 7 * ‖v‖
    have hk : sideGrowth (sideExponent v) (‖z‖ ^ 2) = k := by
      rw [sideGrowth, hz, rise_eq_one (by norm_num) (by norm_num), mul_one, sideExponent,
        Real.exp_log (mul_pos (by norm_num) (norm_pos_iff.2 hv))]
    have hs : HasDerivAt (fun t : ℝ => normalStretch k (t : ℂ)) (k : ℂ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => k / Real.sqrt (1 + (k ^ 2 - 1) * ‖(t : ℂ)‖ ^ 2)) 0 0 := by
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
        have h : HasDerivAt (fun t : ℝ => 1 + (k ^ 2 - 1) * t ^ 2) 0 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (k ^ 2 - 1)).const_add (1 : ℝ)
        simpa using ((h.sqrt (by norm_num)).fun_inv (by norm_num)).const_mul k
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      exact (h1.fun_smul h2).congr_deriv (by simp)
    have hvec : (7 / 20 : ℝ) • (sideDirection v * spin (sideSign β) (k : ℂ)) = v := by
      have hkr : spin (sideSign β) (k : ℂ) = (k : ℂ) := by
        rw [spin_apply]; apply Complex.ext <;> simp
      rw [hkr, sideDirection, Complex.real_smul, Complex.real_smul]
      have := norm_ne_zero_iff.2 hv
      simp only [k]
      push_cast
      field_simp
      exact div_self (Complex.ofReal_ne_zero.2 this)
    have h : HasDerivAt (fun t : ℝ => modelCoord (sideRadius • spin (sideSign β) z,
        (sideHeight β : ℂ) + (7 / 20 : ℝ) • (sideDirection v * spin (sideSign β)
          (normalStretch k (t : ℂ))))) (modelCoord (0, v)) 0 := by
      refine modelCoord.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 _).prodMk ?_)
      exact ((((spin (sideSign β)).hasFDerivAt.comp_hasDerivAt 0 hs).const_mul
        (sideDirection v)).const_smul (7 / 20 : ℝ)).const_add _ |>.congr_deriv hvec
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have e : p + t • flatJoin (0, 1) = flatJoin (z, (t : ℂ)) := by
      ext i
      fin_cases i <;> simp [p, flatJoin]
    show sideMap β _ _ (p + t • flatJoin (0, 1)) = _
    rw [e, sideMap, flatSplit_flatJoin, hk]

/-- The points of the round unknot in `ℝ⁴`. -/
theorem coe_greatCircle_eq_flatJoin (t : ℝ) :
    ((Knot.SphereTube.greatCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = flatJoin (⟨Real.cos t, Real.sin t⟩, 0) := by
  rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
  simp [flatJoin]

theorem norm_circlePoint (t : ℝ) : ‖(⟨Real.cos t, Real.sin t⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- **The side ball crosses a sheet flat at its rim along the round unknot.** -/
theorem crosses_sideBall {v : ℂ} (hv : v ≠ 0)
    (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (hflat : ∀ y ∈ S.carrier, y ∈ range (sideBall β v hv).sphereMap →
      (modelInv y).2 = (sideHeight β : ℂ))
    (hrim : ∀ w : ℂ, ‖w‖ ^ 2 = 3 / 10 → modelCoord (w, (sideHeight β : ℂ)) ∈ S.carrier)
    (hfr : ∀ w a c : ℂ, ‖w‖ ^ 2 = 3 / 10 → 0 < -sideSign β * (a.re * c.im - a.im * c.re) →
      ((⟨modelCoord (w, (sideHeight β : ℂ)), modelCoord (a, 0)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
        (⟨modelCoord (w, (sideHeight β : ℂ)), modelCoord (c, 0)⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ∈ S.frames)
    (hn : ∀ w : ℂ, ‖w‖ ^ 2 = 3 / 10 →
      (⟨modelCoord (w, (sideHeight β : ℂ)), modelCoord (0, v)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ S.normal) :
    S.Crosses (sideBall β v hv) roundUnknot := by
  set b := sideBall β v hv
  have hr : ∀ {z : ℂ}, ‖z‖ = 1 → ‖sideRadius • spin (sideSign β) z‖ ^ 2 = 3 / 10 := fun hz => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sideRadius_sq,
      norm_spin (sideSign_cases β), hz]
    norm_num
  have hpt : ∀ t : ℝ, b.sphereMap (Knot.SphereTube.greatCircle 0 t) =
      modelCoord (sideRadius • spin (sideSign β) ⟨Real.cos t, Real.sin t⟩,
        (sideHeight β : ℂ)) := fun t => by
    show sideMap β _ _ _ = _
    rw [coe_greatCircle_eq_flatJoin, sideMap_flat]
  have hsm : ∀ w : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      tangentMap (𝓡 3) (𝓡 4) b.sphereMap w = ⟨b.sphereMap w.proj,
        fderiv ℝ b.toFun w.proj (tangentMap (𝓡 3) (𝓡 4)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) w).2⟩ :=
    fun w => by
      rw [show b.sphereMap = b.toFun ∘ Subtype.val from rfl, tangentMap_comp_at w
        (b.mdifferentiableAt_toFun (sphere_subset_closedBall w.proj.2))
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) w.proj)]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) b.toFun _ _ = _
      rw [mfderiv_eq_fderiv]
      rfl
  refine ⟨Subset.antisymm ?_ ?_, ?_, ?_⟩
  · rintro y ⟨hy, p, rfl⟩
    refine mem_image_of_mem _ ?_
    have h := hflat _ hy (mem_range_self p)
    have hp : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere p
    obtain ⟨w, δ, hx, -, -, hflat'⟩ := exists_sideBall_coord (β := β) hv hp.le
    rw [show b.sphereMap p = b.toFun p from rfl, hx, modelInv_modelCoord, add_eq_left] at h
    have hν := hflat' h
    rw [CapDiagram.carrier_roundUnknot]
    set z := (flatSplit (p : EuclideanSpace ℝ (Fin 4))).1
    have hz : ‖z‖ = 1 := by
      have := norm_sq_flatSplit (p : EuclideanSpace ℝ (Fin 4))
      rw [hν, norm_zero, hp] at this
      nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz
    refine ⟨z.arg, Subtype.ext ?_⟩
    rw [coe_greatCircle_eq_flatJoin]
    conv_rhs => rw [← flatJoin_flatSplit (p : EuclideanSpace ℝ (Fin 4)), ← Prod.mk.eta
      (p := flatSplit (p : EuclideanSpace ℝ (Fin 4))), hν]
    have e : (⟨Real.cos z.arg, Real.sin z.arg⟩ : ℂ) = z := by
      rw [Complex.cos_arg hz0, Complex.sin_arg, hz, div_one, div_one, Complex.eta]
    rw [e]
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨?_, mem_range_self p⟩
    rw [CapDiagram.carrier_roundUnknot] at hp
    obtain ⟨t, rfl⟩ := hp
    rw [hpt]
    exact hrim _ (hr (norm_circlePoint t))
  · rintro _ ⟨t, c, hc, rfl⟩
    set z : ℂ := ⟨Real.cos t, Real.sin t⟩ with hz
    refine ⟨flatJoin (z, 0), ?_, ?_⟩
    · rw [coe_greatCircle_eq_flatJoin, real_inner_self_eq_norm_sq]
      have h := norm_sq_flatSplit (flatJoin (z, 0))
      rw [flatSplit_flatJoin, norm_circlePoint, norm_zero] at h
      rw [h]; norm_num
    · have hd := (fderiv_sideBall_rim (β := β) hv (norm_circlePoint t)).1
      have h := hfr _ (sideRadius • spin (sideSign β) z)
        (sideRadius • spin (sideSign β) (c • (⟨-Real.sin t, Real.cos t⟩ : ℂ)))
        (hr (norm_circlePoint t)) (by
          simp only [hz, spin_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
          have := Real.cos_sq_add_sin_sq t
          rcases sideSign_cases β with e | e <;> rw [e] <;>
            nlinarith [mul_pos hc (pow_pos sideRadius_pos 2)])
      convert h using 1
      refine Prod.ext ?_ ?_
      · refine Bundle.TotalSpace.ext (hpt t) (heq_of_eq ?_)
        show mfderiv (𝓡 4) (𝓡 4) b.toFun _ _ = _
        rw [mfderiv_eq_fderiv, coe_greatCircle_eq_flatJoin]
        exact hd z
      · rw [hsm]
        refine Bundle.TotalSpace.ext (hpt t) (heq_of_eq ?_)
        show fderiv ℝ b.toFun _ (mfderiv (𝓡 3) (𝓡 4) _ (Knot.SphereTube.greatCircle 0 t) _) = _
        rw [FlatDisc.mfderiv_coe_greatCircle, coe_greatCircle_eq_flatJoin,
          show FlatDisc.plane (c • !₂[-Real.sin t, Real.cos t]) =
            flatJoin (c • (⟨-Real.sin t, Real.cos t⟩ : ℂ), 0) by
              rw [FlatDisc.plane_apply]; simp [flatJoin]]
        exact hd _
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [hsm, FlatDisc.tangentMap_coe_coreField]
    have h := hn _ (hr (norm_circlePoint t))
    convert h using 1
    refine Bundle.TotalSpace.ext (hpt t) (heq_of_eq ?_)
    show fderiv ℝ b.toFun _ FlatDisc.normalVector = _
    have e : FlatDisc.normalVector = flatJoin (0, 1) := by
      ext i
      fin_cases i <;> simp [FlatDisc.normalVector, flatJoin]
    have hp : ((Knot.SphereTube.tube 0).coreField 1 0 t).proj = Knot.SphereTube.greatCircle 0 t :=
      (Knot.SphereTube.tube 0).proj_coreField 1 0 t
    show fderiv ℝ b.toFun ((Knot.SphereTube.tube 0).coreField 1 0 t).proj FlatDisc.normalVector =
      modelCoord (0, v)
    rw [hp, coe_greatCircle_eq_flatJoin, e]
    exact (fderiv_sideBall_rim (β := β) hv (norm_circlePoint t)).2

end Lasagna.TwistModel


end
