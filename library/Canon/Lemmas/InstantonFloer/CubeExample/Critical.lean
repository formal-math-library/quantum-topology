/-
The critical point of the time on the surfaces of the example.
-/
import Canon.Lemmas.Analysis.LevelCurve
import Canon.Lemmas.InstantonFloer.CubeExample.Regular
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle

/-!
# The critical point of the time

On the surface from the link `j` to the link `j - 1` the time has one critical point, the centre
at the time `1/2`, a saddle: off the centre the equations are regular in the space directions.

## Main definitions and results

* `InstantonFloer.CubeExample.saddleParam`: parameters at the centre.
* `InstantonFloer.CubeExample.exists_curve_exampleSurface`: elsewhere a curve moves in time.
-/

open Set Filter Topology Metric WithLp
open scoped ContDiff Manifold

noncomputable section

namespace InstantonFloer.CubeExample

/-- Through every point of the completed surface other than the centre a curve in the surface
moves in time. -/
theorem exists_curve_exampleSurface (j : ZMod 3) {x : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ exampleSurface j) (hne : x ≠ (1 / 2, 0)) :
    ∃ γ : ℝ → ℝ × EuclideanSpace ℝ (Fin 3), ∃ w, γ 0 = x ∧ HasDerivAt γ w 0 ∧ w.1 ≠ 0 ∧
      ∀ᶠ r in 𝓝 0, γ r ∈ exampleSurface j := by
  rcases lt_or_ge (‖x.2‖ ^ 2) (8 / 7) with h | h
  · have he := (mem_exampleSurface_iff_inner j h).1 hx
    have h0 : x.2 ≠ 0 := fun h0 => hne (by
      refine Prod.ext (saddleTime_eq_zero ?_) h0
      have hl := (saddleEquation_eq_zero.1 he).2
      simp [levelEquation, radSq, h0, bend_of_ge (show (1 / 2 : ℝ) ≤ 2 by norm_num)] at hl
      exact hl)
    obtain ⟨v, hv⟩ := surjective_fderiv_turnEquation_space j he h0
      (fderiv ℝ (turnEquation j) x (1, 0))
    obtain ⟨γ, hγ0, hγ, hev⟩ := (contDiff_turnEquation j).contDiffAt.exists_curve_of_fderiv_eq_zero
      (w := (1, -v)) (by simp) (surjective_fderiv_turnEquation j he) (by
        rw [show ((1 : ℝ), -v) = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) - ((0 : ℝ), v) by simp,
          map_sub, hv, sub_self])
    refine ⟨γ, (1, -v), hγ0, hγ, one_ne_zero, ?_⟩
    have hU : ∀ᶠ r in 𝓝 0, ‖(γ r).2‖ ^ 2 < 8 / 7 :=
      (hγ.continuousAt.snd.norm.pow 2).eventually_lt continuousAt_const
        (show ‖(γ 0).2‖ ^ 2 < 8 / 7 by rw [hγ0]; exact h)
    filter_upwards [hev, hU] with r h1 h2
    exact (mem_exampleSurface_iff_inner j h2).2 (h1.trans he)
  · have h7 : 7 / 8 < ‖x.2‖ ^ 2 := by linarith
    refine ⟨fun r => (x.1 + r, x.2), ((1 : ℝ), 0), by simp,
      ((hasDerivAt_id (0 : ℝ)).const_add x.1).prodMk (hasDerivAt_const _ _), one_ne_zero,
      .of_forall fun r => ?_⟩
    rw [mem_exampleSurface_iff_outer j (x := (x.1 + r, x.2)) h7]
    exact (mem_exampleSurface_iff_outer j h7).1 hx

/-- The scale of the parameters at the centre. -/
def saddleScale (q : ℝ × ℝ) : ℝ := 2 / √(1 + 2 * (q.1 ^ 2 + q.2 ^ 2))

/-- The parameters of the surface at the centre, in which the time is a saddle. -/
def saddleParam (j : ZMod 3) (q : ℝ × ℝ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 + q.1 ^ 2 - q.2 ^ 2, Knot.saddleTurn j ((√3)⁻¹ •
    !₂[saddleScale q * q.2, saddleScale q * q.2 * (saddleScale q * q.1), saddleScale q * q.1]))

/-- The square of the scale. -/
theorem sq_saddleScale (q : ℝ × ℝ) :
    saddleScale q ^ 2 * (1 + 2 * (q.1 ^ 2 + q.2 ^ 2)) = 4 := by
  rw [saddleScale, div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  norm_num

/-- The scale is smooth. -/
theorem contDiff_saddleScale : ContDiff ℝ ∞ saddleScale :=
  contDiff_const.div ((contDiff_const.add (contDiff_const.mul
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))).sqrt fun q => by positivity)
    fun q => by positivity

/-- The parameters at the centre lie in the surface of the edge. -/
theorem saddleParam_mem (j : ZMod 3) {q : ℝ × ℝ} (hq : q.1 ^ 2 + q.2 ^ 2 < 1 / 8) :
    (saddleParam j q).1 ∈ Icc (0 : ℝ) 1 ∧ saddleParam j q ∈ exampleSurface j := by
  set σ := saddleScale q
  set p := (√3)⁻¹ • (!₂[σ * q.2, σ * q.2 * (σ * q.1), σ * q.1] : EuclideanSpace ℝ (Fin 3)) with hp
  have h3 : √3 • p = !₂[σ * q.2, σ * q.2 * (σ * q.1), σ * q.1] := by
    rw [hp, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hσ := sq_saddleScale q
  have hs : radSq (√3 • p) = σ ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by
    rw [h3]
    simp [radSq]
    ring
  have hs1 : σ ^ 2 * (q.1 ^ 2 + q.2 ^ 2) ≤ 1 / 2 := by
    nlinarith [sq_nonneg σ, mul_nonneg (sq_nonneg σ) (add_nonneg (sq_nonneg q.1) (sq_nonneg q.2))]
  refine ⟨⟨by simp [saddleParam]; nlinarith, by simp [saddleParam]; nlinarith⟩, Or.inl ⟨?_, ?_⟩⟩
  · show ‖Knot.saddleTurn j p‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    have h := norm_sq_eq_radSq (√3 • p)
    rw [hs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), h3] at h
    simp at h
    nlinarith [norm_nonneg p, sq_nonneg (σ * q.2 - σ * q.1), sq_nonneg (σ * q.2 + σ * q.1)]
  · show turnEquation j (1 / 2 + q.1 ^ 2 - q.2 ^ 2, Knot.saddleTurn j p) = 0
    rw [turnEquation, LinearIsometryEquiv.symm_apply_apply, ballEquation, saddleEquation_eq_zero,
      planeEquation, levelEquation, hs, shear_of_le (by linarith), bend_of_ge (by linarith),
      saddleTime_of_sq_le (by nlinarith), h3]
    constructor
    · simp
    · simp
      linear_combination (q.1 ^ 2 - q.2 ^ 2) * hσ

/-- The parameters at the centre are smooth. -/
theorem contDiff_saddleParam (j : ZMod 3) : ContDiff ℝ ∞ (saddleParam j) := by
  have ha := contDiff_saddleScale.mul (contDiff_snd (E := ℝ) (F := ℝ))
  have hb := contDiff_saddleScale.mul (contDiff_fst (E := ℝ) (F := ℝ))
  refine ((contDiff_const.add (contDiff_fst.pow 2)).sub (contDiff_snd.pow 2)).prodMk
    ((Knot.saddleTurn j).toContinuousLinearEquiv.contDiff.comp (ContDiff.const_smul _
      (contDiff_euclidean.2 fun k => ?_)))
  fin_cases k
  · simpa using ha
  · simpa using ha.mul hb
  · simpa using hb

/-- The differential of the parameters at the centre is injective. -/
theorem injective_mfderiv_saddleParam (j : ZMod 3) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (saddleParam j) 0) := by
  have hd := (contDiff_saddleParam j).differentiable (by simp) 0
  rw [show saddleParam j = fun q => ((saddleParam j q).1, (saddleParam j q).2) from rfl,
    mfderiv_prodMk hd.fst.mdifferentiableAt hd.snd.mdifferentiableAt, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv]
  show Function.Injective ((fderiv ℝ (fun q => (saddleParam j q).1) 0).prod
    (fderiv ℝ (fun q => (saddleParam j q).2) 0))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((Knot.saddleTurn j).symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with hR
  have hσ : HasFDerivAt saddleScale (fderiv ℝ saddleScale 0) 0 :=
    (contDiff_saddleScale.differentiable (by simp) 0).hasFDerivAt
  have h0 : saddleScale 0 = 2 := by simp [saddleScale]
  -- the two coordinates off the middle one
  have key : ∀ (k : Fin 3) (π : ℝ × ℝ →L[ℝ] ℝ), (∀ q : ℝ × ℝ,
      (R (saddleParam j q).2) k = (√3)⁻¹ * (saddleScale q * π q)) → π v = 0 := by
    intro k π hk
    have h1 := ((EuclideanSpace.proj k).comp R).hasFDerivAt.comp (0 : ℝ × ℝ) hd.snd.hasFDerivAt
    have h2 : HasFDerivAt (fun q => (√3)⁻¹ * (saddleScale q * π q)) _ (0 : ℝ × ℝ) :=
      (hσ.mul π.hasFDerivAt).const_mul _
    have e := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A v)
      (h1.unique (h2.congr_of_eventuallyEq (.of_forall hk)))
    have hv2 : fderiv ℝ (fun q => (saddleParam j q).2) 0 v = 0 := congrArg Prod.snd hv
    simp [hv2, h0, map_zero] at e
    exact e
  refine Prod.ext (key 2 (ContinuousLinearMap.fst ℝ ℝ ℝ) fun q => ?_)
    (key 0 (ContinuousLinearMap.snd ℝ ℝ ℝ) fun q => ?_) <;>
  simp [R, saddleParam]

end InstantonFloer.CubeExample
