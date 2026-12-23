/-
An open embedding of the solid torus in the flat three-torus that is differentiable but not smooth.
-/
import Canon.Lemmas.InstantonFloer.TorusTube
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# A tube that is differentiable and not smooth

The tube around the coordinate circle is precomposed with the shear
`(s, z) ↦ (s, z + Im s |Im s|)`.  The shear is a differentiable homeomorphism with unipotent
differential, so the new tube is an open embedding whose differential has the determinant of the
old one; but its core is only once differentiable where `Im s` changes sign.

## Main results

* `InstantonFloer.KinkTube.isOpenEmbedding_tube`, `InstantonFloer.KinkTube.det_tube_pos`.
* `InstantonFloer.KinkTube.not_contMDiff_core`: the core is not smooth.
-/

open Set Function Topology
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.KinkTube

/-- The function `r ↦ r |r|`. -/
def signedSquare (r : ℝ) : ℝ := r * |r|

/-- The derivative of `r ↦ r |r|` is `2 |r|`. -/
theorem hasDerivAt_signedSquare (r : ℝ) : HasDerivAt signedSquare (2 * |r|) r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · refine (((hasDerivAt_id r).mul (hasDerivAt_abs_neg h))).congr_deriv ?_
    simp [abs_of_neg h]
    ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Filter.Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 (2 * |(0 : ℝ)|)) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := hx
    simp [slope, signedSquare, hx0]
  · refine (((hasDerivAt_id r).mul (hasDerivAt_abs_pos h))).congr_deriv ?_
    simp [abs_of_pos h]
    ring

/-- The function `r ↦ r |r|` is not twice continuously differentiable at `0`. -/
theorem not_contDiffAt_signedSquare : ¬ ContDiffAt ℝ ∞ signedSquare 0 := by
  intro h
  have h2 : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) signedSquare 0 := h.of_le (by norm_num; exact WithTop.coe_le_coe.2 le_top)
  have h1 : DifferentiableAt ℝ (deriv signedSquare) 0 :=
    (h2.fderiv_right le_rfl).differentiableAt one_ne_zero |>.clm_apply (differentiableAt_const 1)
  rw [show deriv signedSquare = fun r => 2 * |r| from
    funext fun r => (hasDerivAt_signedSquare r).deriv] at h1
  exact not_differentiableAt_abs_zero (by simpa using h1.const_mul (1 / 2))

/-- The height of the shear over the point `s` of the circle. -/
def height (s : Circle) : ℂ := (signedSquare (s : ℂ).im : ℝ)

/-- The height is differentiable. -/
theorem mdifferentiable_height : MDifferentiable (𝓡 1) 𝓘(ℝ, ℂ) height := by
  have h0 : Differentiable ℝ signedSquare := fun r => (hasDerivAt_signedSquare r).differentiableAt
  have h1 : Differentiable ℝ fun z : ℂ => ((signedSquare z.im : ℝ) : ℂ) :=
    Complex.ofRealCLM.differentiable.comp (h0.comp Complex.imCLM.differentiable)
  exact fun s => h1.differentiableAt.mdifferentiableAt.comp s
    ((Manifold.contMDiff_circle_coe s).mdifferentiableAt (n := ∞) (by simp))

/-- The shear of the solid torus. -/
def shear : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (p.1, p.2 + height p.1)
  invFun p := (p.1, p.2 - height p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add (mdifferentiable_height.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub (mdifferentiable_height.continuous.comp continuous_fst))

/-- The sheared tube. -/
def tube (p : Circle × ℂ) : FlatTorus 3 := TorusTube.tube (shear p)

/-- The core of the sheared tube. -/
def core (s : Circle) : FlatTorus 3 := tube (s, 0)

/-- The sheared tube is an open embedding. -/
theorem isOpenEmbedding_tube : IsOpenEmbedding tube :=
  TorusTube.isOpenEmbedding_tube.comp shear.isOpenEmbedding

/-- The sheared tube has positive determinant on the frame made of the counterclockwise vector
of the circle, `1` and `i`. -/
theorem det_tube_pos (p : Circle × ℂ) : 0 < Matrix.det (Matrix.of fun j k : Fin 3 =>
    (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube p)
      (![(Manifold.circleExpVelocity (Complex.arg p.1), (0 : ℂ)), (0, 1), (0, Complex.I)] k) j) := by
  obtain ⟨s, z⟩ := p
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) height s
  have hfst : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 1) (Prod.fst : Circle × ℂ → Circle) (s, z)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ) := hasMFDerivAt_fst (s, z)
  have hsnd : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (Prod.snd : Circle × ℂ → ℂ) (s, z)
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ) := hasMFDerivAt_snd (s, z)
  have hh : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) (fun p : Circle × ℂ => height p.1) (s, z)
      (D.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ)) :=
    HasMFDerivAt.comp (s, z) (g := height) (f := Prod.fst)
      ((mdifferentiable_height s).hasMFDerivAt) hfst
  let A : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) TorusTube.tube (shear (s, z))
  have hS : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) shear (s, z)
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ).prod
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℂ +
          D.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℂ))) :=
    hfst.prodMk (hsnd.add hh)
  have hA : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) TorusTube.tube (shear (s, z)) A :=
    ((TorusTube.contMDiff_tube _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (hA.comp (s, z) hS).mfderiv
  have key : ∀ v w, (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube (s, z)) (v, w) = A (v, w + D v) := fun v w =>
    DFunLike.congr_fun h (v, w)
  set v := Manifold.circleExpVelocity (Complex.arg s)
  have hv : A (v, D v) = A (v, 0) + (D v).re • A (0, 1) + (D v).im • A (0, Complex.I) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    simp
  have hd := TorusTube.det_tube_pos (shear (s, z))
  change 0 < Matrix.det (Matrix.of fun j k : Fin 3 =>
    A (![(v, (0 : ℂ)), (0, 1), (0, Complex.I)] k) j) at hd
  rw [Matrix.det_fin_three] at hd ⊢
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hd ⊢
  rw [key v 0, key 0 1, key 0 Complex.I, map_zero, add_zero, add_zero, zero_add, hv]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination hd

/-- The core of the sheared tube is not smooth. -/
theorem not_contMDiff_core : ¬ ContMDiff (𝓡 1) (𝓡 3) ∞ core := by
  intro h
  set w : ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    TorusTube.axisPoint (Real.arcsin x, (signedSquare x : ℝ)) with hw
  have hσ : ContDiffAt ℝ ∞ Real.arcsin 0 := Real.contDiffAt_arcsin (by norm_num) (by norm_num)
  have hw0 : w 0 = 0 := by
    ext i
    fin_cases i <;> simp [hw, TorusTube.axisPoint, TorusTube.squash, signedSquare]
  have hwc : ContinuousAt w 0 := TorusTube.contDiff_axisPoint.continuous.continuousAt.comp
    (hσ.continuousAt.prodMk (Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_abs)).continuousAt)
  have hc : ∀ᶠ x in 𝓝 (0 : ℝ), core (Circle.exp (Real.arcsin x)) = Manifold.FlatTorus.proj (w x) := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with x hx
    have hs : ((Circle.exp (Real.arcsin x) : Circle) : ℂ).im = x := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hx.1 hx.2]
    show TorusTube.tube (Circle.exp (Real.arcsin x), 0 + height (Circle.exp (Real.arcsin x))) = _
    rw [TorusTube.tube_exp, zero_add, height, hs]
  set q : FlatTorus 3 := Manifold.FlatTorus.proj (w 0)
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun x => Manifold.FlatTorus.proj (w x)) 0 :=
    ((h.contMDiffAt.comp 0 ((contMDiff_circleExp _).comp 0 hσ.contMDiffAt))).congr_of_eventuallyEq
      (hc.mono fun x hx => hx.symm)
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun x => extChartAt (𝓡 3) q (Manifold.FlatTorus.proj (w x))) 0 :=
    (contMDiffAt_extChartAt (I := 𝓡 3) (x := q)).comp 0 h1
  have h3 : ContDiffAt ℝ ∞ (fun x => w x + (extChartAt (𝓡 3) q q - w 0)) 0 :=
    (contMDiffAt_iff_contDiffAt.1 h2).congr_of_eventuallyEq
      ((hwc.eventually (Manifold.FlatTorus.eventually_extChartAt_proj q
        (mem_extChartAt_source q))).mono fun x hx => hx.symm)
  have h4 : ContDiffAt ℝ ∞ (fun x => (TorusTube.squash (signedSquare x : ℝ)).re) 0 := by
    have h5 := (contDiffAt_euclidean.1 (h3.sub contDiffAt_const
      (g := fun _ => extChartAt (𝓡 3) q q - w 0))) 1
    simpa [hw, TorusTube.axisPoint] using h5
  have h0 : (TorusTube.squash (signedSquare 0 : ℝ)).re = 0 := by
    simp [signedSquare, TorusTube.squash]
  let F : ℝ → ℝ := fun u => 4 * u / √(1 - 16 * u ^ 2)
  have hF : ContDiffAt ℝ ∞ F ((TorusTube.squash (signedSquare 0 : ℝ)).re) := by
    rw [h0]
    exact (contDiffAt_const.mul contDiffAt_id).div
      ((contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt (by simp))
      (by simp)
  refine not_contDiffAt_signedSquare ((hF.comp 0 h4).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => ?_))
  set r := signedSquare x
  have hp : 0 < 1 + r ^ 2 := by positivity
  have h6 : (TorusTube.squash (r : ℝ)).re = r / (4 * √(1 + r ^ 2)) := by
    simp [TorusTube.squash, Complex.norm_real]
    field_simp
  have h7 : 1 - 16 * (r / (4 * √(1 + r ^ 2))) ^ 2 = (√(1 + r ^ 2))⁻¹ ^ 2 := by
    have h8 : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt hp.le
    field_simp
    linear_combination 16 * h8
  show r = F ((TorusTube.squash (r : ℝ)).re)
  rw [h6]
  simp only [F, h7, Real.sqrt_sq (inv_nonneg.2 (Real.sqrt_nonneg _))]
  field_simp

end InstantonFloer.KinkTube

end
