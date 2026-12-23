/-
The projective plane as a Riemannian manifold in frames.
-/
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.Cover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Symmetric.TurnTo

/-!
# The projective plane

Over the domain of an affine chart of the complex projective plane a line contains one unit vector
with a positive coordinate.  The unitary maps which carry a basis vector to it make the plane a
symmetric space, with the metric of Fubini and Study.  The basis is ordered for the orientation
which is opposite to the complex one.

## Main definitions

* `FurtherProofs.InstantonKnot.planeBasis`: the basis.
* `FurtherProofs.InstantonKnot.planeCover`: the unitary maps.

## Main results

* `FurtherProofs.InstantonKnot.lift_planeCover_point`: the unit vector of a line.
* `FurtherProofs.InstantonKnot.eq_of_lift_planeCover_eq`: different points have different lines.
-/

open scoped InnerProductSpace Manifold ContDiff
open RCLike Set Manifold Module Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The space whose lines are the points of the plane. -/
private abbrev Three : Type := EuclideanSpace ℂ (Fin 3)

/-- A unit vector and a basis of its orthogonal complement, in the order which is opposite to the
complex orientation. -/
def planeBasis : ProjectiveBasis ℂ (EuclideanSpace ℂ (Fin 3)) 4 where
  point := EuclideanSpace.single 0 1
  vec := ![EuclideanSpace.single 1 1, EuclideanSpace.single 1 Complex.I,
    EuclideanSpace.single 2 Complex.I, EuclideanSpace.single 2 1]
  norm_point := by simp
  inner_point_vec i := by
    fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  re_inner_vec i j := by
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]
  eq_sum {w} hw := by
    have h0 : w 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hw
    ext i
    fin_cases i
    · simp [h0, Fin.sum_univ_four]
    · apply Complex.ext <;> simp [Fin.sum_univ_four, EuclideanSpace.inner_single_left]
    · apply Complex.ext <;> simp [Fin.sum_univ_four, EuclideanSpace.inner_single_left]

/-- Complex maps do not reverse the orientation. -/
theorem det_nonneg_of_complex (f : Three →ₗ[ℂ] Three) : 0 ≤ Matrix.det (Matrix.of fun i j =>
    re ⟪planeBasis.vec j, f (planeBasis.vec i)⟫_ℂ) := by
  set a := f (EuclideanSpace.single 1 1) with ha
  set b := f (EuclideanSpace.single 2 1) with hb
  have h1 : f (EuclideanSpace.single 1 Complex.I) = Complex.I • a := by
    rw [ha, ← map_smul]
    congr 1
    ext i
    simp
  have h2 : f (EuclideanSpace.single 2 Complex.I) = Complex.I • b := by
    rw [hb, ← map_smul]
    congr 1
    ext i
    simp
  have h3 : (Matrix.of fun i j => re ⟪planeBasis.vec j, f (planeBasis.vec i)⟫_ℂ) =
      !![(a 1).re, (a 1).im, (a 2).im, (a 2).re; -(a 1).im, (a 1).re, (a 2).re, -(a 2).im;
        -(b 1).im, (b 1).re, (b 2).re, -(b 2).im; (b 1).re, (b 1).im, (b 2).im, (b 2).re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeBasis, EuclideanSpace.inner_single_left, ← ha, ← hb, h1, h2]
  have h4 : Matrix.det (Matrix.of fun i j => re ⟪planeBasis.vec j, f (planeBasis.vec i)⟫_ℂ) =
      (a 1 * b 2 - a 2 * b 1).re ^ 2 + (a 1 * b 2 - a 2 * b 1).im ^ 2 := by
    rw [h3]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [h4]
  positivity

/-- The vector of a line whose coordinate `i` is one. -/
private def affineVec (i : Fin 3) (p : ProjectivePlane) : Three :=
  WithLp.toLp 2 (ProjectivePlane.vec i (toR4.symm (ProjectivePlane.chartFun i p)))

private theorem affineVec_self (i : Fin 3) (p : ProjectivePlane) : affineVec i p i = 1 :=
  ProjectivePlane.vec_self i _

private theorem affineVec_ne_zero (i : Fin 3) (p : ProjectivePlane) : affineVec i p ≠ 0 := fun h =>
  one_ne_zero ((affineVec_self i p).symm.trans (congrArg (fun v : Three => v i) h))

/-- The vectors of a line are proportional. -/
private theorem exists_smul_affineVec {i j : Fin 3} {p : ProjectivePlane}
    (hi : p ∈ ProjectivePlane.affine i) (hj : p ∈ ProjectivePlane.affine j) :
    ∃ c : ℂ, affineVec i p = c • affineVec j p := by
  obtain ⟨c, hc⟩ := ProjectivePlane.mk_eq_mk_iff.1
    ((ProjectivePlane.chartInv_chartFun hi).trans (ProjectivePlane.chartInv_chartFun hj).symm)
  exact ⟨c, PiLp.ext fun k => (congrFun hc k).symm⟩

private theorem contDiff_vec (i : Fin 3) : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) =>
    (WithLp.toLp 2 (ProjectivePlane.vec i (toR4.symm x)) : Three) := by
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => ProjectivePlane.vec i (toR4.symm x) :=
    contDiff_pi.2 fun k => ((ProjectivePlane.contDiff_vec i k).restrict_scalars ℝ).comp
      toR4.symm.contDiff
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℂ).symm.contDiff.comp h1

private theorem contMDiffAt_affineVec {i : Fin 3} {p : ProjectivePlane}
    (hp : p ∈ ProjectivePlane.affine i) : ContMDiffAt (𝓡 4) 𝓘(ℝ, Three) ∞ (affineVec i) p :=
  (contDiff_vec i).contMDiff.contMDiffAt.comp p (ProjectivePlane.contMDiffAt_chartFun hp)

/-- The unit vector of a line with positive coordinate `i`. -/
private def unitVec (i : Fin 3) (p : ProjectivePlane) : Three := ‖affineVec i p‖⁻¹ • affineVec i p

private theorem norm_unitVec (i : Fin 3) (p : ProjectivePlane) : ‖unitVec i p‖ = 1 := by
  rw [unitVec, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (affineVec_ne_zero i p))]

private theorem unitVec_self (i : Fin 3) (p : ProjectivePlane) :
    unitVec i p i = (‖affineVec i p‖⁻¹ : ℝ) := by
  rw [unitVec, PiLp.smul_apply, affineVec_self]
  simp

private theorem unitVec_self_ne_zero (i : Fin 3) (p : ProjectivePlane) : unitVec i p i ≠ 0 := by
  rw [unitVec_self]
  exact Complex.ofReal_ne_zero.2 (inv_ne_zero (norm_ne_zero_iff.2 (affineVec_ne_zero i p)))

private theorem unitVec_eq (i : Fin 3) (p : ProjectivePlane) :
    unitVec i p = unitVec i p i • affineVec i p := by
  rw [unitVec_self]
  ext k
  simp [unitVec]

private theorem contMDiffAt_unitVec {i : Fin 3} {p : ProjectivePlane}
    (hp : p ∈ ProjectivePlane.affine i) : ContMDiffAt (𝓡 4) 𝓘(ℝ, Three) ∞ (unitVec i) p := by
  have h1 : ContDiffAt ℝ ∞ (fun w : Three => ‖w‖⁻¹ • w) (affineVec i p) := by
    have h2 := contDiffAt_norm ℂ (n := ∞) (affineVec_ne_zero i p)
    exact (h2.inv (norm_ne_zero_iff.2 (affineVec_ne_zero i p))).smul contDiffAt_id
  exact h1.comp_contMDiffAt (contMDiffAt_affineVec hp)

/-- A unitary map which carries the first basis vector to another one. -/
private def toAxis (i : Fin 3) : Three ≃ₗᵢ[ℂ] Three :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap 0 i)

private theorem toAxis_point (i : Fin 3) :
    toAxis i planeBasis.point = EuclideanSpace.single i 1 := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [toAxis, planeBasis]

private theorem single_add_unitVec_ne_zero (i : Fin 3) (p : ProjectivePlane) :
    EuclideanSpace.single i 1 + unitVec i p ≠ 0 := fun h => by
  have h1 := congrArg (fun v : Three => (v i).re) h
  simp only [PiLp.add_apply, unitVec_self] at h1
  simp at h1
  have h2 := norm_nonneg (affineVec i p)
  have h3 := inv_nonneg.2 h2
  linarith

/-- The unitary map which carries the first basis vector to the unit vector of a line. -/
private def planeLift (i : Fin 3) (p : ProjectivePlane) : Three ≃ₗᵢ[ℂ] Three :=
  (toAxis i).trans (turnTo ℂ (EuclideanSpace.single i 1) (unitVec i p))

private theorem planeLift_point (i : Fin 3) (p : ProjectivePlane) :
    planeLift i p planeBasis.point = unitVec i p := by
  rw [planeLift, LinearIsometryEquiv.trans_apply, toAxis_point]
  refine turnTo_apply_self (by simp) (norm_unitVec i p) ?_ (single_add_unitVec_ne_zero i p)
  rw [EuclideanSpace.inner_single_left, unitVec_self]
  simp

/-- The affine vectors are an immersion. -/
private theorem eq_zero_of_affineVec {i : Fin 3} {x : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine i) {v : TangentSpace (𝓡 4) x}
    (h : mfderiv (𝓡 4) 𝓘(ℝ, Three) (affineVec i) x v = 0) : v = 0 := by
  let L : Three → ProjectivePlane := fun w =>
    ProjectivePlane.chartInv i (toR4 (w (i.succAbove 0), w (i.succAbove 1)))
  have hL : ContMDiff 𝓘(ℝ, Three) (𝓡 4) ∞ L := by
    have h1 : ContDiff ℝ ∞ fun w : Three => toR4 (w (i.succAbove 0), w (i.succAbove 1)) := by
      fun_prop
    exact (ProjectivePlane.contMDiff_chartInv i).comp h1.contMDiff
  have h1 : L ∘ affineVec i =ᶠ[nhds x] id := by
    filter_upwards [(ProjectivePlane.isOpen_affine i).mem_nhds hx] with y hy
    have h2 (k : Fin 2) : affineVec i y (i.succAbove k) =
        ![(toR4.symm (ProjectivePlane.chartFun i y)).1,
          (toR4.symm (ProjectivePlane.chartFun i y)).2] k :=
      ProjectivePlane.vec_succAbove i _ k
    have h3 : L (affineVec i y) = ProjectivePlane.chartInv i (ProjectivePlane.chartFun i y) := by
      simp only [L, h2]
      exact congrArg _ (toR4.apply_symm_apply _)
    exact h3.trans (ProjectivePlane.chartInv_chartFun hy)
  have h2 := mfderiv_comp x ((hL (affineVec i x)).mdifferentiableAt (by simp))
    ((contMDiffAt_affineVec hx).mdifferentiableAt (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  have h3 := congrArg (fun f => f v) h2
  exact h3.trans ((congrArg (mfderiv 𝓘(ℝ, Three) (𝓡 4) L (affineVec i x)) h).trans (map_zero _))

private theorem eq_zero_of_unitVec {i : Fin 3} {x : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine i) {v : TangentSpace (𝓡 4) x} {c : ℂ}
    (h : mfderiv (𝓡 4) 𝓘(ℝ, Three) (unitVec i) x v = c • unitVec i x) : v = 0 := by
  have hu := (contMDiffAt_unitVec hx).mdifferentiableAt (n := ∞) (by simp)
  have ha := (contMDiffAt_affineVec hx).mdifferentiableAt (n := ∞) (by simp)
  let e : Unit → (y : ProjectivePlane) → TangentSpace (𝓡 4) y := fun _ _ => v
  let P : Three →L[ℝ] ℂ := (EuclideanSpace.proj i : Three →L[ℂ] ℂ).restrictScalars ℝ
  have hP := P.contMDiff.mdifferentiable (n := ∞) (by simp) (unitVec i x)
  have h1 := frameDeriv_fun_bilin e () (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Three →L[ℝ] Three)
    (hP.comp x hu) ha
  have h2 : frameDeriv e () (P ∘ unitVec i) x = c * unitVec i x i :=
    (frameDeriv_clm_apply e () P hu).trans (congrArg P h)
  have h3 : (fun y => (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Three →L[ℝ] Three)
      ((P ∘ unitVec i) y) (affineVec i y)) = unitVec i := funext fun y => (unitVec_eq i y).symm
  rw [h3, h2] at h1
  have h4 : frameDeriv e () (unitVec i) x = c • unitVec i x := h
  have h5 : c • unitVec i x = (c * unitVec i x i) • affineVec i x := by
    rw [mul_smul, ← unitVec_eq]
  have h6 : unitVec i x i • frameDeriv e () (affineVec i) x = 0 :=
    left_eq_add.1 (h5.symm.trans (h4.symm.trans h1))
  have h7 : frameDeriv e () (affineVec i) x = 0 :=
    (smul_eq_zero_iff_right (unitVec_self_ne_zero i x)).1 h6
  exact eq_zero_of_affineVec hx h7

/-- **The projective plane** as a symmetric space. -/
def planeCover : ProjectiveCover planeBasis (𝓡 4) ProjectivePlane where
  Index := Fin 3
  countable_index := inferInstance
  source := ProjectivePlane.affine
  isOpen_source := ProjectivePlane.isOpen_affine
  exists_mem_source := ProjectivePlane.exists_mem_affine
  lift := planeLift
  contMDiffOn_lift i w p hp := by
    have h1 := contMDiffAt_turnTo (𝕜 := ℂ) (contMDiffAt_unitVec hp)
      (single_add_unitVec_ne_zero i p)
    exact (h1 (toAxis i w)).contMDiffWithinAt
  eq_zero {i x} hx {v c} h := by
    rw [planeLift_point, funext (planeLift_point i)] at h
    exact eq_zero_of_unitVec hx h
  exists_smul {i j x} hi hj := by
    obtain ⟨c, hc⟩ := exists_smul_affineVec hi hj
    have h1 : unitVec j x j ≠ 0 := unitVec_self_ne_zero j x
    refine ⟨unitVec i x i * c * (unitVec j x j)⁻¹, ?_⟩
    rw [planeLift_point, planeLift_point]
    calc unitVec i x = unitVec i x i • c • affineVec j x := by rw [← hc, ← unitVec_eq]
      _ = (unitVec i x i * c * (unitVec j x j)⁻¹) • unitVec j x j • affineVec j x := by
        rw [smul_smul, smul_smul, inv_mul_cancel_right₀ h1]
      _ = _ := by rw [← unitVec_eq]
  det_nonneg {i j x} _ _ {c} _ := det_nonneg_of_complex
    ((starRingEnd ℂ) c • ((planeLift i x).trans (planeLift j x).symm).toLinearEquiv.toLinearMap)

/-- The line of a point contains a unit vector with a positive coordinate. -/
theorem exists_norm_eq_one {i : Fin 3} {x : ProjectivePlane} (hx : x ∈ ProjectivePlane.affine i) :
    ∃ (v : Fin 3 → ℂ) (hv : v ≠ 0), ProjectivePlane.mk ⟨v, hv⟩ = x ∧
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧ v i = r := by
  have hv : (unitVec i x : Fin 3 → ℂ) ≠ 0 := fun h => unitVec_self_ne_zero i x (congrFun h i)
  refine ⟨unitVec i x, hv, ?_, norm_unitVec i x, ‖affineVec i x‖⁻¹,
    inv_pos.2 (norm_pos_iff.2 (affineVec_ne_zero i x)), unitVec_self i x⟩
  refine Eq.trans ?_ (ProjectivePlane.chartInv_chartFun hx)
  exact ProjectivePlane.mk_eq_mk_iff.2
    ⟨unitVec i x i, (congrArg (fun u : Three => (u : Fin 3 → ℂ)) (unitVec_eq i x)).symm⟩

/-- The lift of a point is the unit vector of its line with a positive coordinate. -/
theorem lift_planeCover_point {i : Fin 3} {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (h1 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ = 1) {r : ℝ} (hr : 0 < r) (hi : v i = r) :
    planeCover.lift i (ProjectivePlane.mk ⟨v, hv⟩) planeBasis.point = WithLp.toLp 2 v := by
  set p := ProjectivePlane.mk ⟨v, hv⟩
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hp : p ∈ ProjectivePlane.affine i := ProjectivePlane.mk_mem_affine.2 (hi.trans_ne hr')
  obtain ⟨a, ha⟩ := ProjectivePlane.mk_eq_mk_iff.1 (ProjectivePlane.chartInv_chartFun hp)
  have h2 : affineVec i p = a • WithLp.toLp 2 v := PiLp.ext fun k => (congrFun ha k).symm
  have h3 : a = (r : ℂ)⁻¹ := by
    have h : a * v i = 1 := (congrArg (fun u : Three => u i) h2).symm.trans (affineVec_self i p)
    rw [hi] at h
    exact eq_inv_of_mul_eq_one_left h
  refine (planeLift_point i p).trans ?_
  rw [unitVec, h2, h3, norm_smul, h1, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
    mul_one, inv_inv, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  simp [hr']

/-- The lines of different points are different. -/
theorem eq_of_lift_planeCover_eq {i j : Fin 3} {x y : ProjectivePlane}
    (hx : x ∈ ProjectivePlane.affine i) (hy : y ∈ ProjectivePlane.affine j) {c : ℂ}
    (h : planeCover.lift i x planeBasis.point = c • planeCover.lift j y planeBasis.point) :
    x = y := by
  have h1 : unitVec i x = c • unitVec j y :=
    (planeLift_point i x).symm.trans (h.trans (congrArg (c • ·) (planeLift_point j y)))
  rw [unitVec_eq i x, unitVec_eq j y, smul_smul] at h1
  have h2 : (unitVec i x i)⁻¹ • (c * unitVec j y j) • affineVec j y = affineVec i x := by
    rw [← h1, inv_smul_smul₀ (unitVec_self_ne_zero i x)]
  refine (ProjectivePlane.chartInv_chartFun hx).symm.trans
    (Eq.trans ?_ (ProjectivePlane.chartInv_chartFun hy))
  exact ProjectivePlane.mk_eq_mk_iff.2 ⟨(unitVec i x i)⁻¹ * (c * unitVec j y j),
    funext fun k => congrArg (fun v : Three => v k) ((mul_smul _ _ _).trans h2)⟩

end FurtherProofs.InstantonKnot
