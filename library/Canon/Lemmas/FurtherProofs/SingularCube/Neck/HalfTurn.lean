/-
A half turn of a ball in the product of the circle with the 2-sphere.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A half turn of a ball

A diffeomorphism of the product of the circle with the 2-sphere moves a ball to the opposite side
of the circle and of the sphere, and moves neither the fibres over the poles nor half of a meridian.
It is composed of a shear along the circle and a shear along the sphere.

## Main definition

* `FurtherProofs.SingularCube.poleArc`: half of a meridian of the sphere, over one point.

## Main result

* `FurtherProofs.SingularCube.exists_halfTurn`
-/

open Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Half of a meridian of the sphere, over one point of the circle. -/
def poleArc : Set (Circle × S2) := {u | u.1 = 1 ∧ 0 ≤ u.2.1 1 ∧ u.2.1 2 = 0}

private theorem norm_sq_eq (n : EuclideanSpace ℝ (Fin 3)) :
    ‖n‖ ^ 2 = n 0 ^ 2 + ‖(⟨n 1, n 2⟩ : ℂ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- The sphere turned about its first axis. -/
private def turnAxis (w : Circle) (n : S2) : S2 :=
  ⟨!₂[n.1 0, ((w : ℂ) * ⟨n.1 1, n.1 2⟩).re, ((w : ℂ) * ⟨n.1 1, n.1 2⟩).im], by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      norm_sq_eq]
    have h := norm_sq_eq n.1
    rw [norm_eq_of_mem_sphere, one_pow] at h
    change n.1 0 ^ 2 + ‖(w : ℂ) * ⟨n.1 1, n.1 2⟩‖ ^ 2 = 1
    rw [norm_mul, Circle.norm_coe, one_mul, ← h]⟩

private theorem contMDiff_turnAxis :
    ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 2) ∞ fun u : Circle × S2 => turnAxis u.1 u.2 := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  refine ContMDiff.codRestrict_sphere (n := 2) (f := fun u : Circle × S2 => (turnAxis u.1 u.2).1) ?_
    fun u => (turnAxis u.1 u.2).2
  have h1 : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => (n 1, n 2) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) => q.1 * ⟨q.2 1, q.2 2⟩ :=
    contDiff_fst.mul ((Complex.equivRealProdCLM.symm.contDiff.comp h1).comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) =>
      !₂[q.2 0, (q.1 * ⟨q.2 1, q.2 2⟩).re, (q.1 * ⟨q.2 1, q.2 2⟩).im] := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (by fun_prop : ContDiff ℝ ∞ fun q : ℂ × EuclideanSpace ℝ (Fin 3) => q.2 0)
    · exact Complex.reCLM.contDiff.comp h2
    · exact Complex.imCLM.contDiff.comp h2
  exact h3.contMDiff.comp ((Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space
    (contMDiff_coe_sphere.comp contMDiff_snd))

private theorem turnAxis_mul (w w' : Circle) (n : S2) :
    turnAxis w (turnAxis w' n) = turnAxis (w * w') n := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · rfl
  · exact congrArg Complex.re (mul_assoc (w : ℂ) w' _).symm
  · exact congrArg Complex.im (mul_assoc (w : ℂ) w' _).symm

private theorem turnAxis_one (n : S2) : turnAxis 1 n = n := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [turnAxis]

/-- A shear along the circle. -/
private def circleShear (a : S2 → Circle) (ha : ContMDiff (𝓡 2) (𝓡 1) ∞ a) :
    (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2) where
  toFun u := (a u.2 * u.1, u.2)
  invFun u := ((a u.2)⁻¹ * u.1, u.2)
  left_inv u := by simp
  right_inv u := by simp
  contMDiff_toFun := ((ha.comp contMDiff_snd).mul contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := ((ha.comp contMDiff_snd).inv.mul contMDiff_fst).prodMk contMDiff_snd

/-- A shear along the sphere. -/
private def sphereShear (a : Circle → ℝ → Circle)
    (ha : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 1) ∞ fun u : Circle × S2 => a u.1 (u.2.1 0)) :
    (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2) where
  toFun u := (u.1, turnAxis (a u.1 (u.2.1 0)) u.2)
  invFun u := (u.1, turnAxis (a u.1 (u.2.1 0))⁻¹ u.2)
  left_inv u := Prod.ext rfl ((turnAxis_mul _ _ _).trans
    ((congrArg (turnAxis · u.2) (inv_mul_cancel _)).trans (turnAxis_one _)))
  right_inv u := Prod.ext rfl ((turnAxis_mul _ _ _).trans
    ((congrArg (turnAxis · u.2) (mul_inv_cancel _)).trans (turnAxis_one _)))
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_turnAxis.comp (ha.prodMk contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_turnAxis.comp (ha.inv.prodMk contMDiff_snd))

/-- The angle of the shears: a half turn if `s` is close to `-1` and `t` to zero. -/
private def shearAngle (s t : ℝ) : Circle :=
  Circle.exp (Real.pi * (Real.smoothTransition (-2 * s) * Real.smoothTransition (2 - 8 * t ^ 2)))

private theorem contMDiff_shearAngle :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun q : ℝ × ℝ => shearAngle q.1 q.2 :=
  contMDiff_circleExp.comp (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub
        (contDiff_const.mul (contDiff_snd.pow 2)))))).contMDiff

private theorem shearAngle_eq_one {s t : ℝ} (h : 0 ≤ s ∨ 1 / 2 ≤ |t|) : shearAngle s t = 1 := by
  rw [shearAngle]
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero, Circle.exp_zero]
  · have h1 := (sq_le_sq₀ (by norm_num) (abs_nonneg _)).2 h
    rw [sq_abs] at h1
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * t ^ 2) (by linarith), mul_zero, mul_zero,
      Circle.exp_zero]

private theorem coe_shearAngle {s t : ℝ} (hs : s ≤ -9 / 10) (ht : |t| ≤ 1 / 4) :
    (shearAngle s t : ℂ) = -1 := by
  have h1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 ht
  rw [sq_abs] at h1
  rw [shearAngle, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one, mul_one, Circle.coe_exp,
    Complex.exp_pi_mul_I]

/-- **A half turn of a ball** in the product of the circle with the 2-sphere.  It moves neither the
fibres over the poles nor the half of a meridian. -/
theorem exists_halfTurn :
    ∃ Θ : (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2),
      (∀ u, 1 / 2 ≤ |u.2.1 0| ∨ u ∈ poleArc → Θ u = u) ∧
      ∀ u : Circle × S2, |u.2.1 0| ≤ 1 / 4 → 9 / 10 ≤ (u.1 : ℂ).re → u.2.1 1 ≤ -9 / 10 →
        ((Θ u).1 : ℂ) = -u.1 ∧ (Θ u).2.1 = !₂[u.2.1 0, -u.2.1 1, -u.2.1 2] := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have h1 (i : Fin 3) : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun n : S2 => n.1 i :=
    (by fun_prop : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => n i).contMDiff.comp
      contMDiff_coe_sphere
  have h2 : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun v : Circle => (v : ℂ).re :=
    Complex.reCLM.contDiff.contMDiff.comp Manifold.contMDiff_circle_coe
  have h3 := contMDiff_shearAngle.comp ((h1 1).prodMk_space (h1 0))
  have h4 := contMDiff_shearAngle.comp ((h2.comp contMDiff_fst).prodMk_space
    ((h1 0).comp (contMDiff_snd (I := 𝓡 1) (M := Circle))))
  let Θ₁ := circleShear (fun n => shearAngle (n.1 1) (n.1 0)) h3
  let Θ₂ := sphereShear (fun v t => shearAngle (v : ℂ).re t) h4
  refine ⟨Θ₁.trans Θ₂, fun u hu => ?_, fun u hu h5 h6 => ?_⟩
  · have h5 : Θ₁ u = u := by
      have h : shearAngle (u.2.1 1) (u.2.1 0) = 1 :=
        shearAngle_eq_one (hu.symm.imp (fun h => h.2.1) id)
      change (shearAngle (u.2.1 1) (u.2.1 0) * u.1, u.2) = u
      rw [h, one_mul]
    have h6 : shearAngle (u.1 : ℂ).re (u.2.1 0) = 1 :=
      shearAngle_eq_one (hu.symm.imp (fun h => by simp [h.1]) id)
    change Θ₂ (Θ₁ u) = u
    rw [h5]
    change (u.1, turnAxis (shearAngle (u.1 : ℂ).re (u.2.1 0)) u.2) = u
    rw [h6, turnAxis_one]
  · have h7 : ((shearAngle (u.2.1 1) (u.2.1 0) * u.1 : Circle) : ℂ) = -u.1 := by
      rw [Circle.coe_mul, coe_shearAngle h6 hu, neg_one_mul]
    refine ⟨h7, PiLp.ext fun i => ?_⟩
    have h8 : (shearAngle ((shearAngle (u.2.1 1) (u.2.1 0) * u.1 : Circle) : ℂ).re (u.2.1 0) : ℂ) =
        -1 := coe_shearAngle (by rw [h7, Complex.neg_re]; linarith) hu
    have h9 := congrArg (· * (⟨u.2.1 1, u.2.1 2⟩ : ℂ)) h8
    simp only [neg_one_mul] at h9
    fin_cases i
    · rfl
    · exact congrArg Complex.re h9
    · exact congrArg Complex.im h9

end FurtherProofs.SingularCube
