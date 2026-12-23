/-
Framed circles in a Euclidean space.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Gradients

/-!
# Framed circles

## Main definitions

* `FurtherTheorems.NormalFraming.circleAt k b c`: the circle of radius `1 / 4` in the plane of the last
  two coordinates, about the point where these are `b` and `c` and all others are `1 / 2`, framed by
  gradients.
-/

open Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.NormalFraming

variable {k : ℕ} {b c : ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))}

/-- The equations of a circle. -/
def circleEquations (b c : ℝ) (x : EuclideanSpace ℝ (Fin (k + 2))) : Fin (k + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => x j.castSucc.castSucc - 1 / 2)
    ((x (Fin.last k).castSucc - b) ^ 2 + (x (Fin.last (k + 1)) - c) ^ 2 - 1 / 16)

/-- The gradients of these equations. -/
def circleGradients (b c : ℝ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin (k + 2)))
    (fun j => EuclideanSpace.single j.castSucc.castSucc 1)
    ((2 * (x (Fin.last k).castSucc - b)) • EuclideanSpace.single (Fin.last k).castSucc 1 +
      (2 * (x (Fin.last (k + 1)) - c)) • EuclideanSpace.single (Fin.last (k + 1)) 1)

theorem circleGradients_last : circleGradients b c x (Fin.last k) =
    (2 * (x (Fin.last k).castSucc - b)) • EuclideanSpace.single (Fin.last k).castSucc 1 +
      (2 * (x (Fin.last (k + 1)) - c)) • EuclideanSpace.single (Fin.last (k + 1)) 1 :=
  Fin.snoc_last _ _

theorem circleEquations_eq_zero : circleEquations b c x = 0 ↔
    (∀ j : Fin k, x j.castSucc.castSucc = 1 / 2) ∧
      (x (Fin.last k).castSucc - b) ^ 2 + (x (Fin.last (k + 1)) - c) ^ 2 = 1 / 16 := by
  simp only [funext_iff, Fin.forall_fin_succ', circleEquations, Fin.snoc_castSucc, Fin.snoc_last,
    Pi.zero_apply, sub_eq_zero]

variable (k b c) in
theorem contDiff_circleEquations :
    ContDiff ℝ ∞ (circleEquations b c : EuclideanSpace ℝ (Fin (k + 2)) → _) := by
  refine contDiff_pi.2 fun i => Fin.lastCases ?_ (fun j => ?_) i
  · simp only [circleEquations, Fin.snoc_last]
    fun_prop
  · simp only [circleEquations, Fin.snoc_castSucc]
    fun_prop

theorem fderiv_circleEquations (x v : EuclideanSpace ℝ (Fin (k + 2))) (i : Fin (k + 1)) :
    fderiv ℝ (circleEquations b c) x v i = ⟪circleGradients b c x i, v⟫ := by
  have hd (i) : DifferentiableAt ℝ (fun x => circleEquations b c x i) x :=
    (contDiff_pi.1 (contDiff_circleEquations k b c) i).differentiable (by simp) x
  have hp (j : Fin (k + 2)) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] ℝ).hasFDerivAt
  rw [show fderiv ℝ (circleEquations b c) x = _ from fderiv_pi hd, ContinuousLinearMap.pi_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [circleGradients_last]
    simp only [circleEquations, Fin.snoc_last]
    refine (congrArg (· v) (((((hp (Fin.last k).castSucc).sub_const b).pow 2).add
      (((hp (Fin.last (k + 1))).sub_const c).pow 2)).sub_const (1 / 16)).fderiv).trans ?_
    simp [inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]
  · simp only [circleEquations, circleGradients, Fin.snoc_castSucc]
    rw [((hp j.castSucc.castSucc).sub_const _).fderiv]
    simp [EuclideanSpace.inner_single_left]

theorem linearIndependent_circleGradients (hx : circleEquations b c x = 0) :
    LinearIndependent ℝ (circleGradients b c x) := by
  refine linearIndependent_finSnoc.2 ⟨?_, fun h => ?_⟩
  · simpa [Function.comp_def] using
      (EuclideanSpace.basisFun (Fin (k + 2)) ℝ).orthonormal.linearIndependent.comp
        (fun j : Fin k => j.castSucc.castSucc)
        ((Fin.castSucc_injective _).comp (Fin.castSucc_injective _))
  · have h0 : ∀ y ∈ Submodule.span ℝ (range fun j : Fin k =>
        (EuclideanSpace.single j.castSucc.castSucc (1 : ℝ) : EuclideanSpace ℝ (Fin (k + 2)))),
        y (Fin.last k).castSucc = 0 ∧ y (Fin.last (k + 1)) = 0 := fun y hy => by
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨j, rfl⟩ := h
        simp [Fin.ext_iff, j.2.ne', (j.2.trans (Nat.lt_succ_self k)).ne']
      | zero => simp
      | add _ _ _ _ h h' => simp [h, h']
      | smul _ _ _ h => simp [h]
    have h1 := h0 _ h
    simp [Fin.ext_iff] at h1
    nlinarith [(circleEquations_eq_zero.1 hx).2]

variable (k b c) in
/-- A circle, framed by the gradients of its equations. -/
def circleAt : NormalFraming (k + 1)
    (circleEquations b c ⁻¹' {0} : Set (EuclideanSpace ℝ (Fin (k + 2)))) :=
  .ofGradients (circleEquations b c) (circleGradients b c) (contDiff_circleEquations k b c)
    (continuous_pi fun i => Fin.lastCases
      (by simp only [circleGradients, Fin.snoc_last]; fun_prop)
      (fun j => by simp only [circleGradients, Fin.snoc_castSucc]; exact continuous_const) i)
    fderiv_circleEquations fun _ => linearIndependent_circleGradients

end FurtherTheorems.NormalFraming
