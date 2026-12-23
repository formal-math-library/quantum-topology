/-
The kernel of the deformation operator given by translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Contraction
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerCokernel

/-!
# Infinitesimal motions of an anti-self-dual connection

The contractions of the curvature of an anti-self-dual connection with the velocities of the motions
are in the kernel of the deformation operator if the motions are holomorphic for a complex structure
without torsion.

## Main definition

* `FurtherProofs.PropertyP.moveVector v c`: the velocity as a quaternion.

## Main results

* `FurtherProofs.PropertyP.toForm_moveForm`: the contraction as a product.
* `FurtherProofs.PropertyP.IsPlaneMotion.deformationAt_moveForm`: the kernel.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {s : M → ℍ[ℝ]}

/-- The velocity of the motions in the direction `c`, as a quaternion. -/
def moveVector {M : Type*} (v : Fin 4 → M → ℂ) (c : ℂ) (x : M) : ℍ[ℝ] :=
  ⟨inner ℝ c (v 0 x), inner ℝ c (v 1 x), inner ℝ c (v 2 x), inner ℝ c (v 3 x)⟩

omit [TopologicalSpace M] in
/-- The velocity depends linearly on the direction. -/
theorem moveVector_eq_add (c : ℂ) (x : M) :
    moveVector v c x = c.re • moveVector v 1 x + c.im • moveVector v Complex.I x := by
  ext <;> simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul] <;> simp [moveVector] <;> ring

omit [TopologicalSpace M] in
/-- The motions are holomorphic for the complex structure `s` if this is so for the velocities of
the translation and of the rotation. -/
theorem moveVector_I_mul {x : M} (hs : s x * s x = -1)
    (hI : moveVector v Complex.I x = s x * moveVector v 1 x) (c : ℂ) :
    moveVector v (Complex.I * c) x = s x * moveVector v c x := by
  rw [moveVector_eq_add, moveVector_eq_add c, hI, mul_add, mul_smul_comm, mul_smul_comm,
    ← mul_assoc, hs]
  simp [add_comm]

variable [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ}

/-- **The contraction of the curvature** of an anti-self-dual connection with the velocity is a
product of quaternions. -/
theorem toForm_moveForm {x : M} (hA : ∀ i, selfDualCurvature he A i x = 0) (c : ℂ) :
    toForm (moveForm he v A c) x = formLeft (moveVector v c x)
      (WithLp.toLp 2 ![0, curvature he A 0 1 x, curvature he A 0 2 x, curvature he A 0 3 x]) := by
  have h0 : ∀ i, curvature he A i i x = 0 := fun i => (smul_eq_zero.1 ((two_smul ℝ _).trans
    (eq_neg_iff_add_eq_zero.1 (curvature_neg he A i i x)))).resolve_left two_ne_zero
  have h1 : curvature he A 2 3 x = -curvature he A 0 1 x := eq_neg_of_add_eq_zero_right (hA 0)
  have h2 : curvature he A 3 1 x = -curvature he A 0 2 x := eq_neg_of_add_eq_zero_right (hA 1)
  have h3 : curvature he A 1 2 x = -curvature he A 0 3 x := eq_neg_of_add_eq_zero_right (hA 2)
  have h4 : ∀ i, curvature he A i 0 x = -curvature he A 0 i x := fun i => curvature_neg he A 0 i x
  have h5 : curvature he A 3 2 x = curvature he A 0 1 x := by rw [curvature_neg he A 2, h1, neg_neg]
  have h6 : curvature he A 1 3 x = curvature he A 0 2 x := by rw [curvature_neg he A 3, h2, neg_neg]
  have h7 : curvature he A 2 1 x = curvature he A 0 3 x := by rw [curvature_neg he A 1, h3, neg_neg]
  ext i : 1
  rw [toForm_apply, moveForm, Fin.sum_univ_four]
  fin_cases i <;> simp [formLeft, moveVector, h0, h1, h2, h3, h4, h5, h6, h7] <;> abel

namespace IsPlaneMotion

variable [BoundarylessManifold I M] [FiniteDimensional ℝ E] (h : IsPlaneMotion G e v ρ μ)
  (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hF : ∀ i x, selfDualCurvature he A i x = 0)
include h hA

omit [BoundarylessManifold I M] in
theorem contMDiff_moveForm (c : ℂ) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (toForm (moveForm he v A c)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (contMDiff_pi_space.2 fun i => contMDiff_finsetSum fun j _ =>
      (h.contMDiff_inner_velocity c j).smul (contMDiff_curvature he hA j i))

include hF

/-- The contraction with the velocity solves the linearised equation. -/
theorem selfDual_covExtDeriv_moveForm (c : ℂ) (i : Fin 3) (x : M) :
    selfDual (fun j k => covExtDeriv he A (moveForm he v A c) j k x) i = 0 := by
  have h1 : ∀ k, frameDeriv e k (curvature he A (i + 1).succ (i + 2).succ) x =
      -frameDeriv e k (curvature he A 0 i.succ) x := fun k => by
    refine eq_neg_of_add_eq_zero_right ?_
    rw [← frameDeriv_fun_add e k ((contMDiff_curvature he hA _ _).mdifferentiable (by simp) x)
      ((contMDiff_curvature he hA _ _).mdifferentiable (by simp) x)]
    exact (congrArg (frameDeriv e k · x) (funext (hF i))).trans (frameDeriv_fun_const e k 0 x)
  have h2 : curvature he A (i + 1).succ (i + 2).succ x = -curvature he A 0 i.succ x :=
    eq_neg_of_add_eq_zero_right (hF i x)
  simp only [selfDual, h.covExtDeriv_moveForm he hA, h1, h2, Ring.lie_def, mul_neg, neg_mul,
    smul_neg, Finset.sum_neg_distrib]
  abel

/-- **The kernel of the deformation operator**: the contractions of the curvature with the
velocities, if the motions are holomorphic for a complex structure without torsion. -/
theorem deformationAt_moveForm (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs2 : ∀ x, s x * s x = -1)
    (h0 : ∀ x, leftCommutator he s x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x) (c : ℂ) (x : M) :
    deformationAt he A (toForm (moveForm he v A c)) x = 0 := by
  have h1 : ∀ c (i : Fin 3), deformationAt he A (toForm (moveForm he v A c)) x i.succ = 0 :=
    fun c i => by
      rw [deformationAt_eq ((h.contMDiff_moveForm hA c).mdifferentiable (by simp) x)]
      exact h.selfDual_covExtDeriv_moveForm hA hF c i x
  have h2 : toForm (moveForm he v A (Complex.I * c)) =
      fun y => formLeft (s y) (toForm (moveForm he v A c) y) := funext fun y => by
    rw [toForm_moveForm (hF · y), toForm_moveForm (hF · y), formLeft_formLeft,
      moveVector_I_mul (hs2 y) (hI y)]
  have h3 := deformationAt_formLeft (A := A) hs (h0 x)
    ((h.contMDiff_moveForm (he := he) hA c).mdifferentiable (by simp) x)
  rw [← h2] at h3
  have h4 : ∀ i : Fin 3, formLeft (s x) (deformationAt he A (toForm (moveForm he v A c)) x) i.succ =
      0 := fun i => h3 ▸ h1 (Complex.I * c) i
  have h5 := h1 c
  set w := deformationAt he A (toForm (moveForm he v A c)) x
  have h6 : w 0 = 0 := by
    by_contra hw
    have h7 : w 1 = 0 := h5 0
    have h8 : w 2 = 0 := h5 1
    have h9 : w 3 = 0 := h5 2
    have h10 : (s x).imI = 0 := by simpa [formLeft, h7, h8, h9, hw] using h4 0
    have h11 : (s x).imJ = 0 := by simpa [formLeft, h7, h8, h9, hw] using h4 1
    have h12 : (s x).imK = 0 := by simpa [formLeft, h7, h8, h9, hw] using h4 2
    have h13 : s x = 0 := by ext <;> simp [re_eq_zero_of_mul_self (hs2 x), h10, h11, h12]
    have h14 := hs2 x
    rw [h13, mul_zero] at h14
    exact neg_ne_zero.2 one_ne_zero h14.symm
  ext i : 1
  exact Fin.cases h6 h5 i

end IsPlaneMotion

end FurtherProofs.PropertyP
