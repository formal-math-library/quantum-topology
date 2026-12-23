/-
The Pontryagin form of tangent data given by a complex trivialisation.
-/
import Canon.Lemmas.Manifold.Pontryagin.BundleData

/-!
# Tangent data of complex type

Let the fibre `F` of tangent data be a complex vector space, with multiplication by `i` given by
`j`.  The data are of complex type at a point when the projection `Π` onto the image of the tangent
space and its conjugate `-j Π j` add up to the identity, so that `F` is the complexification of the
tangent space.  This is the case for the real part of any trivialisation of the complexified tangent
bundle, and there the Pontryagin form `-tr (Π (dΠ)⁴) / 8π²` is zero.

## Main results

* `FurtherNotions.P1.idemForm_eq_zero_of_conj`: the universal form vanishes.
* `FurtherNotions.P1.form_eq_zero_of_isComplexAt`: the Pontryagin form vanishes.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold

noncomputable section

namespace FurtherNotions.P1

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (T : A →L[ℝ] ℝ)

/-- The trace of an element which anticommutes with a square root of `-1` is zero. -/
theorem trace_eq_zero_of_anticomm (hT : ∀ x y, T (x * y) = T (y * x)) {j x : A} (hj : j * j = -1)
    (hx : j * x = -(x * j)) : T x = 0 := by
  have h1 : T (j * x * j) = T x := by
    rw [hx, neg_mul, mul_assoc, hj, mul_neg, mul_one, neg_neg]
  have h2 : T (j * x * j) = -T x := by
    rw [hT, ← mul_assoc, hj, neg_mul, one_mul, map_neg]
  linarith

variable [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
/-- The alternated trace of a product of four elements is zero. -/
theorem sum_sign_trace_eq_zero (hT : ∀ x y, T (x * y) = T (y * x)) (h : Fin 4 → A) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      T (h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) = 0 := by
  set f : Equiv.Perm (Fin 4) → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      T (h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3))
  have hs : Equiv.Perm.sign (finRotate 4) = -1 := by rw [sign_finRotate]; rfl
  have key : ∀ σ, f (σ * finRotate 4) = -f σ := fun σ => by
    have e0 : finRotate 4 0 = 1 := rfl
    have e1 : finRotate 4 1 = 2 := rfl
    have e2 : finRotate 4 2 = 3 := rfl
    have e3 : finRotate 4 3 = 0 := rfl
    simp only [f, Equiv.Perm.mul_apply, e0, e1, e2, e3, map_mul, hs, mul_neg, mul_one,
      Units.val_neg, Int.cast_neg, neg_mul]
    rw [hT (h (σ 1) * h (σ 2) * h (σ 3)), ← mul_assoc, ← mul_assoc]
  have h1 := Fintype.sum_equiv (Equiv.mulRight (finRotate 4)) (fun σ => f (σ * finRotate 4)) f
    fun σ => rfl
  simp only [key, Finset.sum_neg_distrib] at h1
  linarith

/-- **The universal form vanishes at idempotents of complex type**: if an idempotent and its
conjugate by a square root `j` of `-1` add up to one, and vectors are tangent to such idempotents,
then the universal form is zero on them. -/
theorem idemForm_eq_zero_of_conj (hT : ∀ x y, T (x * y) = T (y * x)) {j a : A} (hj : j * j = -1)
    (ha : a - j * a * j = 1) {h : Fin 4 → A} (hh : ∀ i, h i - j * h i * j = 0) :
    idemForm T a h = 0 := by
  have hanti : ∀ i, j * h i = -(h i * j) := fun i => by
    have h1 := congrArg (· * j) (sub_eq_zero.1 (hh i))
    simp only [mul_assoc, hj, mul_neg, mul_one] at h1
    rw [h1, neg_neg]
  have hc : j * (2 * a - 1) = -((2 * a - 1) * j) := by
    have h1 : a * j + j * a = j := by
      have h2 := congrArg (· * j) ha
      simpa only [sub_mul, mul_assoc, hj, mul_neg, mul_one, one_mul, sub_neg_eq_add] using h2
    refine eq_neg_of_add_eq_zero_left ?_
    calc j * (2 * a - 1) + (2 * a - 1) * j = 2 * (a * j + j * a) - 2 * j := by noncomm_ring
      _ = 0 := by rw [h1, sub_self]
  have h4 : ∀ σ : Equiv.Perm (Fin 4), T ((2 * a - 1) * h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) = 0 :=
    fun σ => by
      refine trace_eq_zero_of_anticomm T hT hj ?_
      simp only [← mul_assoc, hc]
      simp only [mul_assoc, hanti, mul_neg, neg_mul, neg_neg]
  have h5 := sum_sign_trace_eq_zero T hT h
  have h6 : ∀ σ : Equiv.Perm (Fin 4), T (a * h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) =
      2⁻¹ * T (h (σ 0) * h (σ 1) * h (σ 2) * h (σ 3)) := fun σ => by
    have := h4 σ
    simp only [sub_mul, mul_assoc, one_mul, map_sub, two_mul, add_mul, map_add] at this ⊢
    linarith
  rw [idemForm_apply]
  simp only [h6]
  rw [← mul_zero (2⁻¹ : ℝ), ← h5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Tangent data are of complex type at a point for the complex structure `j` of the fibre when the
projection onto the image of the tangent space and its conjugate by `j` add up to the identity. -/
def IsComplexAt (D : TangentData I M F) (j : F →L[ℝ] F) (x : M) : Prop :=
  D.projector x - j * D.projector x * j = 1

/-- **The Pontryagin form vanishes where the data are of complex type.** -/
theorem form_eq_zero_of_isComplexAt [FiniteDimensional ℝ F] {D : TangentData I M F}
    {j : F →L[ℝ] F} (hj : j * j = -1) {x : M} (h : ∀ᶠ y in 𝓝 x, IsComplexAt D j y) :
    D.form x = 0 := by
  have hd : MDifferentiableAt I 𝓘(ℝ, F →L[ℝ] F) D.projector x :=
    (D.contMDiff_projector x).mdifferentiableAt (by simp)
  let C : (F →L[ℝ] F) →L[ℝ] (F →L[ℝ] F) :=
    ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.mul ℝ (F →L[ℝ] F) j).comp
      ((ContinuousLinearMap.mul ℝ (F →L[ℝ] F)).flip j)
  have hC : ∀ a, C a = a - j * a * j := fun a => by
    simp [C, mul_assoc]
  have ht : ∀ u : TangentSpace I x,
      (show F →L[ℝ] F from mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x u) -
      j * (show F →L[ℝ] F from mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x u) * j = 0 := fun u => by
    have h1 : HasMFDerivAt I 𝓘(ℝ, F →L[ℝ] F) (fun y => C (D.projector y)) x
        (C.comp (mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x)) :=
      C.hasMFDerivAt.comp x hd.hasMFDerivAt
    have h2 : (fun y => C (D.projector y)) =ᶠ[𝓝 x] fun _ => (1 : F →L[ℝ] F) :=
      h.mono fun y hy => (hC _).trans hy
    have h3 := h1.congr_of_eventuallyEq h2.symm
    have h4 := hasMFDerivAt_unique h3 (hasMFDerivAt_const (1 : F →L[ℝ] F) x)
    have h5 := congrArg (fun L : TangentSpace I x →L[ℝ] (F →L[ℝ] F) => L u) h4
    exact (hC _).symm.trans h5
  ext v
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector x)
    (fun i => mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x (v i)) = 0
  rw [idemForm_eq_zero_of_conj (clmTrace F) clmTrace_mul_comm hj h.self_of_nhds fun i => ht (v i),
    mul_zero]

end FurtherNotions.P1

end
