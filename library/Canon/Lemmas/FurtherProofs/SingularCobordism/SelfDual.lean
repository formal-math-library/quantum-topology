/-
The equation of anti-self-duality over a cobordism, read on a manifold over it.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Curvature

/-!
# Self-dual parts over the complement of a surface

The self-dual part of a two-form on `ℝ × S³` is given by the electric part of the sum of the form
and its Hodge star.  In an orthonormal frame whose first vector is a multiple of `∂/∂t` it is the
self-dual part of the components.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.selfDual_twoForm`: the self-dual part.
* `FurtherProofs.InstantonKnot.IsCobordismReading.selfDual_extDeriv_readPath`,
  `FurtherProofs.InstantonKnot.IsCobordismReading.selfDualCurvature_readPath`: exterior
  derivatives and the curvature.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value of a two-form on two combinations of three vectors. -/
private theorem twoForm_sum_sum (E β : Fin 3 → ℍ[ℝ]) (r s : Fin 3 → ℝ) (v : Fin 3 → Fin 4 → ℝ) :
    twoForm E β (∑ m, r m • v m) (∑ m, s m • v m) =
      ∑ i, (r (i + 1) * s (i + 2) - r (i + 2) * s (i + 1)) •
        twoForm E β (v (i + 1)) (v (i + 2)) := by
  simp only [twoForm, Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  module

/-- The expansion of the determinant. -/
private theorem sum_mul_minor (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    ∑ k, A i k * (A (j + 1) (k + 1) * A (j + 2) (k + 2) - A (j + 2) (k + 1) * A (j + 1) (k + 2)) =
      A.det * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp only [Fin.sum_univ_three, Matrix.one_apply, Matrix.det_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]}
  {y : N} {t : ℝ} {x : ℍ[ℝ]}

namespace IsCobordismReading

/-- The density of the volume in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
theorem sqrt_det (h : IsCobordismReading W G A₀ R F p) (hx : x ∈ W t) :
    √(G t x).det = (R t x).det⁻¹ := by
  have h1 : (R t x).det * (G t x).det * (R t x).det = 1 := by
    simpa using congrArg Matrix.det (h.mul_mul_transpose hx)
  have h2 := h.det_pos hx
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (inv_pos.2 h2)]
  field_simp
  linarith

/-- The turning matrices determine the inverse of the Gram matrix. -/
theorem transpose_mul_self (h : IsCobordismReading W G A₀ R F p) (hx : x ∈ W t) :
    (R t x)ᵀ * R t x = (G t x)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have h1 := h.mul_mul_transpose hx
  rwa [Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc] at h1

/-- **The self-dual part** in the orthonormal frame. -/
theorem selfDual_twoForm (h : IsCobordismReading W G A₀ R F p) (hx : x ∈ W t)
    (D β : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    PropertyP.selfDual (fun j k => twoForm D β (R t x j) (R t x k)) i =
      R t x 0 0 • ∑ a : Fin 3, R t x i.succ a.succ • (D a + starElectric (G t x) D β a) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := fun i a => R t x i.succ a.succ
  have h0 : (R t x).det = R t x 0 0 * A.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero fun a _ => by rw [h.apply_zero_succ a hx, mul_zero, zero_mul]]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, add_zero]
    rfl
  have h1 : twoForm D β (R t x 0) (R t x i.succ) = R t x 0 0 • ∑ a, A i a • D a := by
    simp [twoForm, h.apply_zero_succ _ hx, Finset.smul_sum, mul_smul, A]
  have h2 (c : Fin 3) : (G t x)⁻¹ c.succ = ∑ m : Fin 3, A m c • R t x m.succ := by
    funext ν
    rw [← h.transpose_mul_self hx, Matrix.mul_apply, Fin.sum_univ_succ]
    simp [h.apply_zero_succ _ hx, A]
  have h3 (k : Fin 3) : starElectric (G t x) D β k = (R t x).det⁻¹ • ∑ j : Fin 3,
      (A (j + 1) (k + 1) * A (j + 2) (k + 2) - A (j + 2) (k + 1) * A (j + 1) (k + 2)) •
        twoForm D β (R t x (j + 1).succ) (R t x (j + 2).succ) := by
    rw [← h.sqrt_det hx]
    refine congrArg (√(G t x).det • ·) ?_
    change twoForm D β ((G t x)⁻¹ (k + 1).succ) ((G t x)⁻¹ (k + 2).succ) = _
    rw [h2, h2]
    exact twoForm_sum_sum D β _ _ _
  have h4 : R t x 0 0 • ∑ a, A i a • starElectric (G t x) D β a =
      twoForm D β (R t x (i + 1).succ) (R t x (i + 2).succ) := by
    have h5 : A.det ≠ 0 := fun h5 => (h.det_pos hx).ne' (by rw [h0, h5, mul_zero])
    have h6 : R t x 0 0 ≠ 0 := fun h5 => (h.det_pos hx).ne' (by rw [h0, h5, zero_mul])
    have h7 (f : Fin 3 → ℍ[ℝ]) : ∑ a, A i a • ∑ j : Fin 3,
        (A (j + 1) (a + 1) * A (j + 2) (a + 2) - A (j + 2) (a + 1) * A (j + 1) (a + 2)) • f j =
          A.det • f i := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ => (Finset.sum_smul.symm.trans
        (congrArg (· • f j) (sum_mul_minor A i j)))).trans ?_
      simp [Matrix.one_apply]
    simp only [h3, smul_comm _ (R t x).det⁻¹, ← Finset.smul_sum]
    rw [h7 fun j => twoForm D β (R t x (j + 1).succ) (R t x (j + 2).succ), h0, smul_smul, smul_smul,
      mul_inv, show (R t x 0 0)⁻¹ * A.det⁻¹ * R t x 0 0 * A.det = 1 by field_simp, one_smul]
  rw [PropertyP.selfDual, h1, ← h4, ← smul_add, ← Finset.sum_add_distrib]
  simp only [smul_add, A]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N]

/-- **The self-dual part of the exterior derivative.** -/
theorem selfDual_extDeriv_readPath (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (hy : (p y).2 ∈ W (p y).1) (i : Fin 3) :
    PropertyP.selfDual (fun j k => F.extDeriv (readPath R p u) j k y) i =
      R (p y).1 (p y).2 0 0 • ∑ a : Fin 3, R (p y).1 (p y).2 i.succ a.succ •
        selfDualPart G (electric A₀ u) (fun s => covCurl (A₀ s).2 (u s).2) (p y).1 a (p y).2 := by
  simp only [h.extDeriv_readPath hu hy]
  exact h.selfDual_twoForm hy _ _ i

/-- **The self-dual part of the curvature.** -/
theorem selfDualCurvature_readPath (h : IsCobordismReading W G A₀ R F p)
    (hA : ∀ ν, IsSmoothOver W (component A₀ ν)) (hu : ∀ ν, IsSmoothOver W (component u ν))
    (hy : (p y).2 ∈ W (p y).1) (i : Fin 3) :
    F.selfDualCurvature (readPath R p u) i y =
      R (p y).1 (p y).2 0 0 • ∑ a : Fin 3, R (p y).1 (p y).2 i.succ a.succ •
        selfDualPart G (curvatureElectric (A₀ + u)) (fun s => curvatureForm ((A₀ + u) s).2)
          (p y).1 a (p y).2 := by
  simp only [QuaternionBundle.selfDualCurvature, h.curvature_readPath hA hu hy]
  exact h.selfDual_twoForm hy _ _ i

end IsCobordismReading

end FurtherProofs.InstantonKnot
