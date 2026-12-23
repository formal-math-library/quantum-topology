/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# The derivative of the multiplication at the unit

Let `W` be a retract of the real vector space `M` through `ι` and `pr`, and `D` a space of further
coordinates.  A three by three real matrix acts on the three copies of `W` in
`((W × D) × (W × D)) × M`, the last one in `M`, and so gives a map to `((W × D) × M) × (W × D)`.
The identity gives the exchange of the factors.  The derivative at the unit of the embedding
through which the multiplication of a group is factored is that of the matrix taking `(a, b, c)`
to `(a + b, c, a)`, a cyclic permutation after a shear: it is joined to the exchange by
homeomorphisms that commute with whatever commutes with `ι` and `pr`.

## Main results

* `KTheory.ProductIsotopy.tripleHomeomorph`: a family of invertible matrices gives a family of
  homeomorphisms.
* `KTheory.ProductIsotopy.exists_continuous_path`: the path of matrices.
-/

open Matrix

noncomputable section

namespace KTheory.ProductIsotopy

variable {W M D : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup M] [Module ℝ M]
  (ι : W →ₗ[ℝ] M) (pr : M →ₗ[ℝ] W)

/-- The map of a three by three matrix on the three copies of `W`, the third one inside `M`. -/
def tripleMap (m : Matrix (Fin 3) (Fin 3) ℝ) (x : ((W × D) × (W × D)) × M) :
    ((W × D) × M) × (W × D) :=
  (((m 0 0 • x.1.1.1 + m 0 1 • x.1.2.1 + m 0 2 • pr x.2, x.1.1.2),
      ι (m 2 0 • x.1.1.1 + m 2 1 • x.1.2.1 + m 2 2 • pr x.2) + (x.2 - ι (pr x.2))),
    (m 1 0 • x.1.1.1 + m 1 1 • x.1.2.1 + m 1 2 • pr x.2, x.1.2.2))

/-- The exchange that brings the factors back to their order. -/
def regroup (y : ((W × D) × M) × (W × D)) : ((W × D) × (W × D)) × M :=
  ((y.1.1, y.2), y.1.2)

variable {ι pr}

/-- The identity matrix gives the exchange of the factors. -/
theorem tripleMap_one (x : ((W × D) × (W × D)) × M) :
    tripleMap ι pr 1 x = ((x.1.1, x.2), x.1.2) := by
  simp [tripleMap]

/-- The map commutes with linear maps that commute with the inclusion and the projection. -/
theorem tripleMap_comm {gW : W →ₗ[ℝ] W} {gM : M →ₗ[ℝ] M} (gD : D → D)
    (hι : ∀ a, ι (gW a) = gM (ι a)) (hpr : ∀ A, pr (gM A) = gW (pr A))
    (m : Matrix (Fin 3) (Fin 3) ℝ) (x : ((W × D) × (W × D)) × M) :
    tripleMap ι pr m
        (((gW x.1.1.1, gD x.1.1.2), (gW x.1.2.1, gD x.1.2.2)), gM x.2) =
      (((gW (tripleMap ι pr m x).1.1.1, gD (tripleMap ι pr m x).1.1.2),
          gM (tripleMap ι pr m x).1.2),
        (gW (tripleMap ι pr m x).2.1, gD (tripleMap ι pr m x).2.2)) := by
  simp [tripleMap, map_add, map_sub, map_smul, hι, hpr]

/-- A product of matrices acts by the composite, the factors being regrouped in between. -/
theorem tripleMap_mul (hprι : ∀ a, pr (ι a) = a) (m m' : Matrix (Fin 3) (Fin 3) ℝ)
    (x : ((W × D) × (W × D)) × M) :
    tripleMap ι pr m (regroup (tripleMap ι pr m' x)) = tripleMap ι pr (m * m') x := by
  simp only [tripleMap, regroup, map_add, map_sub, hprι, sub_self, add_zero, Matrix.mul_apply,
    Fin.sum_univ_three, Prod.mk.injEq, and_true]
  refine ⟨⟨by module, ?_⟩, by module⟩
  simp only [map_smul, map_add]
  module

section continuous

variable [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [TopologicalSpace D] {T : Type*} [TopologicalSpace T]
  {p : T → Matrix (Fin 3) (Fin 3) ℝ}

/-- The maps of a continuous family of matrices form a continuous family. -/
theorem continuous_tripleMap (hι : Continuous ι) (hpr : Continuous pr) (hp : Continuous p) :
    Continuous fun q : (((W × D) × (W × D)) × M) × T => tripleMap ι pr (p q.2) q.1 := by
  have hm : ∀ i j, Continuous fun q : (((W × D) × (W × D)) × M) × T => p q.2 i j := fun i j =>
    (continuous_apply_apply i j).comp (hp.comp continuous_snd)
  have hA : Continuous fun q : (((W × D) × (W × D)) × M) × T => q.1.2 :=
    continuous_snd.comp continuous_fst
  have hc : Continuous fun q : (((W × D) × (W × D)) × M) × T => pr q.1.2 := hpr.comp hA
  have ha : Continuous fun q : (((W × D) × (W × D)) × M) × T => q.1.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
  have hb : Continuous fun q : (((W × D) × (W × D)) × M) × T => q.1.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have hrow : ∀ i, Continuous fun q : (((W × D) × (W × D)) × M) × T =>
      p q.2 i 0 • q.1.1.1.1 + p q.2 i 1 • q.1.1.2.1 + p q.2 i 2 • pr q.1.2 := fun i =>
    (((hm i 0).smul ha).add ((hm i 1).smul hb)).add ((hm i 2).smul hc)
  exact (((hrow 0).prodMk
      (continuous_snd.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))).prodMk
    ((hι.comp (hrow 2)).add (hA.sub (hι.comp hc)))).prodMk
    ((hrow 1).prodMk
      (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))))

/-- **A continuous family of invertible matrices gives a family of homeomorphisms**, as one
homeomorphism of the products with the space of parameters. -/
def tripleHomeomorph (hι : Continuous ι) (hpr : Continuous pr) (hprι : ∀ a, pr (ι a) = a)
    {p' : T → Matrix (Fin 3) (Fin 3) ℝ} (hp : Continuous p) (hp' : Continuous p')
    (h : ∀ t, p' t * p t = 1) :
    (((W × D) × (W × D)) × M) × T ≃ₜ (((W × D) × M) × (W × D)) × T where
  toFun q := (tripleMap ι pr (p q.2) q.1, q.2)
  invFun q := (regroup (tripleMap ι pr (p' q.2) (regroup q.1)), q.2)
  left_inv q := by
    refine Prod.ext ?_ rfl
    change regroup (tripleMap ι pr (p' q.2) (regroup (tripleMap ι pr (p q.2) q.1))) = q.1
    rw [tripleMap_mul hprι, h, tripleMap_one]
    rfl
  right_inv q := by
    refine Prod.ext ?_ rfl
    change tripleMap ι pr (p q.2) (regroup (tripleMap ι pr (p' q.2) (regroup q.1))) = q.1
    rw [tripleMap_mul hprι, mul_eq_one_comm.1 (h q.2), tripleMap_one]
    rfl
  continuous_toFun := (continuous_tripleMap hι hpr hp).prodMk continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ continuous_snd
    have hr : Continuous (regroup : ((W × D) × M) × (W × D) → ((W × D) × (W × D)) × M) := by
      unfold regroup
      fun_prop
    exact hr.comp ((continuous_tripleMap hι hpr hp').comp
      ((hr.comp continuous_fst).prodMk continuous_snd))

end continuous

/-- The matrix of the derivative at the unit is joined to the identity by matrices of determinant
one: a shear followed by two quarter turns. -/
theorem exists_continuous_path :
    ∃ p : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Continuous p ∧ (∀ t, (p t).det = 1) ∧ p 0 = 1 ∧
      p 1 = !![1, 1, 0; 0, 0, 1; 1, 0, 0] := by
  refine ⟨fun t =>
    !![1, 0, 0; 0, Real.cos (t * (Real.pi / 2)), Real.sin (t * (Real.pi / 2));
        0, -Real.sin (t * (Real.pi / 2)), Real.cos (t * (Real.pi / 2))] *
      (!![Real.cos (t * (Real.pi / 2)), Real.sin (t * (Real.pi / 2)), 0; -Real.sin (t * (Real.pi / 2)), Real.cos (t * (Real.pi / 2)), 0;
          0, 0, 1] * !![1, 0, 0; t, 1, 0; 0, 0, 1]), ?_, fun t => ?_, ?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> fun_prop
  · simp only [det_mul, det_fin_three]
    simp
    linear_combination (Real.cos (t * (Real.pi / 2)) ^ 2 + Real.sin (t * (Real.pi / 2)) ^ 2 + 1) *
      Real.sin_sq_add_cos_sq (t * (Real.pi / 2))
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The last matrix of the path gives the derivative at the unit. -/
theorem tripleMap_derivative (x : ((W × D) × (W × D)) × M) :
    tripleMap ι pr !![1, 1, 0; 0, 0, 1; 1, 0, 0] x =
      (((x.1.1.1 + x.1.2.1, x.1.1.2), ι x.1.1.1 + (x.2 - ι (pr x.2))), (pr x.2, x.1.2.2)) := by
  simp [tripleMap]

end KTheory.ProductIsotopy
