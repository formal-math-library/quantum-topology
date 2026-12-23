/-
Two-forms on cylinders which are dual to one-forms of the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingForms

/-!
# Dual two-forms

A one-form of a three-orbifold has a dual two-form on the cylinder, which does not contain the time.
If the one-form has no zeros, then this is an orienting two-form.

## Main definition

* `FurtherProofs.Orbifold.dualForm`: the components of the dual two-form.

## Main result

* `FurtherProofs.Orbifold.isOrientingForm_dualForm`
-/

open scoped Manifold ContDiff Matrix Topology
open Manifold
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (cylinderTurn eq_mul_sub_mul_of_mem)
open MetricBundle (trivial)
open MetricFrame (read_tensor tensor)
open OrbifoldSpace

/-- The two-form on a cylinder which is dual to the one-form `v` of the slice. -/
def dualForm (v : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, 0, v 2, -v 1; 0, -v 2, 0, v 0; 0, v 1, -v 0, 0]

/-- The dual two-form does not contain the time. -/
theorem dualForm_zero (v : Fin 3 → ℝ) (i : Fin 4) : dualForm v 0 i = 0 := by
  fin_cases i <;> rfl

theorem transpose_dualForm (v : Fin 3 → ℝ) : (dualForm v)ᵀ = -dualForm v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualForm]

/-- The self-dual part of the dual two-form. -/
theorem selfDual_dualForm (v : Fin 3 → ℝ) : selfDual (dualForm v) = v := by
  ext i
  fin_cases i <;> simp [selfDual, dualForm]

/-- Two-forms which do not contain the time are dual two-forms. -/
theorem eq_dualForm {b : Matrix (Fin 4) (Fin 4) ℝ} (hb : bᵀ = -b) (h0 : ∀ i, b 0 i = 0) :
    b = dualForm (selfDual b) := by
  have h (i j) : b i j = -b j i := congrFun (congrFun hb j) i
  have h1 (i) : b i i = 0 := by linarith [h i i]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dualForm, selfDual, h0, h1, h 1 0, h 2 0, h 3 0, h 1 3,
    h 3 2, h 2 1]

/-- Dual two-forms in other frames of the slice. -/
private theorem cylinderTurn_mul_dualForm {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    cylinderTurn R * dualForm v * (cylinderTurn R)ᵀ = dualForm (R *ᵥ v) := by
  have h (i : Fin 3) : (R *ᵥ v) i = ∑ m, (R (i + 1) (m + 1) * R (i + 2) (m + 2) -
      R (i + 1) (m + 2) * R (i + 2) (m + 1)) * v m := by
    simp only [← eq_mul_sub_mul_of_mem hR i]
    rfl
  have h1 : cylinderTurn R = !![1, 0, 0, 0; 0, R 0 0, R 0 1, R 0 2; 0, R 1 0, R 1 1, R 1 2;
      0, R 2 0, R 2 1, R 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dualForm, h, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three] <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
  [OrbifoldSpace J Y] {T : MetricFrame J Y 3} {v : Y → PiLp 2 fun _ : Fin 3 => ℝ}

/-- **The dual two-form** of a one-form without zeros. -/
theorem isOrientingForm_dualForm (hv : (trivial T ℝ).forms.IsSmooth v) (h0 : ∀ y, v y ≠ 0) :
    T.cylinder.IsOrientingForm fun p => dualForm (v p.2) where
  isSmooth := InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => by
    have hk := T.cylinder.cover.mem_source_index y
    set k := T.cylinder.cover.index y
    have h1 := (InstantonKnot.MetricBundle.isSmoothAt_iff (x := y.2) hk).1
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hv y.2)
    have h2 : ContDiff ℝ ∞ fun v : PiLp 2 fun _ : Fin 3 => ℝ => tensor (dualForm v) := by
      refine PiLp.contDiff_toLp.comp (contDiff_pi' fun i => PiLp.contDiff_toLp.comp
        (contDiff_pi' fun j => ?_))
      fin_cases i <;> fin_cases j <;> simp [dualForm] <;> fun_prop
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
      ((h2.contMDiff.contMDiffAt.comp y (h1.comp y contMDiffAt_snd)).congr_of_eventuallyEq
        (.of_forall fun z => ?_))
    refine (read_tensor k (fun z => dualForm (v (proj z).2)) z).trans (congrArg tensor ?_)
    exact cylinderTurn_mul_dualForm (T.cover.turn_mem k z.2) _
  transpose_eq p := transpose_dualForm _
  nonneg p := by simp [dualForm]
  ne_zero p h := h0 p.2 (PiLp.ext fun i => by
    rw [← congrFun (selfDual_dualForm (v p.2)) i, h]
    simp [selfDual])

end FurtherProofs.Orbifold
