/-
The parallel self-dual two-form on the product of two surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values

/-!
# The product of two surfaces

On the product of two oriented Riemannian surfaces the sum of the area forms is self-dual and
parallel.

## Main definition

* `FurtherProofs.InstantonKnot.areaForm`: the sum of the area forms, divided by its length.

## Main result

* `FurtherProofs.InstantonKnot.gradient_areaForm`: the form is parallel.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The sum of the area forms of the planes of the first two and of the last two vectors of a frame,
divided by its length, as a pair of a function and a self-dual two-form. -/
def areaForm : PiLp 2 fun _ : Fin 4 => ℝ := WithLp.toLp 2 (Pi.single 1 1)

theorem norm_areaForm : ‖areaForm‖ = 1 := by
  simp [areaForm]

private theorem sum_mul_areaForm (c : Fin 4 → ℝ) : ∑ j, c j * areaForm j = c 1 := by
  simp [areaForm]

section Algebra

variable {A B : Matrix (Fin 2) (Fin 2) ℝ}

private theorem productTurn_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) : productTurn A B =
    !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0; 0, 0, B 0 0, B 0 1; 0, 0, B 1 0, B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  exacts [productTurn_castAdd_castAdd A B 0 0, productTurn_castAdd_castAdd A B 0 1,
    productTurn_castAdd_natAdd A B 0 0, productTurn_castAdd_natAdd A B 0 1,
    productTurn_castAdd_castAdd A B 1 0, productTurn_castAdd_castAdd A B 1 1,
    productTurn_castAdd_natAdd A B 1 0, productTurn_castAdd_natAdd A B 1 1,
    productTurn_natAdd_castAdd A B 0 0, productTurn_natAdd_castAdd A B 0 1,
    productTurn_natAdd_natAdd A B 0 0, productTurn_natAdd_natAdd A B 0 1,
    productTurn_natAdd_castAdd A B 1 0, productTurn_natAdd_castAdd A B 1 1,
    productTurn_natAdd_natAdd A B 1 0, productTurn_natAdd_natAdd A B 1 1]

/-- Rotations of the planes keep the form. -/
private theorem valueTurn_productTurn (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ)
    (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (i : Fin 4) :
    PropertyP.valueTurn (productTurn A B) i 1 = areaForm i := by
  obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hA
  have h3 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).1 h1) 0) 1
  rw [Matrix.det_fin_two] at h2
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h3
  rw [valueTurn_eq_sum (productTurn_mem hA hB), productTurn_apply]
  fin_cases i <;> simp [Fin.sum_univ_four, symbolMatrix, areaForm]
  · simpa using h3
  · linarith

/-- Derivatives of such rotations keep the form. -/
private theorem valueForm_productTurn (hA : ∀ i j, A i j = -A j i) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (i : Fin 4) : valueForm (productTurn A B) i 1 = 0 := by
  have h0 (i) : A i i = 0 := by linarith [hA i i]
  rw [valueForm, productTurn_apply]
  fin_cases i <;> simp [Fin.sum_univ_four, symbolMatrix, h0]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] (T : MetricFrame I M 2) (T' : MetricFrame I' N 2)

/-- The product of two surfaces. -/
def MetricFrame.surfaceProduct : MetricFrame (I.prod I') (M × N) 4 := T.prod T'

private theorem read_areaForm (k : (T.surfaceProduct T').Index) :
    (MetricBundle.trivial (T.surfaceProduct T') ℝ).values.read k (fun _ => areaForm) =
      fun _ => areaForm := by
  funext p
  refine PiLp.ext fun i => ?_
  refine ((MetricBundle.trivial (T.surfaceProduct T') ℝ).values_turn_apply k p areaForm i).trans ?_
  exact (sum_mul_areaForm _).trans
    (valueTurn_productTurn (T.turn_mem k.1 p.1) (T'.turn_mem k.2 p.2) i)

/-- The form is smooth. -/
theorem isSmooth_areaForm :
    (MetricBundle.trivial (T.surfaceProduct T') ℝ).values.IsSmooth fun _ => areaForm := fun k => by
  rw [read_areaForm]
  exact contMDiffOn_const

variable [BoundarylessManifold I M] [BoundarylessManifold I' N]

/-- **The form is parallel.** -/
theorem gradient_areaForm (p : M × N) :
    (MetricBundle.trivial (T.surfaceProduct T') ℝ).values.gradient (fun _ => areaForm) p = 0 := by
  refine PiLp.ext fun i => ?_
  rw [MetricBundle.gradient_apply, MetricBundle.deriv, read_areaForm, frameDeriv_fun_const,
    zero_add]
  refine (congrArg _ (PiLp.ext fun j => ?_)).trans (map_zero _)
  have h1 := (MetricBundle.trivial (T.surfaceProduct T') ℝ).values_form_apply
    ((T.surfaceProduct T').index p) i p areaForm j
  refine h1.trans ((congrArg (0 - ·) (sum_mul_areaForm _)).trans ((zero_sub _).trans
    (neg_eq_zero.2 ?_)))
  have hp := (T.surfaceProduct T').mem_source_index p
  refine Fin.addCases (m := 2) (n := 2) (fun i => ?_) (fun i => ?_) i
  · refine (congrArg (fun c => valueForm c j 1) (T.prod_connection_castAdd T' hp i)).trans ?_
    exact valueForm_productTurn (fun a b => T.connection_swap _ i a b p.1) 0 j
  · refine (congrArg (fun c => valueForm c j 1) (T.prod_connection_natAdd T' hp i)).trans ?_
    exact valueForm_productTurn (fun _ _ => neg_zero.symm) _ j

end FurtherProofs.InstantonKnot
