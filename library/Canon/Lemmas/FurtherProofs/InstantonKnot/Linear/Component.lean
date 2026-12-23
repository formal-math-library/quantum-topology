/-
Sections as the first component of the values of the deformation operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# The first component of the values

The values of the operator `(d*, d⁺)` consist of a function and a self-dual form.  The inclusion of
the functions is parallel.

## Main definition

* `FurtherProofs.InstantonKnot.valueComponent`: the inclusions of the components.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isParallel_valueComponent`: the first one is parallel.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (V) in
/-- The inclusion of the `i`-th component. -/
def valueComponent (i : Fin 4) : V →L[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  ContinuousLinearMap.adjoint (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => V) i)

theorem inner_valueComponent (i : Fin 4) (p : V) (a : PiLp 2 fun _ : Fin 4 => V) :
    ⟪valueComponent V i p, a⟫ = ⟪p, a i⟫ :=
  ContinuousLinearMap.adjoint_inner_left (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => V) i) a p

theorem valueComponent_apply (i j : Fin 4) (p : V) :
    valueComponent V i p j = if j = i then p else 0 := ext_inner_right ℝ fun q => by
  have h := inner_valueComponent i p (WithLp.toLp 2 (Pi.single j q))
  rw [PiLp.inner_apply] at h
  split_ifs with hij
  · simpa [hij, Pi.single_apply, apply_ite (inner ℝ _)] using h
  · simpa [hij, Ne.symm hij, Pi.single_apply, apply_ite (inner ℝ _)] using h

theorem norm_valueComponent (i : Fin 4) (p : V) : ‖valueComponent V i p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp [PiLp.norm_sq_eq_of_L2, valueComponent_apply, apply_ite norm]

/-- **Functions as values** of the operator `(d*, d⁺)`. -/
theorem MetricBundle.isParallel_valueComponent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    (F : MetricBundle T V) : IsParallel F F.values (valueComponent V 0).toLinearMap :=
  IsParallel.adjoint (L := PiLp.proj 2 (fun _ : Fin 4 => V) 0) F.isParallel_values_proj

end FurtherProofs.InstantonKnot
