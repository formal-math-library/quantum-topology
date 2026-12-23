/-
Structures that are their own opposites on manifolds without boundary.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless

/-!
# Independent fields

On a manifold without boundary a field that belongs to a pair of independent fields is turned to
its negative in the planes that they span, so its structure is its own opposite.

## Main results

* `FurtherTheory.ChargeChern.conj_mk_eq_self`: the structure of such a field.
* `FurtherTheory.ChargeChern.exists_conj_eq_self_euclideanSpace`,
  `FurtherTheory.ChargeChern.exists_conj_eq_self_torus`: Euclidean space and the 2-torus.
-/

open scoped Manifold ContDiff
open Set SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace.MetrizableSpace M] [BoundarylessManifold I M]

/-- A field that is independent of another one everywhere represents its own opposite. -/
theorem conj_mk_eq_self {u w : ∀ x : M, TangentSpace I x} (hu : IsRelativeVectorField I u)
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M))
    (h : ∀ (x : M) (a b : ℝ), a • u x + b • w x = 0 → a = 0 ∧ b = 0) :
    (SmoothEulerStructure.mk u hu).conj = SmoothEulerStructure.mk u hu := by
  rw [conj_mk_eq_mk_neg hu]
  refine Quotient.sound fun _ => ⟨fun t x => -Real.cos (Real.pi * t) • u x +
    Real.sin (Real.pi * t) • w x, (Manifold.continuous_tangent_smul_add_smul
      (p := fun z : ℝ × M => z.2) (hu.1.comp continuous_snd) (hw.comp continuous_snd)
      (by fun_prop) (by fun_prop)).continuousOn, fun t _ x _ => ⟨fun h0 => ?_, fun hx => ?_⟩,
    fun x _ => ⟨by simp, by simp⟩⟩
  · obtain ⟨h1, h2⟩ := h x _ _ h0
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [h2, neg_eq_zero.1 h1] at h3
    norm_num at h3
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- Euclidean space has a structure that is its own opposite. -/
theorem exists_conj_eq_self_euclideanSpace :
    ∃ τ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3)), τ.conj = τ := by
  have hc : ∀ v : EuclideanSpace ℝ (Fin 3), Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      (⟨x, v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun v =>
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (f := fun x : EuclideanSpace ℝ (Fin 3) => (x, v)) (by fun_prop)
  have h01 : ∀ a b : ℝ, a • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
      b • EuclideanSpace.single 1 1 = 0 → a = 0 ∧ b = 0 := fun a b h =>
    ⟨by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h,
      by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h⟩
  refine ⟨_, conj_mk_eq_self (u := fun _ => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (w := fun _ => (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))
    ⟨hc _, fun x h0 => ?_, fun x hx => ?_⟩ (hc _) fun x => h01⟩
  · have h0' : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = 0 := h0
    exact one_ne_zero (h01 1 0 (by rw [h0', smul_zero, zero_smul, add_zero])).1
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- The 2-torus has a structure that is its own opposite. -/
theorem exists_conj_eq_self_torus :
    ∃ τ : SmoothEulerStructure ((𝓡 1).prod (𝓡 1)) (Circle × Circle), τ.conj = τ := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let v : GroupLieAlgebra ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
    ((e, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  let w : GroupLieAlgebra ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
    ((0, e) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  have hvw : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have h' : a • ((e, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) +
        b • (0, e) = 0 := h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => z.1 0) h'
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => z.2 0) h'
    exact ⟨by simpa [e] using h1, by simpa [e] using h2⟩
  have hne : ∀ a b : ℝ, a • v + b • w ≠ 0 → ∀ x : Circle × Circle,
      a • mulInvariantVectorField v x + b • mulInvariantVectorField w x ≠ 0 := fun a b h x => by
    rw [← Manifold.mulInvariantVectorField_smul_add_smul]
    exact Manifold.mulInvariantVectorField_ne_zero h x
  refine ⟨_, conj_mk_eq_self (u := mulInvariantVectorField v) (w := mulInvariantVectorField w)
    ⟨Manifold.continuous_mulInvariantVectorField v,
      Manifold.mulInvariantVectorField_ne_zero fun h0 => ?_, fun x hx => ?_⟩
    (Manifold.continuous_mulInvariantVectorField w) fun x a b h => ?_⟩
  · exact one_ne_zero (hvw 1 0 (by rw [h0, smul_zero, zero_smul, add_zero])).1
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · by_contra hab
    exact hne a b (fun h0 => hab (hvw a b h0)) x h

end FurtherTheory.ChargeChern
