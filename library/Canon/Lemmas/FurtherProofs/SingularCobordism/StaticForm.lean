/-
Two-forms which are the same at all times.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.IdentifiedForm

/-!
# Two-forms which are the same at all times

A four-orbifold lies over the cylinder of a three-manifold, and a two-form on this cylinder is the
same at all times.  Then its components do not change along an identification of the orbifold with
itself which moves the time by a constant.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsFormOver.apply_eq`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (fieldForm productMatrix symbolMatrix)

private theorem eq_of_productMatrix_eq {v w : PiLp 2 fun _ : Fin 3 => ℝ}
    (h : productMatrix (fieldForm v) = productMatrix (fieldForm w)) : v = w :=
  PiLp.ext fun i => by
    simpa [productMatrix, symbolMatrix, Matrix.one_apply, fieldForm]
      using congrFun (congrFun h i.succ) 0

/-- **The components of a two-form** which is the same at all times do not change if the time is
moved by a constant. -/
theorem MetricFrame.IsFormOver.apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*}
    [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] {T : MetricFrame I X 4}
    {S : InstantonKnot.MetricFrame J M 3} {B : ℝ × M → Matrix (Fin 4) (Fin 4) ℝ} {r : X → ℝ × M}
    {w : X → PiLp 2 fun _ : Fin 3 => ℝ} {O : Set X} (h : T.IsFormOver S.cylinder B r w O)
    (hr : ∀ y ∈ (regular : Set (Cover I X)), MDifferentiableAt I (𝓘(ℝ, ℝ).prod J) (r ∘ proj) y)
    {c : ℝ} (hB : ∀ x ∈ O, B ((r x).1 + c, (r x).2) = B (r x)) {j : OpenPartialHomeomorph X X}
    (hj : T.IsIdentification T j) (hjr : ∀ x ∈ j.source, r (j x) = ((r x).1 + c, (r x).2)) {x : X}
    (hx : x ∈ j.source) (hxO : x ∈ O) (hjx : j x ∈ O)
    (hxr : lift x ∈ (regular : Set (Cover I X))) : w (j x) = w x := by
  have h1 := h.of_isIdentification hr hj hjr _ hxr (by rw [proj_lift]; exact ⟨hx, hjx⟩)
  have h2 := h.translate hr hB _ hxr (by rwa [proj_lift])
  have h3 := h1.trans h2.symm
  rw [proj_lift] at h3
  exact eq_of_productMatrix_eq h3

end FurtherProofs.Orbifold
