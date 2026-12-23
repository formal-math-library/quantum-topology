/-
Functions and one-forms on orbifolds of dimension three are natural.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderSlices
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host

/-!
# Functions and one-forms are natural

A function and a one-form on an orbifold of dimension three are a section of a bundle of
quaternions.  An embedding which keeps the orientation is covered by an isomorphism of these
bundles.  On the cylinder it is that of the self-dual two-forms.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsPositive.exists_isCovered_formAlgebra`.
-/

open scoped Manifold ContDiff Quaternion
open Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (cylinderTurn polarTurn polarTurn_mul)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']

/-- **Functions and one-forms are natural** for maps which keep the orientation. -/
theorem MetricFrame.IsPositive.exists_isCovered_formAlgebra [I'.Boundaryless]
    {T' : MetricFrame I' X' 3} {T : MetricFrame I X 3} {j : OpenPartialHomeomorph X' X}
    (h : T'.IsPositive T j) : ∃ U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
      (∀ x p q, U x (p * q) = U x p * U x q) ∧
      T'.formAlgebra.IsCovered T.formAlgebra.toMetricBundle j U ∧ ∀ x ∈ j.source, ∀ t : ℝ,
        T'.cylinder.IsFormMapAt T.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) (t, x)
          (U x) := by
  have h0 (x : X') : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, x ∈ j.source →
      ∃ e, OrbifoldSpace.IsLift j x e ∧ T'.cover.derivMatrix T.cover e (lift x) = A := by
    by_cases hx : x ∈ j.source
    · obtain ⟨e, he, -⟩ := h x hx
      exact ⟨_, fun _ => ⟨e, he, rfl⟩⟩
    · exact ⟨1, fun h1 => (hx h1).elim⟩
  choose A hA using h0
  have h1 (p : ℝ × X') (hp : p.2 ∈ j.source) : ∃ e,
      OrbifoldSpace.IsLift ((OpenPartialHomeomorph.refl ℝ).prod j) p e ∧
        T'.cylinder.cover.derivMatrix T.cylinder.cover e (lift p) = cylinderTurn (A p.2) := by
    obtain ⟨e, he, h1⟩ := hA p.2 hp
    refine ⟨_, he.prod contDiffOn_id contDiffOn_id trivial, ?_⟩
    exact (InstantonKnot.MetricFrame.derivMatrix_prodMap T'.cover T.cover (p := (p.1, lift p.2))
      ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp))).trans (congrArg _ h1)
  refine ⟨fun x => polarTurn (cylinderTurn (A x)), fun x => polarTurn_mul _, .of_cylinder ?_,
    fun x hx t => ?_⟩
  · have h2 := (h.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ =>
      one_pos.trans_eq (deriv_id t).symm).isCovered_polarTurn fun p hp => h1 p hp.2
    have h3 := T'.agreesAlong_cylinder.isCovered.trans
      (h2.trans T.agreesAlong_cylinder.symm.isCovered)
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl,
      OpenPartialHomeomorph.refl_trans] at h3
    exact h3.congr fun p _ => rfl
  · obtain ⟨e, he, h2⟩ := h1 (t, x) hx
    exact ⟨e, he, congrArg polarTurn h2.symm⟩

end FurtherProofs.Orbifold
