/-
The coordinates of a tube and twists along it.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.CoreGeneralPosition

/-!
# The coordinates of a tube and twists along it

The tube of a knot gives coordinates of a solid torus, in which twisted fields have explicit values.

* `FurtherTheory.ChargeChern.coordinates_of_tube`: the coordinates.
* `FurtherTheory.ChargeChern.isTwistOn_univ_iff`: the values of a twisted field.
-/

universe u

open scoped Manifold ContDiff
open Set Manifold3.IsChargeStructure

namespace FurtherTheory.ChargeChern

section Tube

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {l : Knot.Link (𝓡 3) M 1} {V : ℝ × ℂ → M}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- A tube of a knot gives coordinates of a solid torus about the knot. -/
theorem coordinates_of_tube (T : Knot.Tube l) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) ∧
      ∀ p q, T 0 p = T 0 q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi) :=
  ⟨T.isLocalDiffeomorphAt_self 0, fun p q => by
    rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, T.apply_eq_iff]
    simp⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A field twisted along a knot, in the coordinates of a tube. -/
theorem isTwistOn_univ_iff (T : Knot.Tube l) :
    IsTwistOn univ T u v ↔
      (∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        u (T 0 (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (θ, w) (-1, 0) ∧
        v (T 0 (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (θ, w)
          (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)) ∧
      ∀ x, (∀ p, ‖p.2‖ ≤ 1 → T 0 p ≠ x) → v x = u x := by
  have hmem : ∀ x, x ∉ T.closedTube ↔ ∀ p, ‖p.2‖ ≤ 1 → T 0 p ≠ x := fun x => by
    simp [Knot.Tube.closedTube]
  unfold IsTwistOn
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, interior_univ]
  simp only [subset_univ, true_and, mem_univ, forall_const, hmem]

end Tube

end FurtherTheory.ChargeChern
