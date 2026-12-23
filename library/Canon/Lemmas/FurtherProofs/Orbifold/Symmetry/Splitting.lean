/-
Commuting automorphisms of order two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerOver

/-!
# Splittings of bundles of quaternion algebras

Two commuting automorphisms of order two which are different at each point split the imaginary part
of a bundle of quaternion algebras into three lines.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplitting F A B`
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}

/-- The automorphisms `A` and `B` of the bundle `F` have order two and commute, and at each point
they and their product are different from the identity. -/
structure QuaternionBundle.IsSplitting (F : QuaternionBundle T) (A B : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :
    Prop where
  mem_left : A ∈ F.automorphisms
  mem_right : B ∈ F.automorphisms
  mul_self_left : A * A = 1
  mul_self_right : B * B = 1
  mul_comm : A * B = B * A
  ne_left (x : M) : A x ≠ 1
  ne_right (x : M) : B x ≠ 1
  ne (x : M) : A x ≠ B x

end FurtherProofs.Orbifold
