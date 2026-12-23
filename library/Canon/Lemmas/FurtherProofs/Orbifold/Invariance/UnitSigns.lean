/-
The signs of regular solutions are one or minus one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySigns

/-!
# Signs of regular solutions

## Main result

* `FurtherProofs.Orbifold.Family.Signs.abs_sgn_eq_one`: the signs of regular solutions are `1` or
  `-1`.
-/

open scoped Manifold
open MeasureTheory
open FurtherProofs.InstantonKnot (corner_bordered isInvertible_bordered)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]

/-- **The signs of regular solutions** are `1` or `-1`. -/
theorem Family.Signs.abs_sgn_eq_one {P : Family F Λ} {S : Set (M → FormSpace)}
    (o : P.Signs S) {z : Λ × (M → FormSpace)} (hz : z.2 ∈ S) (hA : F.theory.IsField z.2)
    (hr : (P.problem fun _ _ => ()).IsRegular z) :
    |o.sgn z ((P.problem fun _ _ => ()).linearization z)| = 1 := by
  obtain ⟨L, hL, hi⟩ := hr
  have h1 : o.sgn z L = o.signOf (⟨z, hz⟩ : T.FieldSpace {z : Λ × (M → FormSpace) | z.2 ∈ S}) L :=
    dif_pos hz
  rw [hL.linearization_eq, h1]
  exact (abs_eq zero_le_one).2 (o.sign_eq_one_or
    ((corner_bordered L).trans (fst_comp_eq_fieldOperator hL hA)) (isInvertible_bordered hi))

end FurtherProofs.Orbifold
