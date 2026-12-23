/-
Coordinates off two circles of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Transport
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Canon.Lemmas.FurtherProofs.SplitCircles.Sheet

/-!
# Split circles in an orbifold

Let the regular part of an orbifold of dimension three be a torus times the line, without the
boundaries of discs in a row, and let its bundle be flat.  The connections of the bundle are those
of the space of the coordinates.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit F D q U`: the coordinates `q` with the gauges
  `U`.
* `FurtherProofs.SplitCircles.angleTransport`: the transport along the first angle.
* `FurtherProofs.Orbifold.SliceTerm.IsDiscTerm S q U ψ`: perturbations by the holonomies through
  the discs.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

/-- The transport along the first angle, from the angle zero on. -/
def SplitCircles.angleTransport (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]) (x : ℝ × ℝ) : ℝ → ℍ[ℝ] :=
  PropertyP.transport fun s => A (s, x) (1, 0)

namespace Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3}

/-- The map `q` gives coordinates of the regular part: two angles and a height.  After a turn of the
first angle the gauges `U` repeat over `D`, and up to `i` elsewhere.  After a turn of the second
angle they repeat up to `j`. -/
structure QuaternionBundle.IsSplit (F : QuaternionBundle T) (D : Set (ℝ × ℝ))
    (q : ℝ × ℝ × ℝ → RegularPart I X) (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop
    extends F.onRegular.IsFlatSheet (wide D) q U where
  exists_eq (x : RegularPart I X) : ∃ p ∈ wide D, q p = x
  eq_iff {p p' : ℝ × ℝ × ℝ} : p ∈ wide D → p' ∈ wide D →
    (q p = q p' ↔ ∃ k l : ℤ, p' = p + (k * (2 * Real.pi), l * (2 * Real.pi), 0))
  apply_add_of_mem {t : ℝ} {x : ℝ × ℝ} (a : ℍ[ℝ]) : x ∈ D → U (t + 2 * Real.pi, x) a = U (t, x) a
  apply_add_of_notMem {t : ℝ} {x : ℝ × ℝ} (a : ℍ[ℝ]) : x ∉ closure D →
    U (t + 2 * Real.pi, x) a = star ⟨0, 1, 0, 0⟩ * U (t, x) a * ⟨0, 1, 0, 0⟩
  apply_turn {t y z : ℝ} (a : ℍ[ℝ]) : (t, y, z) ∈ wide D →
    U (t, y + 2 * Real.pi, z) a = star ⟨0, 0, 1, 0⟩ * U (t, y, z) a * ⟨0, 0, 1, 0⟩
  /-- The coordinates have the orientation of the frame. -/
  det_pos {p : ℝ × ℝ × ℝ} : p ∈ wide D → 0 < Matrix.det (.of fun i j : Fin 3 =>
    T.onRegular.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p
      (![(1, 0, 0), (0, 1, 0), (0, 0, 1)] j)))
  /-- Near the other circles the coordinates are not too short. -/
  abs_coeff_le {C : Set (ℝ × ℝ)} : IsCompact C → ∃ M, ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x ∈ C, ∀ i,
    ∀ v : ℝ × ℝ × ℝ, |T.onRegular.coeff i (q (t, x)) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q (t, x) v)| ≤
      M * ((√t)⁻¹ + (√(2 * Real.pi - t))⁻¹) * ‖v‖

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- The gradient of the perturbation `S` is given by the holonomies through the discs, with the
weight `ψ`. -/
def SliceTerm.IsDiscTerm {F : QuaternionBundle T} (S : SliceTerm F)
    (q : ℝ × ℝ × ℝ → RegularPart I X) (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∀ A, F.IsConnection A → ∀ t ∈ Ioo 0 (2 * Real.pi), ∀ x,
    (∀ v, T.onRegular.pullArea q U (S.toFun A ∘ val) (t, x) (1, 0) (0, v) = 0) ∧
    let u := angleTransport (T.onRegular.pullForm q U (A ∘ val)) x
    T.onRegular.pullArea q U (S.toFun A ∘ val) (t, x) (0, 1, 0) (0, 0, 1) =
      -(ψ x • (u t * u (2 * Real.pi) * star (u t)).im)

end Orbifold

end FurtherProofs
