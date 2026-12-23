/-
Orientations at a part of the fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Turn

/-!
# Orientations at a part of the fields

* `FurtherProofs.InstantonKnot.Problem.Signs.mono`: the orientations of a problem at a part of the
  fields.
* `FurtherProofs.InstantonKnot.Problem.Signs.sgn_mono`: the signs there.
-/

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

namespace Problem.Signs

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Φ Ψ : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ]
  {P : Problem 𝒯 Λ Φ} {K K' : Set (Λ × (M → V))}

/-- The orientations at the fields of a part of `K`. -/
def mono (o : P.Signs K) (h : K' ⊆ K) : P.Signs K' :=
  o.comap (f := fun z : T.FieldSpace K' => (⟨z.1, h z.2⟩ : T.FieldSpace K))
    (Isometry.continuous fun _ _ => rfl)

theorem sgn_mono [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Ψ] (o : P.Signs K) (h : K' ⊆ K)
    {z : Λ × (M → V)} (hz : z ∈ K') (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Ψ) :
    (o.mono h).sgn z L = o.sgn z L := by
  rw [sgn, sgn, dif_pos hz, dif_pos (h hz)]
  rfl

end Problem.Signs

end FurtherProofs.InstantonKnot
