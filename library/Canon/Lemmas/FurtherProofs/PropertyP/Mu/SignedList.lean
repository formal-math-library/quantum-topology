/-
Complete lists of solutions with insertions and their relative signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Insertion
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative

/-!
# Complete lists of solutions with insertions

Where the linearised equation is not almost complex linear, as for terms of the slices on the whole
ends, a solution has no sign of its own, but two solutions have a relative sign.  A complete list of
solutions is regular, and its signs give the relative signs.

## Main definition

* `FurtherProofs.PropertyP.IsSignedList he P C A₀ B y ε`: the list `(B k, y k)` with the signs
  `ε k`.
-/

open scoped Manifold ContDiff ENNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ Φ α : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]

/-- The pairs `(B k, y k)` are the solutions near `A₀` with insertions, each up to gauge
transformations.  They are regular, and the relative sign of the linearised problems at two of them
is the product of their signs `ε`. -/
structure IsSignedList (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (C : Insertions e G ι κ Φ) (A₀ : Fin 4 → M → ℍ[ℝ]) (B : α → Fin 4 → M → ℍ[ℝ]) (y : α → ι → M)
    (ε : α → ℤ) : Prop where
  mem (k : α) : (B k, y k) ∈ insertionsNear he P C A₀
  isRegularInsertion (k : α) : IsRegularInsertion he P C (B k) (y k)
  existsUnique {z : (Fin 4 → M → ℍ[ℝ]) × (ι → M)} : z ∈ insertionsNear he P C A₀ →
    ∃! k, IsGaugeEquivalent e q z.1 (B k) ∧ z.2 = y k
  relSign_eq (k m : α) {D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {l l' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ} :
    IsInsertionLinearization P C (B k) (y k) D l → IsInsertionLinearization P C (B m) (y m) D' l' →
      relSign (border D l (C.derivPoints q (B k) (y k)))
        (border D' l' (C.derivPoints q (B m) (y m))) = ε k * ε m

end FurtherProofs.PropertyP
