/-
Bounds of the levels and degrees on the torsion parts of windings.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ClassBounds
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Windings

/-!
# Bounds of the torsion parts

For many turns the torsion generators of a winding stay at bounded levels, and the degrees on a
torsion part are bounded, far below the number of turns.

## Main results

* `FloerTheory.TwistedInfinity.exists_partBounds`
-/

open scoped Manifold ContDiff
open HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k) (hd : 0 < d)

/-- **Bounds of the torsion parts** of the windings, in the form that a step takes. -/
theorem exists_partBounds (A : Finset (Fin k)) (i : Fin k) (hi : i ∈ A) :
    ∃ (B : ℕ) (C : ℤ), HoldsForWindings F fun N h hw =>
      (B : ℤ) + 1 < N - 1 ∧ C + 3 * F.tipBound i B < N - 1 ∧
        ∀ x, IsTorsionAt (windDiagram hd A hw) x →
          (∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
            ∀ t ∈ outerHeights, ∀ j, v j = F.dual i (F.windAngle (-(N : ℤ)) h i t, t) →
              |turns (-(N : ℤ)) t| ≤ B) ∧
          ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
            (windDiagram hd A hw).HasDegreeDifference y z m → |m| ≤ C := by
  obtain ⟨B, N₁, h₁⟩ := F.exists_level_bound hd
  obtain ⟨C, N₂, h₂⟩ := F.exists_degree_bound hd
  refine ⟨B, C, N₁ + N₂ + (B + 3) + (C + 3 * F.tipBound i B + 2).toNat, fun N hN => ?_⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ N (by omega)
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ N (by omega)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hf hw => ⟨by omega, by omega, fun x hx =>
    ⟨fun y hy v hv t ht j hj => ?_, h₂ h (hf.mono (min_le_right _ _)) hw _ x hx⟩⟩⟩
  refine h₁ h (hf.mono (min_le_left _ _)) hw _ y (isTorsionAt_of_mem_part hx hy) v hv j i hi t ?_ hj
  rw [abs_lt]
  constructor <;> linarith [ht.1, ht.2]

end FloerTheory.TwistedInfinity

end
