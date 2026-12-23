/-
Coordinates at a gate seen from the two cells of a walk.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.GateChart

/-!
# Coordinates at a turn of a walk

At a point where a walk turns from one cell into another there are coordinates in which the first
cell is the left half plane and the second the right one.

## Main results

* `FurtherTheory.ColouredRelUnique.Turns.exists_chart`.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {c c' : Fin nV ⊕ Fin nE} {x : F}

/-- **Coordinates at a turn.** -/
theorem Turns.exists_chart (h : Turns G colour c c' x) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm univ ∧ E.target = univ ∧ x ∈ E.source ∧ E x = 0 ∧
      ∀ y ∈ E.source, (y ∈ openCell G c ↔ (E y).re < 0) ∧
        (y ∈ openCell G c' ↔ 0 < (E y).re) := by
  obtain ⟨e, b, k, rfl, -, hc⟩ := h
  obtain ⟨E, hE, hE', hEt, hx, hx0, hside, -⟩ := exists_gateChart (G := G) colour e b k
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨E, hE, hE', hEt, hx, hx0, hside⟩
  · let n : ℂ ≃ₜ ℂ := Homeomorph.neg ℂ
    refine ⟨E.transHomeomorph n, ?_, ?_, ?_, hx, ?_, fun y hy => ?_⟩
    · exact (contDiff_neg.contMDiff).comp_contMDiffOn hE
    · exact (hE'.comp contDiff_neg.contMDiff.contMDiffOn fun z _ => mem_univ _)
    · simp [OpenPartialHomeomorph.transHomeomorph, hEt]
    · show -(E _) = 0
      rw [hx0, neg_zero]
    · show (_ ↔ (-(E y)).re < 0) ∧ (_ ↔ 0 < (-(E y)).re)
      obtain ⟨h1, h2⟩ := hside y hy
      exact ⟨h2.trans (by simp), h1.trans (by simp)⟩

end FurtherTheory.ColouredRelUnique
