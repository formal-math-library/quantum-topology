import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenEquiv
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Admissibility
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.DegreeBound

/-!
# The bounds of the step

For many turns and small translates the windings are admissible at the base point, their torsion
generators stay at bounded levels and the degrees within a torsion part are bounded.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_class_bounds`: the
  three together. -/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer Manifold3 FloerAnalysis

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} (F : WindFrame X d k)

/-- **Admissibility, bounded levels and bounded degrees** of the windings of the first `s + 1`
circles. -/
theorem exists_class_bounds (hd : 0 < d) {s : ℕ} (hs : s + 1 ≤ k) :
    ∃ (B : ℕ) (C : ℤ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1)) (hw.isPreconnected _) F.z
          (hw.z_notMem _)).IsAdmissible ∧
        ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
          (∀ y ∈ part _ x, ∀ v : Fin d → X, SymmetricProductSpace.mk v = (y.1 : _) →
            ∀ t ∈ outerHeights, ∀ j,
              v j = F.dual ⟨s, hs⟩ (F.windAngle (-(N : ℤ)) h ⟨s, hs⟩ t, t) →
                |turns (-(N : ℤ)) t| ≤ B) ∧
          ∀ y ∈ part _ x, ∀ z ∈ part _ x, ∀ m,
            (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1)) (hw.isPreconnected _) F.z
              (hw.z_notMem _)).HasDegreeDifference y z m → |m| ≤ C := by
  obtain ⟨B, N₁, h₁⟩ := F.exists_level_bound hd
  obtain ⟨C, N₂, h₂⟩ := F.exists_degree_bound hd
  refine ⟨B, C, N₁ + N₂ + 1, fun N hN => ?_⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := h₁ N (by omega)
  obtain ⟨δ₂, hδ₂, h₂⟩ := h₂ N (by omega)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hf hw => ⟨hw.isAdmissible hd (by omega) _,
    fun x hx => ⟨fun y hy v hv t ht j hj => ?_, h₂ h (hf.mono (min_le_right _ _)) hw _ x hx⟩⟩⟩
  refine h₁ h (hf.mono (min_le_left _ _)) hw _ y ?_ v hv j ⟨s, hs⟩
    (mem_firstIndices.2 (Nat.lt_succ_self s)) t ?_ hj
  · exact isTorsionAt_of_mem_part hx hy
  · rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
