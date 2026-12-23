/-
Nice bordered diagrams by fingers.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Admissible
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Niceness
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Represents
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Reversed

/-!
# Nice bordered diagrams

Fingers of the β-circles across the α-curves, and no handleslides, make a bordered diagram nice: the
β-circles are a stage on the capped surface, and the diagram of a stage of bigons and squares is
nice and admissible.

## Main results

* `FurtherProofs.BorderedNice.exists_isFreeSystem`: fingers lead to a nice diagram.
* `FurtherProofs.BorderedNice.exists_isNiceBordered`: nice diagrams of a bordered manifold.
-/

open scoped Manifold ContDiff
open BorderedFloer

noncomputable section

namespace FurtherProofs.BorderedNice

universe u

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z)

/-- **Fingers of the β-circles lead to a nice admissible diagram**, if the boundary is not a sphere.
Any diagram of the reversed pointed matched circle serves as the cap. -/
theorem exists_isFreeSystem (hk : 0 < k) :
    ∃ (γ : Fin C.genus → Circle → Capped C H) (b : Fin H.genus → Circle → Capped C H)
      (hb : IsFreeSystem γ (betaFamily C H) b),
      hb.bordered.IsAdmissible ∧ Gluing.IsNiceBordered hb.bordered := by
  obtain ⟨γ, hγ⟩ := exists_isCapSystem C H hk
  obtain ⟨b₁, hb₁, hc⟩ := (isFreeSystem_betaFamily hγ).exists_isCrossed
  obtain ⟨n, w, ρ, h₁⟩ := hb₁.exists_isBased hc
  obtain ⟨b₂, h₂, hp₂⟩ := h₁.exists_isPolygonal
  obtain ⟨b₃, h₃, hp₃, G, hG⟩ := h₂.exists_half_le_two hp₂
  exact ⟨γ, b₃, h₃.isFreeSystem, h₃.isAdmissible_bordered G hp₃ hG,
    h₃.isNiceBordered_bordered G hp₃ hG⟩

variable {H}

/-- A bordered manifold with a diagram has a nice admissible one, if its boundary is not a
sphere. -/
theorem exists_isNiceBordered (hk : 0 < k) {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {ψ : Z.Surface → M} (hH : H.Represents o ψ) :
    ∃ H' : AnalyticBorderedDiagram Z,
      H'.Represents o ψ ∧ H'.IsAdmissible ∧ Gluing.IsNiceBordered H' ∧ 1 ≤ H'.genus := by
  obtain ⟨C⟩ := nonempty_reverse hH.1
  obtain ⟨γ, b, hb, ha, hn⟩ := exists_isFreeSystem C H hk
  exact ⟨_, represents_bordered hb hH, ha, hn, hk.trans_le (Nat.le_add_right k _)⟩

end FurtherProofs.BorderedNice

end
