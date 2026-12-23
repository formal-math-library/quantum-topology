import Canon.Lemmas.HigherFusion.Ribbon.Framings.UnzipDiagram

/-!
# Straightened frames extend from closed sets of parameters

Over a closed set of parameters let straightened frames of a constructible bundle with a solid
framing be given.  If the solid framing has no folds they extend to all parameters.

## Main results

* `HigherFusion.WalledBundle.FrameData.exists_isStraight`
-/

open Set

noncomputable section

namespace HigherFusion.WalledBundle.FrameData

open Region (face)

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n} {G : B.SolidFraming}

/-- **Straightened frames for a solid framing without folds extend** from a closed set of
parameters. -/
theorem exists_isStraight (hG : G.IsUnfolded) {A : Set P.Point} (hA : IsClosed A)
    {D : B.FrameData} (hD : D.IsStraight G A) :
    ∃ D' : B.FrameData, D'.IsStraight G univ ∧
      ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → D'.frame j w = D.frame j w ∧
        D'.straight j w = D.straight j w ∧ ∀ (i : Fin (n + 1)) (h : i ≤ j), w.2.2 ∈ face i j →
          D'.homotopy i j h w = D.homotopy i j h w := by
  obtain ⟨ψ, Δ, hΔ⟩ := hG.exists_isFaceDiagram
  exact hΔ.exists_isStraight hA hD

end HigherFusion.WalledBundle.FrameData

end
