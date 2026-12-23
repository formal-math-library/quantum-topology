/-
Twin shape of the twin maps of a carried pair.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Isotopy
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Twin

/-!
# Carried pairs have twin shape

The twin maps of a carried pair are built from isotopies, which have twin shape, and passages, by
composition, which keeps it.

* `KhovanovStudies.LasagnaBraid.hasTwinShape_of_isPairCarried`: **twin shape, given the passages.**
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ}

/-- **The twin maps of a carried pair have twin shape** if those of passages have it. -/
theorem hasTwinShape_of_isPairCarried
    (hpass : ∀ {A A' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {u v : Fin A.numCrossings}
      {u' v' : Fin A'.numCrossings} {P : GradedChainMap N A A' 0}
      {P' : GradedChainMap N (switchAt A {u, v}) (switchAt A' {u', v'}) 0},
      TangleMaps.IsTangleMap U m P → TangleMaps.IsTangleMap U m P' →
      LocalMaps.IsPowerNormal 0 P → LocalMaps.IsPowerNormal 0 P' →
      (∀ G : GradedChainMap N A A' 0, TangleMaps.IsTangleMap U m G →
        LocalMaps.IsPowerNormal 0 G → FoamKom.IsHomotopic G P) →
      (∀ G : GradedChainMap N (switchAt A {u, v}) (switchAt A' {u', v'}) 0,
        TangleMaps.IsTangleMap U m G → LocalMaps.IsPowerNormal 0 G →
          FoamKom.IsHomotopic G P') →
      IsPlacedTriangle U m A A' → (v : ℕ) < m → (v' : ℕ) = v → m ≤ (u : ℕ) → m ≤ (u' : ℕ) →
      ((u : ℕ) = m ∧ (u' : ℕ) = m + 2 ∨ (u : ℕ) = m + 2 ∧ (u' : ℕ) = m) →
      (∀ (c : Fin A.numCrossings) (c' : Fin A'.numCrossings), m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
        (c : ℕ) + c' = 2 * m + 2 → A.crossingSign c = A'.crossingSign c') →
      (∀ c₁ c₂ : Fin A.numCrossings, m ≤ (c₁ : ℕ) → m ≤ (c₂ : ℕ) → c₁ ≠ u → c₂ ≠ u →
        A.crossingSign c₁ = A.crossingSign c₂) →
      IsSignedPair A u v → HasTwinShape u v u' v' P P')
    {D D' : DrawnDiagram} {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings}
    {F : GradedChainMap N D D' 0}
    {G : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hFG : IsPairCarried N D D' x y x' y' F G) (h : IsSignedPair D x y) :
    HasTwinShape x y x' y' F G := by
  induction hFG with
  | isotopy hF hG => exact hasTwinShape_of_isTracingMap h hF hG
  | passage h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ =>
    exact hpass h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h
  | comp _ _ hH hK ih ih' =>
    have hs := ih h
    obtain ⟨-, h', -⟩ := id hs
    exact hs.comp (ih' h') hH hK

end KhovanovStudies.LasagnaBraid

end
