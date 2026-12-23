/-
Isotopies which keep the tori of an excision, the link and the curve.
-/
import Canon.TopologicalTheories.Excision.Setting

/-!
# Isotopies off the tori of an excision

The bifolds in normal coordinates on both sides of an excision are isomorphic off the tori, up to
isotopies of this kind.

## Main definition

* `FarTopology.Excision.TorusExcision.IsIsotopy D h`: isotopies which keep the points near the tori.
-/

open scoped Manifold ContDiff
open Set

namespace FarTopology.Excision.TorusExcision

/-- The isotopy `h` keeps the points of the link and of the curve, and those near the tori.  It does
not move at negative times and after the time one. -/
structure IsIsotopy {X X' : TwistedLink} (D : TorusExcision X X')
    (h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.Y => h q.1 q.2
  exists_isOpen : ∃ U, IsOpen U ∧ D.tori ⊆ U ∧ ∀ t, ∀ p ∈ X.link ∪ X.curve ∪ U, h t p = p
  apply_of_nonpos (t : ℝ) : t ≤ 0 → ∀ p, h t p = p
  eq_of_one_le (t : ℝ) : 1 ≤ t → h t = h 1

end FarTopology.Excision.TorusExcision
