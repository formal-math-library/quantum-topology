/-
Maps of lower sides which commute with the flows near the levels.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.LevelFlow

/-!
# Product maps of lower sides

A product map between the lower sides of two cuts is a diffeomorphism between them which
commutes with the flows near the levels.  Above the levels it is not looked at.

## Main definitions

* `HandleCalculus.IsProductMap φ h φ' h' F`: the product maps.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']

/-- The map `F` carries `{h ≤ 0}` diffeomorphically onto `{h' ≤ 0}`, level to level, and commutes
with the flows at short times from the level. -/
structure IsProductMap (φ : ℝ → M → M) (h : M → ℝ) (φ' : ℝ → M' → M') (h' : M' → ℝ)
    (F : M → M') : Prop where
  /-- The map is a local diffeomorphism at the points of the lower side. -/
  isLocalDiffeomorphAt : ∀ x, h x ≤ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ F x
  /-- The map is injective on the lower side. -/
  injOn : InjOn F {x | h x ≤ 0}
  /-- The map covers the lower side. -/
  image_lower : F '' {x | h x ≤ 0} = {x | h' x ≤ 0}
  /-- The level goes to the level. -/
  image_level : F '' {x | h x = 0} = {x | h' x = 0}
  /-- The map commutes with the flows near the level. -/
  exists_flow : ∃ ε > 0, ∀ x t, h x = 0 → |t| < ε → F (φ t x) = φ' t (F x)

end HandleCalculus

end
