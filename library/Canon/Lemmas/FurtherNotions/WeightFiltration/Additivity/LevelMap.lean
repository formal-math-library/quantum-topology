/-
Maps of augmented truncated spaces.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.AugmentedSpace

/-!
# Maps of augmented truncated spaces

A map of truncated semi-simplicial spaces over a map `g : Z' → Z` gives maps of the levels of the
augmented spaces.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation.levelMap`
-/

open Topology

noncomputable section

namespace FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation

universe u

variable {m : ℕ} {D D' : TruncatedSpace.{u} m} {Z Z' : Type u} [TopologicalSpace Z]
  [TopologicalSpace Z'] (ε : D.Augmentation Z) (ε' : D'.Augmentation Z')

/-- The **maps of the levels** of augmented spaces: `g` below the levels, and those of `F`. -/
def levelMap (g : C(Z', Z)) (F : ∀ p (hp : p < m), C(D'.obj ⟨p, hp⟩, D.obj ⟨p, hp⟩)) :
    ∀ p, C(ε'.level p, ε.level p)
  | 0 => g
  | p + 1 => ⟨Sigma.map id fun h => F p h.down,
      continuous_sigma fun h => (ε.incl p h.down).continuous.comp (F p h.down).continuous⟩

variable {ε ε'} {g : C(Z', Z)} {F : ∀ p (hp : p < m), C(D'.obj ⟨p, hp⟩, D.obj ⟨p, hp⟩)}

/-- The maps of the levels commute with the faces when the given maps do so. -/
theorem levelMap_face
    (hF : ∀ p (hp : p + 1 < m) i x, F p (Nat.lt_of_succ_lt hp) (D'.face p hp i x) =
      D.face p hp i (F (p + 1) hp x))
    (hg : ∀ h x, g (ε'.toFun h x) = ε.toFun h (F 0 h x)) :
    ∀ p i x, ε.levelMap ε' g F p (ε'.face p i x) = ε.face p i (ε.levelMap ε' g F (p + 1) x)
  | 0, _, x => hg x.1.down x.2
  | p + 1, i, x => congrArg (ε.incl p _) (hF p x.1.down i x.2)

/-- The maps of the levels are embeddings when the given maps are. -/
theorem isEmbedding_levelMap (hg : IsEmbedding g) (hF : ∀ p hp, IsEmbedding (F p hp)) :
    ∀ p, IsEmbedding (ε.levelMap ε' g F p)
  | 0 => hg
  | p + 1 => (isEmbedding_sigmaMap (σ := fun h : PLift (p < m) => D'.obj ⟨p, h.down⟩)
      (τ := fun h : PLift (p < m) => D.obj ⟨p, h.down⟩) (f₂ := fun h => F p h.down)
      Function.injective_id).2 fun h => hF p h.down

end FurtherNotions.WeightFiltration.TruncatedSpace.Augmentation
