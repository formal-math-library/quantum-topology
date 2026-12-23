import Canon.Lemmas.ComplementaryLemmas.ActionBar
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.HoPullbackStrictSquares

/-!
# Closed cells glue when all cells do

Let a map `u : U ⟶ X` of (n+k)-uple simplicial spaces be given, and a square of multi-indices of
length `n`.  If the levels of `U` and `X` over the square, with any entries in the first `k`
directions, form strict pullback squares, then so do the levels of the closed cells: the cells of
`U` on the faces and the paths glue along with the cells.

## Main definition and result

* `HigherCat.NUpleSimplicialSpace.GluesOver`: the condition on an (n+k)-uple simplicial space.
* `HigherCat.NUpleSimplicialSpace.isPullback_relLooping`: closed cells glue.
-/

universe u

open CategoryTheory MonoidalCategory Opposite Limits

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {K K₁ K₂ K₀ : (Fin n → SimplexCategory)ᵒᵖ} (a₁ : K ⟶ K₁) (a₂ : K ⟶ K₂)
  (b₁ : K₁ ⟶ K₀) (b₂ : K₂ ⟶ K₀)

/-- An (n+k)-uple simplicial space glues over a square of multi-indices of length `n` if it sends
the square to a pullback square, with any fixed entries in the first `k` directions. -/
def GluesOver : (k : ℕ) → NUpleSimplicialSpace.{u} (n + k) → Prop
  | 0, Z => IsPullback (Z.map a₁) (Z.map a₂) (Z.map b₁) (Z.map b₂)
  | k + 1, Z => ∀ m, GluesOver k (Z.curry.obj m)

variable {a₁ a₂ b₁ b₂} {k : ℕ}

/-- Levelwise homotopy fibre products glue when their factors do. -/
theorem GluesOver.hoPullbackFunctor {A B C : NUpleSimplicialSpace.{u} (n + k)} (f : A ⟶ C)
    (g : B ⟶ C) (hA : GluesOver a₁ a₂ b₁ b₂ k A) (hB : GluesOver a₁ a₂ b₁ b₂ k B)
    (hC : GluesOver a₁ a₂ b₁ b₂ k C) : GluesOver a₁ a₂ b₁ b₂ k (hoPullbackFunctor f g) := by
  induction k with
  | zero =>
    exact hoPullback.isPullback_map (f.naturality a₁).symm (g.naturality a₁).symm
      (f.naturality a₂).symm (g.naturality a₂).symm (f.naturality b₁).symm (g.naturality b₁).symm
      (f.naturality b₂).symm (g.naturality b₂).symm hA hC hB
  | succ k ih => exact fun m => ih ((curryMap f).app m) ((curryMap g).app m) (hA m) (hB m) (hC m)

/-- Products glue when their factors do. -/
theorem GluesOver.tensor {A B : NUpleSimplicialSpace.{u} (n + k)}
    (hA : GluesOver a₁ a₂ b₁ b₂ k A) (hB : GluesOver a₁ a₂ b₁ b₂ k B) :
    GluesOver a₁ a₂ b₁ b₂ k (A ⊗ B) := by
  induction k with
  | zero => exact ComplementaryLemmas.isPullback_tensorHom hA hB
  | succ k ih => exact fun m => ih (hA m) (hB m)

/-- **Closed cells glue when all cells do.** -/
theorem isPullback_relLooping {U X : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X)
    (hU : GluesOver a₁ a₂ b₁ b₂ k U) (hX : GluesOver a₁ a₂ b₁ b₂ k X) :
    IsPullback ((relLooping k u).map a₁) ((relLooping k u).map a₂) ((relLooping k u).map b₁)
      ((relLooping k u).map b₂) := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    exact ih (relUnit u) (hU _)
      (.hoPullbackFunctor _ _ (hX _) ((hU _).tensor (hU _)) ((hX _).tensor (hX _)))

end HigherCat.NUpleSimplicialSpace
