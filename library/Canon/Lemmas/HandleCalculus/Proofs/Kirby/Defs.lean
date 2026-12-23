/-
Maps between the levels of nodes with their framed circles.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelCopy

/-!
# Comparing nodes of two four-manifolds

Two nodes, of possibly different four-manifolds, are compared by an orientation preserving
diffeomorphism of their oriented levels which carries the framed cores of the tubes to one
another.

## Main definitions

* `HandleCalculus.IsLevelMap`: the levels with the framed cores correspond.
* `HandleCalculus.HaveSameHandles`: the tubes differ by isotopies and parameters.
* `HandleCalculus.AreSlideRelated`: the levels with the framed cores correspond, possibly after
  one slide.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']

/-- An orientation preserving diffeomorphism of the levels carries the framed cores of the tubes
of `N` to those of `N'`. -/
def IsLevelMap (N : Cerf.Node M) (o : Manifold.Orientation (𝓡 4) M) (N' : Cerf.Node M')
    (o' : Manifold.Orientation (𝓡 4) M') : Prop :=
  ∃ (Y Y' : ClosedOrientedManifold 3) (j : Y.carrier → M) (j' : Y'.carrier → M')
    (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) (e : Fin N.count ≃ Fin N'.count)
    (T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier),
    IsLevelCopy N o Y j ∧ IsLevelCopy N' o' Y' j' ∧
      (Manifold.Orientation.ofOther Y.orientation).Preserves
        (Manifold.Orientation.ofOther Y'.orientation) φ ∧
      (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) ∧
      ∀ i t, tangentMap (𝓡 3) (𝓡 4) j' (tangentMap (𝓡 3) (𝓡 3) φ (T i t)) =
        nodeBand N' (e i) t

/-- The nodes differ by isotopies and changes of parameters of their tubes. -/
def HaveSameHandles (N N' : Cerf.Node M) : Prop :=
  Relation.EqvGen (fun A B : Cerf.Node M =>
    A.IsRegular ∧ B.IsRegular ∧ (A.IsTubeIsotopy B ∨ A.IsReparam B)) N N'

/-- The levels with the framed cores correspond, possibly after one slide of a tube of `N`, in
either direction, up to isotopies and changes of parameters. -/
def AreSlideRelated (N : Cerf.Node M) (o : Manifold.Orientation (𝓡 4) M) (N' : Cerf.Node M')
    (o' : Manifold.Orientation (𝓡 4) M') : Prop :=
  ∃ N₁ N₂ N₃ : Cerf.Node M, HaveSameHandles N N₁ ∧ N₁.IsRegular ∧ N₂.IsRegular ∧
    (N₂ = N₁ ∨ N₁.IsSlide N₂ ∨ N₂.IsSlide N₁) ∧ HaveSameHandles N₂ N₃ ∧
      IsLevelMap N₃ o N' o'

end HandleCalculus

end
