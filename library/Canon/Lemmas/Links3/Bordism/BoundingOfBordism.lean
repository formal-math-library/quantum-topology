/-
A bordism from the empty manifold as a bounding manifold.
-/
import Canon.Bordism.Signature
import Canon.Bordism.Empty
import Canon.Manifold.Orientation.ModelChange

/-!
# Bordisms from the empty manifold as bounding manifolds

A bordism from the empty manifold to `N` is a compact oriented manifold with boundary `N`, with a
collar.  A bounding manifold of `N` is the same, with charts in `[0, ∞) × ℝ^m` instead of the
half-space of dimension `m + 1`.

## Main definitions

* `Published3.Links.boundingOfBordism W`: the bordism `W` as a bounding manifold.
* `Published3.Links.boundingOfBordismDiffeomorph W`: the identity, as a diffeomorphism.
-/

open scoped Manifold ContDiff
open BordismB Manifold Set

noncomputable section

namespace Published3.Links

variable {m : ℕ} {N : ClosedOrientedManifold m} (W : BordismB (ClosedOrientedManifold.empty m) N)

/-- The change of model is defined everywhere, so it applies to every chart. -/
theorem chartAt_mem_source_boundingOfBordism (x : W.carrier) :
    chartAt (EuclideanHalfSpace (m + 1)) x x ∈
      (halfSpaceProdHomeomorph m).symm.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- The bordism `W`, with its charts read in `[0, ∞) × ℝ^m`. -/
abbrev BoundingOfBordism : Type :=
  ModelChange (halfSpaceProdHomeomorph m).symm.toOpenPartialHomeomorph W.carrier
    (chartAt_mem_source_boundingOfBordism W)

instance : IsManifold ((𝓡∂ 1).prod (𝓡 m)) ∞ (BoundingOfBordism W) :=
  ModelChange.isManifold (𝓡∂ (m + 1)) _
    (ψ := (halfSpaceProdHomeomorph m).symm.toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdHomeomorph_symm m ∞ _) (contMDiffOn_halfSpaceProdHomeomorph m ∞ _) _ _

/-- The identity, as a diffeomorphism from the bordism `W` to the bounding manifold. -/
def boundingOfBordismDiffeomorph :
    W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), (𝓡∂ 1).prod (𝓡 m)⟯ BoundingOfBordism W :=
  ModelChange.diffeomorph (𝓡∂ (m + 1)) _
    (ψ := (halfSpaceProdHomeomorph m).symm.toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdHomeomorph_symm m ∞ _) (contMDiffOn_halfSpaceProdHomeomorph m ∞ _) _ _

/-- A bordism `W` from the empty manifold to `N` as a bounding manifold of `N`. -/
def boundingOfBordism : Bounding (𝓡 m) N.carrier N.orientation where
  carrier := BoundingOfBordism W
  orientation := ModelChange.orientation
    (ψ := (halfSpaceProdHomeomorph m).symm.toOpenPartialHomeomorph)
    (contMDiffOn_halfSpaceProdHomeomorph_symm m 1 _)
    (contMDiffOn_halfSpaceProdHomeomorph m 1 _) W.orientation
  collar p := boundingOfBordismDiffeomorph W (W.outCollar p)
  isLocalDiffeomorph_collar p := (W.isLocalDiffeomorph_outCollar p).comp _ _
    ((boundingOfBordismDiffeomorph W).isLocalDiffeomorph _)
  injective_collar := (boundingOfBordismDiffeomorph W).injective.comp W.injective_outCollar
  reverses_collar := (ModelChange.reverses_equiv_comp_iff _ _
    (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))).2 W.reverses_outCollar
  boundary_eq := by
    have h : W.inCollar '' {p | p.1.1 0 = 0} = ∅ :=
      image_eq_empty.2 (eq_empty_of_forall_notMem fun p _ => isEmptyElim p.2)
    rw [← (boundingOfBordismDiffeomorph W).image_boundary (by simp), W.boundary_eq, h, empty_union,
      image_image]

/-- The identity preserves orientation. -/
theorem preserves_boundingOfBordismDiffeomorph :
    W.orientation.Preserves (boundingOfBordism W).orientation (boundingOfBordismDiffeomorph W) :=
  ModelChange.preserves_equiv _ _ _

end Published3.Links
