/-
The product of the bordisms of dimension one with a closed manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Map
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Models
import Canon.Manifold.Orientation.ModelChange

/-!
# Bordisms of dimension one times a closed manifold

For a closed oriented manifold `S` of dimension `k`, a closed oriented manifold `M` of dimension
zero gives `M × S`, of dimension `k`, and a bordism `f` from `M` to `N` gives the bordism `f × S`
from `M × S` to `N × S`, whose collars are those of `f` times the identity of `S`.

## Main definitions

* `HandleCalculus.ClosedFactor.obj M S`, with `objDiffeo M S`.
* `HandleCalculus.ClosedFactor.bordism f S`, with `bordismDiffeo f S`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB

variable {k : ℕ}

/-- The product of a closed oriented manifold of dimension zero with one of dimension `k`, with
the product orientation, the former first. -/
def obj (M : ClosedOrientedManifold 0) (S : ClosedOrientedManifold k) :
    ClosedOrientedManifold k where
  carrier := PointsProdOverEuclidean k (M.carrier × S.carrier)
  orientation := Manifold.ModelChange.orientation (contMDiffOn_pointsProdModel k 1 _)
    (contMDiffOn_pointsProdModel_symm k 1 _) (M.orientation.prod S.orientation)

/-- The manifold `M × S` over `ℝ^k` is the product manifold. -/
def objDiffeo (M : ClosedOrientedManifold 0) (S : ClosedOrientedManifold k) :
    (obj M S).carrier ≃ₘ^∞⟮𝓡 k, (𝓡 0).prod (𝓡 k)⟯ M.carrier × S.carrier :=
  let d := PointsProdOverEuclidean.diffeomorph k (M.carrier × S.carrier) ∞
  d.symm

/-- The identification of `M × S` with the product preserves orientation. -/
theorem preserves_objDiffeo (M : ClosedOrientedManifold 0)
    (S : ClosedOrientedManifold k) :
    (obj M S).orientation.Preserves (M.orientation.prod S.orientation)
      (objDiffeo M S) :=
  Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_pointsProdModel k 1 _)
    (contMDiffOn_pointsProdModel_symm k 1 _) (M.orientation.prod S.orientation)

/-- The product of an orientation-preserving diffeomorphism with the identity of `S`. -/
def objMap {M N : ClosedOrientedManifold 0}
    (φ : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ N.carrier) (S : ClosedOrientedManifold k) :
    (obj M S).carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ (obj N S).carrier :=
  liftDiffeomorph (objDiffeo M S) (objDiffeo N S) φ

/-- The product of an orientation-preserving diffeomorphism with the identity preserves
orientation. -/
theorem preserves_objMap {M N : ClosedOrientedManifold 0}
    {φ : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ N.carrier} (hφ : M.orientation.Preserves N.orientation φ)
    (S : ClosedOrientedManifold k) :
    (obj M S).orientation.Preserves (obj N S).orientation
      (objMap φ S) :=
  preserves_liftDiffeomorph (preserves_objDiffeo M S)
    (preserves_objDiffeo N S) hφ

variable {M N : ClosedOrientedManifold 0}

/-- The manifold of `f × S`, charted over the half-space. -/
abbrev bordismCarrier (f : BordismB M N) (S : ClosedOrientedManifold k) : Type :=
  Manifold.ProdOverHalfSpace k (f.carrier × S.carrier)

/-- The manifold of `f × S` over the half-space is the product manifold. -/
def bordismCarrierDiffeo (f : BordismB M N) (S : ClosedOrientedManifold k) :
    bordismCarrier f S ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ f.carrier × S.carrier :=
  (Manifold.ProdOverHalfSpace.diffeomorph k (f.carrier × S.carrier) ∞).symm

/-- The orientation of `f × S`. -/
def bordismOrientation (f : BordismB M N) (S : ClosedOrientedManifold k) :
    Manifold.Orientation (𝓡∂ (k + 1)) (bordismCarrier f S) :=
  Manifold.ProdOverHalfSpace.orientation k (f.orientation.prod S.orientation)

/-- The identification of the manifold of `f × S` with the product preserves orientation. -/
theorem preserves_bordismCarrierDiffeo (f : BordismB M N) (S : ClosedOrientedManifold k) :
    (bordismOrientation f S).Preserves (f.orientation.prod S.orientation)
      (bordismCarrierDiffeo f S) :=
  Manifold.ModelChange.preserves_equiv_symm _ _ _

/-- The collar `c` times the identity of `S`. -/
def bordismCollar (f : BordismB M N) (S : ClosedOrientedManifold k)
    {L : ClosedOrientedManifold 0} (c : EuclideanHalfSpace 1 × L.carrier → f.carrier) :
    EuclideanHalfSpace 1 × (obj L S).carrier → bordismCarrier f S :=
  lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1)
    (objDiffeo L S)) (bordismCarrierDiffeo f S) c

/-- A point lies on the zero section of a collar times `S` when its component in `f` lies on
that of the collar. -/
theorem mem_image_bordismCollar_iff (f : BordismB M N) (S : ClosedOrientedManifold k)
    {L : ClosedOrientedManifold 0} {c : EuclideanHalfSpace 1 × L.carrier → f.carrier}
    {y : bordismCarrier f S} :
    y ∈ bordismCollar f S c '' {p | p.1.1 0 = 0} ↔
      (bordismCarrierDiffeo f S y).1 ∈ c '' {p | p.1.1 0 = 0} :=
  mem_image_lift_iff
    (dom (𝓡∂ 1) (EuclideanHalfSpace 1) (objDiffeo L S))
    (bordismCarrierDiffeo f S) (f := c) (s := {p | p.1.1 0 = 0})

/-- **The product of a bordism of dimension one with a closed manifold.** -/
def bordism (f : BordismB M N) (S : ClosedOrientedManifold k) :
    BordismB (obj M S) (obj N S) where
  carrier := bordismCarrier f S
  orientation := bordismOrientation f S
  inCollar := bordismCollar f S f.inCollar
  outCollar := bordismCollar f S f.outCollar
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_lift _ _ f.isLocalDiffeomorph_inCollar
  injective_inCollar := injective_lift _ _ f.injective_inCollar
  preserves_inCollar := fun p => preservesAt_lift _ _
    (preserves_dom BordismB.halfLine
      (preserves_objDiffeo M S))
    (preserves_bordismCarrierDiffeo f S) (f.preserves_inCollar _)
    (f.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_lift _ _ f.isLocalDiffeomorph_outCollar
  injective_outCollar := injective_lift _ _ f.injective_outCollar
  reverses_outCollar := reverses_lift _ _
    (preserves_dom BordismB.halfLine
      (preserves_objDiffeo N S))
    (preserves_bordismCarrierDiffeo f S) f.reverses_outCollar
    (f.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
  disjoint_range := disjoint_left.2 fun y h h' => disjoint_left.1 f.disjoint_range
    ((mem_range_lift_iff _ _).1 h) ((mem_range_lift_iff _ _).1 h')
  boundary_eq := by
    ext y
    rw [mem_union, mem_image_bordismCollar_iff, mem_image_bordismCollar_iff, ← mem_union,
      ← f.boundary_eq, ← (bordismCarrierDiffeo f S).symm.image_boundary (by simp),
      ModelWithCorners.boundary_of_boundaryless_right]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Diffeomorph.apply_symm_apply]
      exact hq.1
    · exact fun h => ⟨bordismCarrierDiffeo f S y, ⟨h, trivial⟩,
        (bordismCarrierDiffeo f S).symm_apply_apply y⟩

/-- The manifold of `f × S` is the product manifold. -/
def bordismDiffeo (f : BordismB M N) (S : ClosedOrientedManifold k) :
    (bordism f S).carrier ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ f.carrier × S.carrier :=
  bordismCarrierDiffeo f S

/-- The identification of `f × S` with the product preserves orientation. -/
theorem preserves_bordismDiffeo (f : BordismB M N) (S : ClosedOrientedManifold k) :
    (bordism f S).orientation.Preserves (f.orientation.prod S.orientation)
      (bordismDiffeo f S) :=
  preserves_bordismCarrierDiffeo f S

/-- The incoming collar of `f × S`, read in the product. -/
@[simp]
theorem bordismDiffeo_inCollar (f : BordismB M N) (S : ClosedOrientedManifold k)
    (p : EuclideanHalfSpace 1 × (obj M S).carrier) :
    bordismDiffeo f S ((bordism f S).inCollar p) =
      (f.inCollar (p.1, (objDiffeo M S p.2).1),
        (objDiffeo M S p.2).2) :=
  lift_apply _ _ _ _

/-- The outgoing collar of `f × S`, read in the product. -/
@[simp]
theorem bordismDiffeo_outCollar (f : BordismB M N) (S : ClosedOrientedManifold k)
    (p : EuclideanHalfSpace 1 × (obj N S).carrier) :
    bordismDiffeo f S ((bordism f S).outCollar p) =
      (f.outCollar (p.1, (objDiffeo N S p.2).1),
        (objDiffeo N S p.2).2) :=
  lift_apply _ _ _ _

end HandleCalculus.ClosedFactor
