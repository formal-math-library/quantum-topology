/-
The product of the bordisms between bordisms of dimension one with a closed manifold.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.HandleCalculus.Dualizable.ClosedFactor.Bordism
import Canon.Lemmas.Bordism.Cylinder

/-!
# Bordisms between bordisms of dimension one times a closed manifold

A bordism `W` from `f` to `g`, bordisms of dimension one from `M` to `N`, gives the bordism
`W × S` from `f × S` to `g × S`, with the collars of `W` times the identity of `S`; the sides
`([0, 1] × M) × S` are read as `[0, 1] × (M × S)`.

## Main definitions

* `HandleCalculus.ClosedFactor.cylinderObjDiffeo M S`: the cylinder over `M × S` is that over
    `M`, times
  `S`.
* `HandleCalculus.ClosedFactor.two W S`, with `twoDiffeo W S`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace HandleCalculus.ClosedFactor

open BordismB BordismB.TwoBordism

variable {k : ℕ} {M N : ClosedOrientedManifold 0}

/-- The cylinder over `M × S` is the cylinder over `M`, times `S`. -/
def cylinderObjDiffeo (M : ClosedOrientedManifold 0) (S : ClosedOrientedManifold k) :
    (cylinder (obj M S)).carrier ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯
      (cylinder M).carrier × S.carrier :=
  ((cylinderDiffeomorph (obj M S)).trans
    (dom (𝓡∂ 1) (Icc (0 : ℝ) 1) (objDiffeo M S))).trans
    ((cylinderDiffeomorph M).symm.prodCongr (Diffeomorph.refl (𝓡 k) S.carrier ∞))

/-- The identification of the cylinder over `M × S` preserves orientation. -/
theorem preserves_cylinderObjDiffeo (M : ClosedOrientedManifold 0)
    (S : ClosedOrientedManifold k) :
    (cylinder (obj M S)).orientation.Preserves
      ((cylinder M).orientation.prod S.orientation) (cylinderObjDiffeo M S) :=
  ((preserves_cylinderDiffeomorph (obj M S)).diffeomorph_trans
    (preserves_dom (Manifold.Orientation.icc 0 1)
      (preserves_objDiffeo M S))).diffeomorph_trans
    (Manifold.Orientation.Preserves.prodMap (preserves_cylinderDiffeomorph_symm M)
      (Manifold.Orientation.preserves_diffeomorph_refl S.orientation)
      ((cylinderDiffeomorph M).symm.mdifferentiable (by simp))
      ((Diffeomorph.refl (𝓡 k) S.carrier ∞).mdifferentiable (by simp)))

variable {f g : BordismB M N}

/-- The manifold of `W × S`, charted over the model of a bordism between bordisms. -/
abbrev twoCarrier (W : TwoBordism f g) (S : ClosedOrientedManifold k) : Type :=
  SquareProdOverCorner k (W.carrier × S.carrier)

/-- The manifold of `W × S` is the product manifold. -/
def twoCarrierDiffeo (W : TwoBordism f g) (S : ClosedOrientedManifold k) :
    twoCarrier W S ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (k + 1)),
      ((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)⟯ W.carrier × S.carrier :=
  (SquareProdOverCorner.diffeomorph k (W.carrier × S.carrier) ∞).symm

/-- The orientation of `W × S`. -/
def twoOrientation (W : TwoBordism f g) (S : ClosedOrientedManifold k) :
    Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (k + 1))) (twoCarrier W S) :=
  Manifold.ModelChange.orientation (contMDiffOn_squareProdModel k 1 _)
    (contMDiffOn_squareProdModel_symm k 1 _) (W.orientation.prod S.orientation)

/-- The identification of the manifold of `W × S` with the product preserves orientation. -/
theorem preserves_twoCarrierDiffeo (W : TwoBordism f g) (S : ClosedOrientedManifold k) :
    (twoOrientation W S).Preserves (W.orientation.prod S.orientation)
      (twoCarrierDiffeo W S) :=
  Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_squareProdModel k 1 _)
    (contMDiffOn_squareProdModel_symm k 1 _) (W.orientation.prod S.orientation)

/-- The collar `c` of a face times the identity of `S`, the face being read in the product by
`d`. -/
def twoCollar (W : TwoBordism f g) (S : ClosedOrientedManifold k) {F F' : Type}
    [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (0 + 1)) F] [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace (k + 1)) F']
    (d : F' ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ F × S.carrier)
    (c : EuclideanHalfSpace 1 × F → W.carrier) :
    EuclideanHalfSpace 1 × F' → twoCarrier W S :=
  lift (dom (𝓡∂ 1) (EuclideanHalfSpace 1) d)
    (twoCarrierDiffeo W S) c

/-- A point lies on the zero section of a collar times `S` when its component in `W` lies on
that of the collar. -/
theorem mem_image_twoCollar_iff (W : TwoBordism f g) (S : ClosedOrientedManifold k)
    {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (0 + 1)) F]
    [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace (k + 1)) F']
    {d : F' ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ F × S.carrier}
    {c : EuclideanHalfSpace 1 × F → W.carrier} {y : twoCarrier W S} :
    y ∈ twoCollar W S d c '' {p | p.1.1 0 = 0} ↔
      (twoCarrierDiffeo W S y).1 ∈ c '' {p | p.1.1 0 = 0} :=
  mem_image_lift_iff (dom (𝓡∂ 1) (EuclideanHalfSpace 1) d)
    (twoCarrierDiffeo W S) (f := c) (s := {p | p.1.1 0 = 0})

/-- A collar times the identity of `S`, read in the product. -/
theorem twoCollar_apply (W : TwoBordism f g) (S : ClosedOrientedManifold k)
    {F F' : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace (0 + 1)) F]
    [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace (k + 1)) F']
    (d : F' ≃ₘ^∞⟮𝓡∂ (k + 1), (𝓡∂ (0 + 1)).prod (𝓡 k)⟯ F × S.carrier)
    (c : EuclideanHalfSpace 1 × F → W.carrier) (p : EuclideanHalfSpace 1 × F') :
    twoCarrierDiffeo W S (twoCollar W S d c p) =
      (c (p.1, (d p.2).1), (d p.2).2) :=
  lift_apply _ _ _ _

/-- **The product of a bordism between bordisms of dimension one with a closed manifold.** -/
def two (W : TwoBordism f g) (S : ClosedOrientedManifold k) :
    TwoBordism (bordism f S) (bordism g S) where
  carrier := twoCarrier W S
  orientation := twoOrientation W S
  sourceCollar := twoCollar W S (bordismDiffeo f S) W.sourceCollar
  targetCollar := twoCollar W S (bordismDiffeo g S) W.targetCollar
  inCollar := twoCollar W S (cylinderObjDiffeo M S) W.inCollar
  outCollar := twoCollar W S (cylinderObjDiffeo N S) W.outCollar
  isLocalDiffeomorph_sourceCollar :=
    isLocalDiffeomorph_lift _ _ W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := injective_lift _ _ W.injective_sourceCollar
  preserves_sourceCollar := fun p => preservesAt_lift _ _
    (preserves_dom BordismB.halfLine (preserves_bordismDiffeo f S))
    (preserves_twoCarrierDiffeo W S) (W.preserves_sourceCollar _)
    (W.isLocalDiffeomorph_sourceCollar.mdifferentiable (by simp) _)
  isLocalDiffeomorph_targetCollar :=
    isLocalDiffeomorph_lift _ _ W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := injective_lift _ _ W.injective_targetCollar
  reverses_targetCollar := reverses_lift _ _
    (preserves_dom BordismB.halfLine (preserves_bordismDiffeo g S))
    (preserves_twoCarrierDiffeo W S) W.reverses_targetCollar
    (W.isLocalDiffeomorph_targetCollar.mdifferentiable (by simp))
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_lift _ _ W.isLocalDiffeomorph_inCollar
  injective_inCollar := injective_lift _ _ W.injective_inCollar
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_lift _ _ W.isLocalDiffeomorph_outCollar
  injective_outCollar := injective_lift _ _ W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar := disjoint_left.2 fun y h h' =>
    disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar
      ((mem_range_lift_iff _ _).1 h) ((mem_range_lift_iff _ _).1 h')
  disjoint_range_inCollar_outCollar := disjoint_left.2 fun y h h' =>
    disjoint_left.1 W.disjoint_range_inCollar_outCollar
      ((mem_range_lift_iff _ _).1 h) ((mem_range_lift_iff _ _).1 h')
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    refine ⟨ε, hε, fun s t x hs ht => (twoCarrierDiffeo W S).injective ?_⟩
    refine (twoCollar_apply W S _ _ _).trans
      (Eq.trans ?_ (twoCollar_apply W S _ _ _).symm)
    rw [bordismDiffeo_inCollar]
    exact Prod.ext (h s t _ hs ht) rfl
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    refine ⟨ε, hε, fun s t y hs ht => (twoCarrierDiffeo W S).injective ?_⟩
    refine (twoCollar_apply W S _ _ _).trans
      (Eq.trans ?_ (twoCollar_apply W S _ _ _).symm)
    rw [bordismDiffeo_outCollar]
    exact Prod.ext (h s t _ hs ht) rfl
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    refine ⟨ε, hε, fun s t x hs ht => (twoCarrierDiffeo W S).injective ?_⟩
    refine (twoCollar_apply W S _ _ _).trans
      (Eq.trans ?_ (twoCollar_apply W S _ _ _).symm)
    rw [bordismDiffeo_inCollar]
    exact Prod.ext (h s t _ hs ht) rfl
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    refine ⟨ε, hε, fun s t y hs ht => (twoCarrierDiffeo W S).injective ?_⟩
    refine (twoCollar_apply W S _ _ _).trans
      (Eq.trans ?_ (twoCollar_apply W S _ _ _).symm)
    rw [bordismDiffeo_outCollar]
    exact Prod.ext (h s t _ hs ht) rfl
  boundary_eq := by
    ext y
    simp only [mem_union, mem_image_twoCollar_iff]
    rw [← mem_union, ← mem_union, ← mem_union, ← W.boundary_eq,
      ← (twoCarrierDiffeo W S).symm.image_boundary (by simp),
      ModelWithCorners.boundary_of_boundaryless_right]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [Diffeomorph.apply_symm_apply]
      exact hq.1
    · exact fun h => ⟨twoCarrierDiffeo W S y, ⟨h, trivial⟩,
        (twoCarrierDiffeo W S).symm_apply_apply y⟩

/-- The manifold of `W × S` is the product manifold. -/
def twoDiffeo (W : TwoBordism f g) (S : ClosedOrientedManifold k) :
    (two W S).carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (k + 1)),
      ((𝓡∂ 1).prod (𝓡∂ (0 + 1))).prod (𝓡 k)⟯ W.carrier × S.carrier :=
  twoCarrierDiffeo W S

/-- The identification of `W × S` with the product preserves orientation. -/
theorem preserves_twoDiffeo (W : TwoBordism f g) (S : ClosedOrientedManifold k) :
    (two W S).orientation.Preserves (W.orientation.prod S.orientation)
      (twoDiffeo W S) :=
  preserves_twoCarrierDiffeo W S

end HandleCalculus.ClosedFactor
