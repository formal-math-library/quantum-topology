import Canon.Lemmas.Bordism.SignatureSum
import Canon.Published3.Bordism.BoundingManifold
import Canon.Published3.Bordism.SolidTorusFilling

/-!
# Disjoint unions of bounding manifolds and the solid torus

The proofs on the signature of bordisms use the disjoint union of two bounding manifolds, the
bordism with corners of a bounding manifold, and the solid torus as a bounding manifold of the
torus. The first two are the official ones. The solid torus is the official one up to a
diffeomorphism that preserves the orientation and the whole collar.

## Main results

* `sum_eq_boundingSum`, `ofBounding_eq`: disjoint unions and bordisms with corners.
* `exists_diffeomorph_filling`: the solid torus.
-/

open BordismB Manifold
open scoped Manifold ContDiff

namespace Published3.Links.BoundingSum

/-- The disjoint union of two bounding manifolds is the official one. -/
theorem sum_eq_boundingSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
    [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'} (W : Bounding I P o)
    (W' : Bounding I P' o') : W.sum W' = boundingSum W W' :=
  rfl

/-- The bordism with corners of a bounding manifold of a closed surface is the official one. -/
theorem ofBounding_eq (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (1 + 1)) X] [IsManifold (𝓡∂ (1 + 1)) ∞ X]
    [BoundarylessManifold (𝓡∂ (1 + 1)) X] (o : Manifold.Orientation (𝓡∂ (1 + 1)) X)
    (W : Bounding (𝓡∂ (1 + 1)) X o) :
    TwoBordism.ofBounding X o W = boundingTwoBordism (X := BordismB.ofClosed X o) W :=
  rfl

/-- The solid torus of the proofs and the official one are related by a diffeomorphism that
preserves the orientations and carries the collar of the first to the collar of the second. -/
theorem exists_diffeomorph_filling :
    ∃ e : BordismB.SolidTorus.filling.carrier
        ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod ((𝓡 1).prod (𝓡 1))⟯ SolidTorus.filling.carrier,
      BordismB.SolidTorus.filling.orientation.Preserves SolidTorus.filling.orientation e ∧
        ∀ t p, e (BordismB.SolidTorus.filling.collar (t, TorusOverHalfSpace.ofProd p)) =
          SolidTorus.filling.collar (t, p) := by
  let e₁ := (OverHalfSpace.diffeomorph 1 Circle ∞).symm
  let e₂ := prodCongrDiffeomorph e₁ ClosedDisc.diffeomorph
  let e₃ := EuclideanProdOverHalfSpace.diffeomorph solidTorusCoordinates
    solidTorusCoordinates_inr_zero (Circle × Published2.ClosedBall 2) ∞
  let e₄ := OverHalfLine.diffeomorph SolidTorus
  have h₁ : BordismB.SolidTorus.coreOrientation.Preserves Surface.circleOrientation e₁ :=
    Manifold.Orientation.Preserves.diffeomorph_symm (ModelChange.preserves_equiv _ _ _)
  have h₂ : (BordismB.SolidTorus.coreOrientation.prod disc.orientation).Preserves
      (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2)) e₂ :=
    Manifold.Orientation.Preserves.prodMap h₁ ClosedDisc.preserves_diffeomorph
      (e₁.mdifferentiable (by simp)) (ClosedDisc.diffeomorph.mdifferentiable (by simp))
  have h₃ : (Surface.circleOrientation.prod (Published2.ClosedBall.orientation 2)).Preserves
      SolidTorus.orientation e₃ := ModelChange.preserves_equiv _ _ _
  have h₄ : SolidTorus.orientation.Preserves SolidTorus.filling.orientation e₄ :=
    ModelChange.preserves_equiv _ _ _
  refine ⟨(e₂.trans e₃).trans e₄, (h₂.diffeomorph_trans h₃).diffeomorph_trans h₄, ?_⟩
  exact fun t p => (congrArg e₄ (congrFun SolidTorus.collar_eq (t, p))).symm

end Published3.Links.BoundingSum
