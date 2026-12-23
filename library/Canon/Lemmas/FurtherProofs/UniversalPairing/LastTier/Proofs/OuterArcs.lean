/-
Flat bundles with the same transports along the arcs through the outer pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.UnionMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.OuterPieces.Proofs.BoundaryPart

/-!
# Arcs through the outer pieces

Let two three-manifolds have the same boundary `S`, and let the path classes between points of `S`
in the pieces that meet `S` correspond.  The arcs of the marks of the two manifolds are the path
classes between chosen points of the components of `S`.  Flat bundles on the two manifolds that
agree on `S` and have the same transports along these arcs have the same transport along all
corresponding paths in these pieces.

## Main definitions

* `UniversalPairing.ArcEquiv.between`: the correspondence for any two of the manifolds.
* `UniversalPairing.OuterArc`, `UniversalPairing.outerLoop`: the arcs, and their loops.

## Main results

* `UniversalPairing.sameMark_of_outerLoop`: flat bundles with the same transports.
* `UniversalPairing.sameMark_of_isUnionAlong`: flat bundles on two unions with a common part.
-/

open BordismB CategoryTheory Function Set FieldTheoryResults.UniversalPairing
open NormalSurfaces.TorusUniqueness (TopBandFamily)

noncomputable section

namespace UniversalPairing

/-- The correspondence of the path classes with themselves. -/
def ArcEquiv.refl {N O : Type} [TopologicalSpace N] [TopologicalSpace O] (σ : C(N, O)) :
    ArcEquiv σ σ where
  toEquiv _ _ := .refl _
  map_comp _ _ := rfl
  map_boundary _ := rfl

/-- The transport around the loop that a path class in a part gives. -/
theorem holonomyHom_arcLoop {X G : Type} [TopologicalSpace X] [Group G] (ρ : PathTransport X G)
    {a : X} {P : Set X} {x y : P} (g : Path a (inclusionMap P x)) (g' : Path a (inclusionMap P y))
    (p : FundamentalGroupoid.mk x ⟶ .mk y) :
    (ρ.toFun g')⁻¹ * ρ.holonomyHom a (arcLoop g g' p) * ρ.toFun g =
      (arrowValue (ρ.comap (inclusionMap P)) p)⁻¹ := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have h : arcLoop g g' (pathArrow γ) = FundamentalGroup.fromPath
      (.mk (g.trans ((γ.map (inclusionMap P).continuous).trans g'.symm))) := by
    rw [arcLoop, ← Groupoid.inv_eq_inv]
    rfl
  refine (congrArg (fun c => (ρ.toFun g')⁻¹ * ρ.holonomyHom a c * ρ.toFun g) h).trans ?_
  rw [PathTransport.holonomyHom_mk, ρ.map_trans, ρ.map_trans, ρ.toFun_symm]
  change _ = (ρ.toFun (γ.map (inclusionMap P).continuous))⁻¹
  group

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S}
  {F : ∀ x, TopBandFamily (A x).carrier}

/-- The correspondence of the path classes for any two of the manifolds. -/
def ArcEquiv.between
    (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true))) :
    ∀ x x', ArcEquiv (boundaryPartMap (A x) (F x)) (boundaryPartMap (A x') (F x'))
  | false, false => .refl _
  | false, true => φ
  | true, false => φ.symm
  | true, true => .refl _

/-- The path classes between the chosen points of the components of the boundary, in the pieces that
meet it. -/
def OuterArc (A : SigmaManifold S) (F : TopBandFamily A.carrier) : Type :=
  Σ k l : ConnectedComponents S.carrier,
    (FundamentalGroupoid.mk (boundaryPartMap A F (Quotient.out k)) ⟶
      .mk (boundaryPartMap A F (Quotient.out l)))

variable (φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true)))
  {a : ∀ x, (A x).carrier} (g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k)))

/-- The loop of an arc in each of the two manifolds. -/
def outerLoop (x : Bool) (r : OuterArc (A false) (F false)) :
    FundamentalGroup (A x).carrier (a x) :=
  arcLoop (P := boundaryPart (A x) (F x)) (g x r.1) (g x r.2.1)
    ((φ.between false x).toEquiv _ _ r.2.2)

/-- **Flat bundles with the same transports along the arcs** have the same transports along all
corresponding paths in the pieces that meet the boundary. -/
theorem sameMark_of_outerLoop {G : Type} [Group G] {x x' : Bool} {ρ : PathTransport (A x).carrier G}
    {ρ' : PathTransport (A x').carrier G}
    (hS : ρ.comap (boundaryInclusion (A x)) = ρ'.comap (boundaryInclusion (A x')))
    (h : ∀ r, (ρ.toFun (g x r.2.1))⁻¹ * ρ.holonomyHom (a x) (outerLoop φ g x r) *
        ρ.toFun (g x r.1) =
      (ρ'.toFun (g x' r.2.1))⁻¹ * ρ'.holonomyHom (a x') (outerLoop φ g x' r) *
        ρ'.toFun (g x' r.1)) :
    (φ.between x x').SameMark (ρ.comap (inclusionMap _)) (ρ'.comap (inclusionMap _)) := by
  have key : ∀ k l (p : FundamentalGroupoid.mk (boundaryPartMap (A x) (F x) (Quotient.out k)) ⟶
      .mk (boundaryPartMap (A x) (F x) (Quotient.out l))),
      arrowValue (ρ.comap (inclusionMap _)) p =
        arrowValue (ρ'.comap (inclusionMap _)) ((φ.between x x').toEquiv _ _ p) := fun k l p => by
    obtain ⟨p, rfl⟩ := ((φ.between false x).toEquiv _ _).surjective p
    have h1 : (arrowValue (ρ.comap (inclusionMap _)) ((φ.between false x).toEquiv _ _ p))⁻¹ =
        (arrowValue (ρ'.comap (inclusionMap _)) ((φ.between false x').toEquiv _ _ p))⁻¹ := by
      rw [← holonomyHom_arcLoop ρ (g x k) (g x l), ← holonomyHom_arcLoop ρ' (g x' k) (g x' l)]
      exact h ⟨k, l, p⟩
    refine (inv_injective h1).trans (congrArg _ ?_)
    cases x <;> cases x'
    exacts [rfl, rfl, (((φ.toEquiv _ _).symm_apply_apply p).symm : _), rfl]
  have hS' : ∀ {u v : S.carrier} (β : Path u v),
      arrowValue (ρ.comap (inclusionMap _))
          (pathArrow (β.map (boundaryPartMap (A x) (F x)).continuous)) =
        arrowValue (ρ'.comap (inclusionMap _))
          (pathArrow (β.map (boundaryPartMap (A x') (F x')).continuous)) := fun β =>
    congrArg (fun θ : PathTransport S.carrier G => θ.toFun β) hS
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hj : ∀ s : S.carrier, Joined (Quotient.out (ConnectedComponents.mk s)) s := fun s => by
    rw [← connectedComponent_eq_iff_joined, ← ConnectedComponents.coe_eq_coe]
    exact Quotient.out_eq _
  intro s t p
  obtain ⟨β⟩ := hj s
  obtain ⟨γ⟩ := (hj t).symm
  have h1 := key _ _ (pathArrow (β.map (boundaryPartMap (A x) (F x)).continuous) ≫ p ≫
    pathArrow (γ.map (boundaryPartMap (A x) (F x)).continuous))
  rw [(φ.between x x').map_comp, (φ.between x x').map_comp, (φ.between x x').map_boundary,
    (φ.between x x').map_boundary, arrowValue_comp, arrowValue_comp, arrowValue_comp,
    arrowValue_comp, hS', hS'] at h1
  exact mul_right_cancel (mul_left_cancel h1)

/-- **Flat bundles on two unions with a common second part** that agree on this part and have the
same transports along the arcs of the first parts. -/
theorem sameMark_of_isUnionAlong {G : Type} [Group G] {x x' y : Bool} {a₁ b₁ X i j a₂ b₂ X' i' j'}
    (h : (A x).IsUnionAlong (A y) a₁ b₁ X i j) (h' : (A x').IsUnionAlong (A y) a₂ b₂ X' i' j')
    {ρ : PathTransport X.carrier G} {ρ' : PathTransport X'.carrier G}
    (hρ : ρ.comap (unionRight h) = ρ'.comap (unionRight h'))
    (harc : ∀ r, ((ρ.comap (unionLeft h)).toFun (g x r.2.1))⁻¹ *
        (ρ.comap (unionLeft h)).holonomyHom (a x) (outerLoop φ g x r) *
        (ρ.comap (unionLeft h)).toFun (g x r.1) =
      ((ρ'.comap (unionLeft h')).toFun (g x' r.2.1))⁻¹ *
        (ρ'.comap (unionLeft h')).holonomyHom (a x') (outerLoop φ g x' r) *
        (ρ'.comap (unionLeft h')).toFun (g x' r.1)) :
    (φ.between x x').SameMark ((ρ.comap (unionLeft h)).comap (inclusionMap _))
      ((ρ'.comap (unionLeft h')).comap (inclusionMap _)) := by
  have e : (unionLeft h).comp (boundaryInclusion (A x)) =
      (unionRight h).comp (boundaryInclusion (A y)) := ContinuousMap.ext (unionLeft_boundary h)
  have e' : (unionLeft h').comp (boundaryInclusion (A x')) =
      (unionRight h').comp (boundaryInclusion (A y)) := ContinuousMap.ext (unionLeft_boundary h')
  refine sameMark_of_outerLoop φ g ?_ harc
  rw [← PathTransport.comap_comp, ← PathTransport.comap_comp, e, e', PathTransport.comap_comp,
    PathTransport.comap_comp, hρ]

end UniversalPairing
