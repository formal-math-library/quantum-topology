/-
Solid tori as bordisms, and the exchange of two solid tori along a tube.
-/
import Canon.Bordism.Category
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# Solid tori as bordisms

A closed oriented surface with coordinates `e` in `S¹ × S¹` is filled by the solid torus `D² × S¹`,
in which the first circle bounds.  A quarter turn of the coordinates gives the solid torus in which
the second circle bounds.

Surgery along a tube of a bordism of surfaces takes the one solid torus out and puts the other in.

## Main definitions

* `BordismB.solidTorus e he`: the solid torus with the boundary coordinates `e`.
* `BordismB.turnedSolidTorus e he`: the solid torus in which the second coordinate bounds.
* `BordismB.IsTubeSurgery V V' τ σ ψ`: `V'` is `V` after surgery along the tube `τ`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {T : ClosedOrientedManifold 2}

/-- The empty surface is the empty curve times the circle. -/
def emptyTimesCircle : (ClosedOrientedManifold.empty 2).carrier
    ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (ClosedOrientedManifold.empty 1).carrier × Circle where
  toEquiv := Equiv.equivOfIsEmpty _ _
  contMDiff_toFun x := isEmptyElim x
  contMDiff_invFun x := isEmptyElim x

/-- The solid torus `D² × S¹` as a bordism from the empty surface to a torus `T` with coordinates
`e` in `S¹ × S¹`: the first circle bounds in it. -/
def solidTorus (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle)
    (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e) :
    BordismB (ClosedOrientedManifold.empty 2) T :=
  prodCircleBordism disc emptyTimesCircle (fun x => isEmptyElim x) e he

/-- The quarter turn `(w, z) ↦ (z, w⁻¹)` of the torus `S¹ × S¹`. -/
def quarterTurn : (circle.carrier × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯
    (circle.carrier × Circle) where
  toFun p := (p.2, Inv.inv (α := Circle) p.1)
  invFun p := (Inv.inv (α := Circle) p.2, p.1)
  left_inv p := Prod.ext (inv_inv (G := Circle) p.1) rfl
  right_inv p := Prod.ext rfl (inv_inv (G := Circle) p.2)
  contMDiff_toFun := contMDiff_snd.prodMk
    (show ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun p : Circle × Circle => p.1⁻¹ from
      contMDiff_fst.inv)
  contMDiff_invFun :=
    (show ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun p : Circle × Circle => p.2⁻¹ from
      contMDiff_snd.inv).prodMk contMDiff_fst

/-- The quarter turn preserves the orientation. -/
theorem preserves_quarterTurn :
    (circle.orientation.prod Surface.circleOrientation).Preserves
      (circle.orientation.prod Surface.circleOrientation) quarterTurn := by
  let B : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := Matrix.SpecialLinearGroup.toGL B
  have h := (Torus.monomialHomeo_mem_diffeoGroup
    (Surface.circleOrientation.prod Surface.circleOrientation) U B.2).1.1.2.2
  have e : ∀ p : Circle × Circle, (p.2, p.1⁻¹) = Torus.monomialMap !![0, 1; -1, 0] p := fun p => by
    simp [Torus.monomialMap_apply]
  exact (show (quarterTurn : Circle × Circle → Circle × Circle) = Torus.monomialHomeo U from
    funext e) ▸ h

/-- The solid torus with boundary `T` in which the second circle of the coordinates `e` bounds. -/
def turnedSolidTorus (e : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle)
    (he : T.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e) :
    BordismB (ClosedOrientedManifold.empty 2) T :=
  solidTorus (e.trans quarterTurn)
    (Manifold.Orientation.Preserves.diffeomorph_trans he preserves_quarterTurn)

variable {S S' : ClosedOrientedManifold 2}

/-- The bordism `V'` is `V` after surgery along the tube `τ : S¹ × ℂ → V`: off the core of `τ` the
map `ψ` is a diffeomorphism onto the complement of the core of the new tube `σ`, which exchanges the
two circles `(z, r u)` and `(u, r z)` of the tubes and keeps the collars of the ends. -/
structure IsTubeSurgery (V V' : BordismB S S') (τ : Circle × ℂ → V.carrier)
    (σ : Circle × ℂ → V'.carrier) (ψ : V.carrier → V'.carrier) : Prop where
  isLocalDiffeomorph_tube : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ τ
  injective_tube : Injective τ
  preserves_tube : (Surface.circleOrientation.prod PlanarDomain.planeOrientation).Preserves
    V.orientation τ
  isLocalDiffeomorph_newTube : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ σ
  injective_newTube : Injective σ
  isLocalDiffeomorphAt_map : ∀ x, (∀ z, x ≠ τ (z, 0)) →
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x
  preservesAt_map : ∀ x, (∀ z, x ≠ τ (z, 0)) → V.orientation.PreservesAt V'.orientation ψ x
  injOn_map : InjOn ψ {x | ∀ z, x ≠ τ (z, 0)}
  image_map : ψ '' {x | ∀ z, x ≠ τ (z, 0)} = {x | ∀ z, x ≠ σ (z, 0)}
  map_tube : ∀ (z u : Circle) (r : ℝ), 0 < r → ψ (τ (z, r * u)) = σ (u, r * z)
  map_inCollar : ∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
    ψ (V.inCollar p) = V'.inCollar p
  map_outCollar : ∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × S'.carrier, p.1.1 0 < ε →
    ψ (V.outCollar p) = V'.outCollar p

end BordismB
