/-
A free simplicial set with boundary fillers computes the homotopy fixed points.
-/
import Canon.Lemmas.HigherCat.FixedPointMapHomotopy
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Lemmas.HigherCat.UniversalSpaceFiller
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Homotopy fixed points do not depend on the model of the universal space

Let a simplicial group `G` act on a simplicial set `P` freely, and let every boundary in `P`
have a filler. Then `P` and the universal space map to each other equivariantly, both composites
are equivariantly homotopic to the identities, and so the restriction along an equivariant map
from the universal space to `P` is a weak equivalence from the equivariant maps out of `P` to the
homotopy fixed points.

* `HigherCat.homotopyFixedPoints.isWeakEquivalence_precomp`: this weak equivalence.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

open homotopyFixedPoints (universalSpace)

variable {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]

/-- The identity of a simplicial set with an action, as an equivariant map. -/
def equivariantHom.idVertex (G P : SSet.{u}) [GrpObj G] [ModObj G P] :
    (equivariantHom G P P).toSSet _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (𝟙 P), fun _ _ _ _ => rfl⟩

/-- Restriction along the identity is the identity. -/
theorem equivariantHom.precomp_idVertex :
    equivariantHom.precomp (Y := Y) (equivariantHom.idVertex G P) = 𝟙 _ := by
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Restricting along two equivariant maps in turn is restricting along their composite. -/
theorem equivariantHom.precomp_comp {P' P'' : SSet.{u}} [ModObj G P'] [ModObj G P'']
    (a : (equivariantHom G P' P).toSSet _⦋0⦌) (b : (equivariantHom G P'' P').toSSet _⦋0⦌) :
    equivariantHom.precomp (Y := Y) a ≫ equivariantHom.precomp b =
      equivariantHom.precomp ((equivariantHom.precomp b).app (op ⦋0⦌) a) := by
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun d => ?_))
  ext p
  rfl

/-- Restrictions along the ends of an edge of equivariant maps are homotopic. -/
theorem equivariantHom.mk_precomp_eq {P' : SSet.{u}} [ModObj G P']
    {v v' : (equivariantHom G P' P).toSSet _⦋0⦌} (e : SSet.Edge v v') :
    HomotopyClass.mk (equivariantHom.precomp (Y := Y) v) =
      HomotopyClass.mk (equivariantHom.precomp v') := by
  obtain ⟨H, h₀, h₁⟩ := equivariantHom.exists_homotopy_precomp (Y := Y) e
  exact HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := h₀
      h₁ := h₁
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- **Independence of the model of the universal space**: if `G` acts freely on `P` and all
boundaries in `P` have fillers, restriction along any equivariant map from the universal space
to `P` is a weak equivalence from the equivariant maps out of `P` to the homotopy fixed
points. -/
theorem homotopyFixedPoints.isWeakEquivalence_precomp
    (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
      Function.Injective fun g : G.obj c => smulApp G P g p)
    (hP : ∀ (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ P), ∃ g : Δ[n] ⟶ P, ∂Δ[n].ι ≫ g = f)
    (u : (homotopyFixedPoints G P) _⦋0⦌) :
    IsWeakEquivalence (homotopyFixedPoints.precomp u :
      (equivariantHom G P Y).toSSet ⟶ homotopyFixedPoints G Y) := by
  obtain ⟨v⟩ := nonempty_equivariantHom_of_free hfree (exists_universalSpace_boundary_filler G)
  refine isWeakEquivalence_of_homotopyInverse _ (equivariantHom.precomp v) ?_ ?_
  · obtain ⟨e⟩ := nonempty_edge_of_free hfree hP ((equivariantHom.precomp v).app (op ⦋0⦌) u)
      (equivariantHom.idVertex G P)
    rw [← equivariantHom.precomp_idVertex (G := G) (P := P) (Y := Y)]
    exact (congrArg HomotopyClass.mk (equivariantHom.precomp_comp u v)).trans
      (equivariantHom.mk_precomp_eq e)
  · obtain ⟨e⟩ := nonempty_edge_of_free (fun _ p => smulApp_universalSpace_injective _ p)
      (exists_universalSpace_boundary_filler G)
      ((equivariantHom.precomp u).app (op ⦋0⦌) v)
      (equivariantHom.idVertex G (universalSpace G))
    refine ((congrArg HomotopyClass.mk (equivariantHom.precomp_comp (Y := Y) v u)).trans
      (equivariantHom.mk_precomp_eq e)).trans ?_
    exact congrArg HomotopyClass.mk equivariantHom.precomp_idVertex

end HigherCat
