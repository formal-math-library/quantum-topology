import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RegularOrbit
import Canon.Published2.GroupFunctor.Orbit

/-!
# Frobenius reciprocity for an affine group scheme

Let `G` be an affine group scheme.  The orbit map of the proofs is for a representation `W` of two
copies of `G` and a map `φ` from `W` to a representation `P` of `G` that respects the diagonal: it
takes a vector `w` of `W` to the function `x ↦ φ ((1, x) w)`.  This is the official orbit map for
the second copy of `G` and the linear map `φ`.  The values of functions at the identity agree too.

## Main results

* `Published2.Links.GroupFunctor.toLinearMap_orbit`: the orbit maps agree.
* `Published2.Links.GroupFunctor.toLinearMap_evalBase`: the values at the identity agree.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor
open Canon.AlgebraicRep (Pair powerDiag)

variable {k : Type u} [CommRing k]

/-- The homomorphism `x ↦ (1, x)` from a group functor to two copies of it. -/
def secondFactor (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : G ⟶ Canon.groupFunctorPi k G Pair.{u} where
  app R := GrpCat.ofHom (MonoidHom.pi fun i : Pair.{u} => i.elim 1 fun _ => MonoidHom.id (G.obj R))
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun i => match i with
    | none => (map_one (G.map f).hom).symm
    | some _ => rfl)

/-- A linear map from a representation `W` of `G` to a module `P` respects the action of a group
functor `H` when it acts trivially on both. -/
def ofLinearMap {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (H : CommAlgCat.{u} k ⥤ GrpCat.{u}) (W : Rep G)
    {P : Type u} [AddCommGroup P] [Module k P] (φ : W →ₗ[k] P) :
    (Rep.restrict (trivialHom H G)).obj W ⟶ Rep.trivial H P :=
  ⟨φ, fun R _ => LinearMap.ext fun y =>
    congrArg (φ.baseChange R) (LinearMap.congr_fun (map_one (W.act R)) y).symm⟩

variable {O : Type u} [CommRing O] [HopfAlgebra k O]
  {P : Canon.AlgebraicRep (Canon.affineGroupPoints k O)}

/-- **Orbit maps agree.**  For every representation `W` of two copies of `G` and every map `φ` from
its restriction to the diagonal to a representation `P`, the linear map of
`Canon.AlgebraicRep.orbit φ` is that of the official orbit map for the linear map `φ` and the action
of the second copy of `G` on `W`. -/
theorem toLinearMap_orbit
    {W : Canon.AlgebraicRep (Canon.groupFunctorPi k (Canon.affineGroupPoints k O) Pair.{u})}
    (φ : (Canon.AlgebraicRep.restrict (powerDiag _ _)).obj W ⟶ P) :
    Rep.Hom.toLinearMap ((toRep _).map (Canon.AlgebraicRep.orbit φ)) =
      Rep.Hom.toLinearMap (Rep.orbitMap (trivialHom (Canon.affineGroupPoints k O) _) (𝟙 _)
        (ofLinearMap _ ((toRep _).obj ((Canon.AlgebraicRep.restrict (secondFactor _)).obj W))
          (P := P.module) φ.hom)) := by
  have h : Canon.AlgebraicRep.orbitPoint O =
      (secondFactor (Canon.affineGroupPoints k O)).app (CommAlgCat.of k O)
        (WithConv.toConv (AlgHom.id k O)) := funext fun i => match i with
    | none => rfl
    | some _ => rfl
  refine LinearMap.ext fun w => (Canon.AlgebraicRep.orbitLinear_apply φ w).trans ?_
  rw [h]
  rfl

/-- **Values at the identity agree.**  For every representation `P` of `G` the linear map of
`Canon.AlgebraicRep.evalBase P` is the official value at the identity of functions with values in
`P`. -/
theorem toLinearMap_evalBase (P : Canon.AlgebraicRep (Canon.affineGroupPoints k O)) :
    Rep.Hom.toLinearMap ((toRep _).map (Canon.AlgebraicRep.evalBase P)) =
      Rep.evalOne O P.module := rfl

end Published2.Links.GroupFunctor
