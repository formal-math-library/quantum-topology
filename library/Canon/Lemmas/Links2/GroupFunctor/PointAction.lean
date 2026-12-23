/-
Representations of a group functor from their actions on the points.
-/
import Canon.AlgebraicGeometry.Group.Affine.Basic

/-!
# Representations of a group functor from actions of the points

A representation of a group functor `G` on a module `V` is a natural family of homomorphisms from
the groups `G(R)` to the automorphisms of `R ⊗ V`.  Such a family is fixed by the values of the
endomorphisms at the elements `1 ⊗ v`.

* `Published2.GroupFunctor.representationOfEnd`: a representation from monoid homomorphisms to the
  endomorphisms of the modules `R ⊗ V`.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

namespace Published2.GroupFunctor

variable {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]

/-- The base change of an endomorphism of `R ⊗ V` along `φ : R → S`, on a pure tensor. -/
theorem baseChangeAlgHom_tmul {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (f : Module.End R (R ⊗[k] V)) (s : S) (v : V) :
    Module.End.baseChangeAlgHom φ f (s ⊗ₜ v) = s • φ.toLinearMap.rTensor V (f (1 ⊗ₜ v)) :=
  LinearMap.liftBaseChange_tmul ..

/-- Two `R`-linear maps out of `R ⊗ V` are equal when they agree on the elements `1 ⊗ v`. -/
theorem hom_ext_one_tmul {R : Type u} [CommRing R] [Algebra k R] {M : Type*} [AddCommGroup M]
    [Module R M] {f g : R ⊗[k] V →ₗ[R] M} (h : ∀ v : V, f (1 ⊗ₜ v) = g (1 ⊗ₜ v)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r v =>
    have e : (r ⊗ₜ[k] v : R ⊗[k] V) = r • (1 ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Equal endomorphisms of `R ⊗ V` commute with the identity of `V`. -/
theorem comp_refl_baseChange {R : Type u} [CommRing R] [Algebra k R]
    {a b : Module.End R (R ⊗[k] V)} (h : a = b) :
    a ∘ₗ (LinearEquiv.refl k V).toLinearMap.baseChange R =
      (LinearEquiv.refl k V).toLinearMap.baseChange R ∘ₗ b := by
  rw [LinearEquiv.refl_toLinearMap, LinearMap.baseChange_id, LinearMap.comp_id, LinearMap.id_comp, h]

/-- A **representation of a group functor from its endomorphisms**: homomorphisms of monoids from
the groups `G(R)` to the `R`-linear endomorphisms of `R ⊗ V`, natural in `R` at the elements
`1 ⊗ v`. -/
def representationOfEnd {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
    (a : ∀ R : CommAlgCat.{u} k, G.obj R →* Module.End R (R ⊗[k] V))
    (ha : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R) (v : V),
      a S ((G.map φ).hom g) (1 ⊗ₜ v) = φ.hom.toLinearMap.rTensor V (a R g (1 ⊗ₜ v))) :
    AffineGroupScheme.Representation G V where
  app R := GrpCat.ofHom (a R).toHomUnits
  naturality {R _} φ := GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext (hom_ext_one_tmul fun v =>
    (ha φ g v).trans (((baseChangeAlgHom_tmul φ.hom (a R g) 1 v).trans (one_smul _ _)).symm)))

end Published2.GroupFunctor
