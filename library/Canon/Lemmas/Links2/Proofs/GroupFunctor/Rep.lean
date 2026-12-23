import Canon.Other.Proofs.Lemmas.AlgebraicGroup.TrivialRepresentations
import Canon.Published2.GroupFunctor.Rep

/-!
# Representations of a group functor

The proofs write a representation of a group functor `G` as a module `V` with actions of the groups
`G(R)` on the modules `R ⊗ V`, natural in `R`. These are the official representations, with the same
morphisms and the same forgetful functor.

## Main definitions and results

* `Published2.Links.GroupFunctor.toRep`: the functor from the representations of the proofs to the
  official ones, which keeps the modules, the actions and the linear maps.
* `Published2.Links.GroupFunctor.toRepFullyFaithful`: the morphisms agree.
* `Published2.Links.GroupFunctor.isEquivalence_toRep`: the representations agree.
* `Published2.Links.GroupFunctor.toRep_comp_forget`: the forgetful functors agree.
-/

universe u

open CategoryTheory TensorProduct AlgebraicGeometry

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

variable {k : Type u} [CommRing k]

/-- The base change of modules along a map `φ` of algebras is semilinear over `φ`. -/
theorem rTensor_smul {R S V : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [AddCommGroup V] [Module k V] (φ : R →ₐ[k] S) (r : R) (x : R ⊗[k] V) :
    φ.toLinearMap.rTensor V (r • x) = φ r • φ.toLinearMap.rTensor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul s v => simp [smul_tmul']

variable (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The functor from the representations `Canon.AlgebraicRep` of the proofs to the official ones
that keeps the modules, the actions and the linear maps. -/
def toRep : Canon.AlgebraicRep G ⥤ Rep G where
  obj V :=
    { carrier := V.module
      ρ := representationOfEnd
        (fun R => LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (V.action R))
        fun φ g v => ((V.natural φ g (1 ⊗ₜ v)).trans (by simp)).symm }
  map f := ⟨f.hom, fun R g => LinearMap.ext fun x => (f.comm R g x).symm⟩

/-- The actions agree. -/
theorem toRep_act (V : Canon.AlgebraicRep G) (R : CommAlgCat.{u} k) (g : G.obj R) :
    ((toRep G).obj V).act R g = (V.action R g).toLinearMap := rfl

/-- **Morphisms of representations agree.** For any two representations in the sense of
`Canon.AlgebraicRep` the morphisms `Canon.AlgebraicRep.Hom` between them are the morphisms of the
official representations, the linear maps that commute with the actions. -/
def toRepFullyFaithful : (toRep G).FullyFaithful where
  preimage f := ⟨Rep.Hom.toLinearMap f, fun R g x => (LinearMap.congr_fun (f.2 R g) x).symm⟩

instance : (toRep G).Additive where

instance : (toRep G).Linear k where

variable {G} in
/-- The action of an official representation is natural at every vector. -/
theorem rTensor_act (V : Rep G) {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (g : G.obj R)
    (x : R ⊗[k] V) :
    φ.hom.toLinearMap.rTensor V (V.act R g x) =
      V.act S (G.map φ g) (φ.hom.toLinearMap.rTensor V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    have h : r ⊗ₜ[k] v = r • (1 ⊗ₜ[k] v : R ⊗[k] V) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul, rTensor_smul, rTensor_smul, map_smul, LinearMap.rTensor_tmul]
    exact congrArg _ ((V.act_map φ g v).symm.trans (by simp))

/-- **Representations agree.** Over every commutative ring and for every group functor the functor
`toRep` is an equivalence of categories: every official representation arises from one in the sense
of `Canon.AlgebraicRep` with the same module and the same actions. -/
theorem isEquivalence_toRep : (toRep G).IsEquivalence where
  faithful := (toRepFullyFaithful G).faithful
  full := (toRepFullyFaithful G).full
  essSurj.mem_essImage V :=
    ⟨{  module := ModuleCat.of k V
        action R := (LinearMap.GeneralLinearGroup.generalLinearEquiv R (R ⊗[k] V)).toMonoidHom.comp
          (V.ρ.app R).hom
        natural φ g x := rTensor_act V φ g x },
      ⟨Rep.isoOfLinearEquiv (LinearEquiv.refl k V) fun R g => LinearMap.ext fun x =>
        have h := LinearMap.baseChange_id (R := k) (M := V) (A := R)
        (congrArg (V.act R g) (LinearMap.congr_fun h x)).trans
          (LinearMap.congr_fun h (V.act R g x)).symm⟩⟩

/-- **Forgetful functors agree.** `Canon.AlgebraicRep.forgetAction` is `toRep` followed by the
official forgetful functor. -/
theorem toRep_comp_forget : toRep G ⋙ Rep.forget G = Canon.AlgebraicRep.forgetAction G := rfl

end Published2.Links.GroupFunctor
