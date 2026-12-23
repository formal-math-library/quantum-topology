import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.RepFinite
import Canon.Published2.GroupFunctor.Subrep

/-!
# Subrepresentations of a group functor over a field

The functor `toRep` from the representations of the proofs to the official ones keeps the stable
subspaces, the representations on them and their inclusions.

## Main results

* `Published2.Links.GroupFunctor.isStable_iff_toRep`: the stable subspaces agree.
* `Published2.Links.GroupFunctor.toRep_subRep`: the subrepresentations agree.
* `Published2.Links.GroupFunctor.toRep_subRepι`: their inclusions agree.
-/

universe u

open CategoryTheory TensorProduct Canon

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

variable {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : AlgebraicRep G}
  {W : Submodule k V.module}

/-- **Stable subspaces agree.** A subspace is stable in the sense of `Canon.AlgebraicRep.IsStable`
if and only if it is a stable submodule of the official representation. -/
theorem isStable_iff_toRep :
    AlgebraicRep.IsStable V W ↔ ((toRep G).obj V).IsStable W :=
  ⟨fun h => Rep.isStable_of_one_tmul h, fun h R g _ hv =>
    h R g _ (Submodule.tmul_mem_baseChange_of_mem 1 hv)⟩

/-- The official subrepresentation and the representation of the proofs on a stable subspace have
the same morphism to the general linear group. -/
theorem toRep_subRep_ρ (hW : AlgebraicRep.IsStable V W) :
    ((toRep G).obj (AlgebraicRep.subRep hW)).ρ = (Rep.subrep (V := (toRep G).obj V)
      (isStable_iff_toRep.1 hW) fun _ => injective_baseChange_subtype W).ρ := by
  refine NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext
    (LinearMap.ext fun x => injective_baseChange_subtype W ?_)))
  exact (AlgebraicRep.baseChange_subAct hW R g x).trans
    (Rep.subrep_act (V := (toRep G).obj V) (isStable_iff_toRep.1 hW)
      (fun _ => injective_baseChange_subtype W) R g x).symm

/-- **Subrepresentations agree.** The representation `Canon.AlgebraicRep.subRep` of the proofs on a
stable subspace is the official subrepresentation. -/
theorem toRep_subRep (hW : AlgebraicRep.IsStable V W) :
    (toRep G).obj (AlgebraicRep.subRep hW) =
      Rep.subrep (isStable_iff_toRep.1 hW) fun _ => injective_baseChange_subtype W :=
  congrArg (Rep.mk (G := G) W) (toRep_subRep_ρ hW)

/-- The identification of two representations with the same module is the identity of the module. -/
theorem toLinearMap_eqToHom {N : Type u} [AddCommGroup N] [Module k N]
    {ρ σ : AlgebraicGeometry.AffineGroupScheme.Representation G N} (h : ρ = σ) :
    Rep.Hom.toLinearMap (eqToHom (congrArg (Rep.mk (G := G) N) h)) = LinearMap.id := by
  subst h
  rfl

/-- **Inclusions agree.** The inclusion `Canon.AlgebraicRep.subRepι` of the proofs is the official
inclusion of the subrepresentation. -/
theorem toRep_subRepι (hW : AlgebraicRep.IsStable V W) :
    (toRep G).map (AlgebraicRep.subRepι hW) = eqToHom (toRep_subRep hW) ≫
      Rep.subrepInclusion (isStable_iff_toRep.1 hW) fun _ => injective_baseChange_subtype W :=
  Rep.hom_ext (congrArg (W.subtype ∘ₗ ·) (toLinearMap_eqToHom (toRep_subRep_ρ hW))).symm

end Published2.Links.GroupFunctor
