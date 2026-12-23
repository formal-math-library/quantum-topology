import Canon.Lemmas.Links3.Proofs.TensorCat.UnitComposite
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.IdentityComposition

/-!
# The composite of two identities of a braided tensor category

The proofs on the Morita theory of braided tensor categories have their own version of composites of
central algebras.  In it the tensor product of a braided tensor category `A` presents the identity
of `A` as the composite of two copies of itself.  This presentation is the unit constraint, and it
corresponds to the unit constraint among the official composites of the regular central algebra.

## Main results

* `exists_idComposition_eq_leftUnit`: the presentation by the tensor product is the unit constraint.
* `exists_composite_idComposition`: the official composite that corresponds to it.
-/

universe u v w

namespace Published3.Links.IdentityComposite

open BraidedDualizability Canon.Bridge.PrTensorCells CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

section Identity

variable {k : Type w} [CommRing k] (A : Canon.BraidedTensorCat.{w, v, u} k)

/-- The tensor product of pairs, monoidal by the inverse braiding, is the projection of the left
unit constraint of the identity. -/
private theorem idPairsMonoidal_eq :
    Canon.CentralAlgebra.idPairsMonoidal A =
      (inferInstance : (Canon.CentralAlgebra.id A).leftUnitProj.Monoidal) := by
  refine Functor.Monoidal.toLaxMonoidal_injective _ (Functor.LaxMonoidal.ext ?_
    (funext fun x => funext fun y => ?_))
  · change (λ_ (𝟙_ A.carrier)).inv =
      (λ_ (𝟙_ A.carrier)).inv ≫ (𝟙 (𝟙_ A.carrier) ⊗ₘ 𝟙 (𝟙_ A.carrier))
    simp
  · let := Canon.reverseBraidedCategory A.carrier
    have key (a b c d : A.carrier) : tensorμ a b c d =
        ((α_ a b (c ⊗ d)).hom ≫ a ◁ ((α_ b c d).inv ≫ (β_ b c).hom ▷ d ≫ (α_ c b d).hom) ≫
          (α_ a c (b ⊗ d)).inv) ≫ (𝟙 (a ⊗ c) ⊗ₘ 𝟙 (b ⊗ d)) := by
      simp [tensorμ]
    exact key x.1 x.2 y.1 y.2

/-- The two images of the middle copy of `A` agree as in the left unit constraint. -/
private theorem idMiddle_eq :
    Canon.CentralAlgebra.idMiddle A = (Canon.CentralAlgebra.id A).leftUnitMiddle := by
  refine Iso.ext (NatTrans.ext (funext fun b => ?_))
  change (ρ_ (b : A.carrier)).hom ≫ (λ_ (b : A.carrier)).inv = (ρ_ (b : A.carrier)).hom ≫
    𝟙 _ ≫ (λ_ (b : A.carrier)).inv ≫ 𝟙 (𝟙_ A.carrier) ▷ (b : A.carrier)
  simp

/-- A composition of central algebras stays one, and the same, if its data are replaced by equal
ones. -/
private theorem exists_mk_eq {A B E : Canon.BraidedTensorCat.{w, v, u} k}
    {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra B E} {T : Canon.CentralAlgebra A E}
    (γ : Canon.CentralAlgebraComposition C D T) {m : γ.proj.Monoidal} (hm : m = γ.monoidal)
    {θ} (hθ : θ = γ.middle) {l} (hl : l = γ.leftIso) {r} (hr : r = γ.rightIso)
    {h₁ h₂ h₃ h₄ h₅ h₆ h₇} :
    ∃ h, @Canon.CentralAlgebraComposition.mk _ _ _ _ _ C D T γ.proj m h₁ θ h₂ h₃ l h₄ h₅ r h₆ h₇
      h = γ := by
  subst hm hθ hl hr
  exact ⟨γ.universal, rfl⟩

/-- **The tensor product as a composite.**  The tensor product of a braided tensor category `A` is
universal, and the presentation of the identity of `A` as the composite of two identities that it
gives is the left unit constraint. -/
theorem exists_idComposition_eq_leftUnit :
    ∃ h, Canon.CentralAlgebra.idComposition A h =
      Canon.CentralAlgebraComposition.leftUnit (Canon.CentralAlgebra.id A) := by
  refine exists_mk_eq (Canon.CentralAlgebraComposition.leftUnit (Canon.CentralAlgebra.id A))
    (idPairsMonoidal_eq A) (idMiddle_eq A) rfl (Iso.ext (NatTrans.ext (funext fun b => ?_)))
  change (λ_ (b : A.carrier)).inv =
    𝟙 _ ≫ (λ_ (b : A.carrier)).inv ≫ 𝟙 (𝟙_ A.carrier) ▷ (b : A.carrier)
  simp

end Identity

variable {k : Type u} [Field k]

/-- The left unit constraint of a central algebra, moved along an isomorphism of its central
structures, is the left unit constraint. -/
theorem isLeftUnitor_move {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
    {T : Canon.TensorCat.{u, u, u + 1} k}
    {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier} (e : CentralStructureIso s t)
    {γ : Canon.CentralAlgebraComposition (Canon.CentralAlgebra.id A) (Canon.CentralAlgebra.mk T s)
      (Canon.CentralAlgebra.mk T s)} (h : γ.IsLeftUnitor) :
    (e.compositionTarget (e.compositionSnd γ)).IsLeftUnitor := by
  obtain ⟨ι, hι, h₁, h₂⟩ := h
  refine ⟨ι, hι, fun a => ?_, fun b => ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (γ.middle.hom.app a ≫ ·) (ι.hom.naturality (e.leftIso.hom.app a).f)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (e.leftIso.hom.app a).f) (h₁ a))
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg ((e.rightIso.inv.app b).f ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (γ.rightIso.hom.app b ≫ ·) (ι.hom.naturality (e.rightIso.hom.app b).f)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (e.rightIso.hom.app b).f) (h₂ b)).trans (Category.id_comp _)))))).trans ?_
    exact congrArg Center.Hom.f (e.rightIso.inv_hom_id_app b)

/-- **Composites of identities.**  For every braided tensor category `A` there is an official
presentation `c` of the regular central algebra of `A` as the composite of itself with itself that
is the unit constraint and whose translation is the presentation by the tensor product of `A`, with
the identity replaced by the translation of the regular central algebra in its three places. -/
theorem exists_composite_idComposition (A : PrTensor.BrTensCat k) :
    ∃ (h : _) (c : PrTensor.CentralAlg.Composite (PrTensor.CentralAlg.regular A)
        (PrTensor.CentralAlg.regular A) (PrTensor.CentralAlg.regular A)),
      IsLeftUnitComposite c ∧
        algComposition c = (regularIso A).compositionFst ((regularIso A).compositionTarget
          ((regularIso A).compositionSnd (Canon.CentralAlgebra.idComposition (br A) h))) := by
  obtain ⟨h, hh⟩ := exists_idComposition_eq_leftUnit (br A)
  refine ⟨h, compositeBack _, ?_, algComposition_compositeBack _⟩
  refine (UnitComposite.isLeftUnitComposite_iff (algComposition_compositeBack _)).2
    (isLeftUnitor_move (regularIso A) ?_)
  rw [hh]
  exact Canon.CentralAlgebraComposition.isLeftUnitor_leftUnit _

end Published3.Links.IdentityComposite
