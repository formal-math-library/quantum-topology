/-
Restrictions of once-extended theories, up to isomorphism.
-/
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Unique

/-!
# Restrictions of once-extended theories, up to isomorphism

The restrictions of a once-extended theory are exactly the theories isomorphic to one of them.  So
being the restriction of a once-extended theory is a property of the isomorphism class.

## Main results

* `HandleCalculus.isRestrictionOf_iff_nonempty_iso`
* `HandleCalculus.isOnceExtendable_iff_of_iso`
-/

open CategoryTheory Bicategory MonoidalCategory Functor.LaxMonoidal BordismB

universe w v u x

namespace HandleCalculus

variable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}
  {Z Z' : TQFT 3 (ModuleCat.{x} k)} {E : SymmetricMonoidalHomomorphism (BordismBicat 2) C}
  {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k} [Φ.Monoidal]

/-- A theory isomorphic to a restriction is a restriction. -/
theorem IsRestrictionOf.of_iso (h : IsRestrictionOf Z E Φ) (i : Z ≅ Z') :
    IsRestrictionOf Z' E Φ := by
  obtain ⟨α, hn, hu, ht⟩ := h
  let η : Z.toFunctor ⟶ Z'.toFunctor := i.hom.hom.hom
  have hη : NatTrans.IsMonoidal η := i.hom.hom.isMonoidal
  let e : ∀ M, Z.obj M ≅ Z'.obj M := fun M =>
    { hom := η.app M
      inv := i.inv.hom.hom.app M
      hom_inv_id := congrArg (fun f => f.hom.hom.app M) i.hom_inv_id
      inv_hom_id := congrArg (fun f => f.hom.hom.app M) i.inv_hom_id }
  refine ⟨fun M f d hd => α M f d hd ≪≫ e M, ?_, ?_, ?_⟩
  · intro M N f g eM eN hM hN W V hV
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.app N)
      (hn M N f g eM eN hM hN W V hV)).trans ((Category.assoc _ _ _).trans
        ((congrArg ((α M f eM hM).hom ≫ ·) (η.naturality _)).trans (Category.assoc _ _ _).symm)))
  · intro d hd
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.app _) (hu d hd)).trans hη.unit)
  · intro M N f g eM eN hM hN d hd h₁ h₂
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.app _)
      (ht M N f g eM eN hM hN d hd h₁ h₂)).trans ((Category.assoc _ _ _).trans
        ((congrArg (((α M f eM hM).hom ⊗ₘ (α N g eN hN).hom) ≫ ·) (hη.tensor M N)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ μ Z'.toFunctor M N) (tensorHom_comp_tensorHom _ _ _ _))))))

/-- **The restrictions of a once-extended theory** are the theories isomorphic to one of them. -/
theorem isRestrictionOf_iff_nonempty_iso (h : IsRestrictionOf Z E Φ) :
    IsRestrictionOf Z' E Φ ↔ Nonempty (Z ≅ Z') :=
  ⟨nonempty_iso_of_isRestrictionOf h, fun ⟨i⟩ => h.of_iso i⟩

/-- **Being the restriction of a once-extended theory** depends on the isomorphism class only. -/
theorem isOnceExtendable_iff_of_iso (i : Z ≅ Z') :
    IsOnceExtendable Z C ↔ IsOnceExtendable Z' C := by
  constructor
  · rintro ⟨Φ, hΦ, h₁, h₂, h₃, h₄, E, h⟩
    exact ⟨Φ, hΦ, h₁, h₂, h₃, h₄, E, h.of_iso i⟩
  · rintro ⟨Φ, hΦ, h₁, h₂, h₃, h₄, E, h⟩
    exact ⟨Φ, hΦ, h₁, h₂, h₃, h₄, E, h.of_iso i.symm⟩

end HandleCalculus
