/-
The braid group representation on the morphisms out of a tensor power, in both descriptions.
-/
import Canon.Lemmas.Links3.Proofs.Category.BraidRepresentation
import Canon.Published3.Category.HomTensorPowRep

/-!
# The braid group on the morphisms out of a tensor power

`Canon.homBraidRep` and the official `Published3.homTensorPowRep` let the braid group `B_n` act on
the morphisms `X^{⊗n} ⟶ Y`. They agree when the two braid groups are identified by the isomorphism
that keeps Artin's generators, and the two tensor powers, which are the same object.

## Main results

* `Published3.Links.HomTensorPowRep.homTensorPowRep_eq`
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.HomTensorPowRep

/-- Composition with the inverse of a conjugate automorphism. -/
theorem hom_comp_inv_comp {C : Type*} [Category* C] {V W Y : C} (α : V ≅ W) (φ : V ≅ V)
    (f : W ⟶ Y) : α.hom ≫ (α.symm ≪≫ φ ≪≫ α).inv ≫ f = φ.inv ≫ α.hom ≫ f := by
  simp

/-- **The representations on the morphisms out of a tensor power agree.** -/
theorem homTensorPowRep_eq (k : Type*) [CommRing k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] (X Y : C) (n : ℕ)
    (b : Braid.BraidGroup n) (f : Canon.tensorPow X n ⟶ Y) :
    homTensorPowRep k X Y n b (eqToHom (BraidRep.tensorPow_eq X n) ≫ f) =
      eqToHom (BraidRep.tensorPow_eq X n) ≫
        Canon.homBraidRep k X n Y (Bridge.Braid.groupEquiv n b) f := by
  refine (hom_comp_inv_comp (eqToIso (BraidRep.tensorPow_eq X n)) _ f).symm.trans ?_
  exact congrArg (fun φ : Aut _ => eqToHom (BraidRep.tensorPow_eq X n) ≫ φ.inv ≫ f)
    ((Iso.conjAut_apply _ _).symm.trans (BraidRep.conjAut_rep X n b))

end Published3.Links.HomTensorPowRep
