/-
The space of invertible arrows between two objects of a simplicial space.
-/
import Canon.FusionFieldTheory.Proofs.Core.PathArrow
import Canon.Published2.SegalSpace.HomotopyEquivalences

/-!
# Invertible arrows between two objects

The proofs form the space `FusionFieldTheory.Core.invMapSpace Z x y` of invertible arrows from `x`
to `y` as a homotopy fibre.  It is the official space `Published2.SegalSpace.hoequiv Z x y` of
homotopy equivalences.

## Main statements

* `Published2.Links.SegalSpace.existsUnique_iso_invMapSpace`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat FusionFieldTheory.Core

namespace Published2.Links.SegalSpace

/-- The base change of a subcomplex is its preimage. -/
private theorem exists_iso_preimage {P Y X : SSet.{u}} {A : X.Subcomplex} {i : P ⟶ Y}
    {j : P ⟶ (A : SSet.{u})} {f : Y ⟶ X} (h : IsPullback i j f A.ι) :
    ∃ e : P ≅ (A.preimage f : SSet.{u}), e.hom ≫ (A.preimage f).ι = i := by
  have hi : SSet.Subcomplex.range i ≤ A.preimage f := by
    rintro n _ ⟨v, rfl⟩
    exact (congrArg (· ∈ A.obj n) (ConcreteCategory.congr_hom (NatTrans.congr_app h.w n) v)).mpr
      (j.app n v).2
  have hf : SSet.Subcomplex.range ((A.preimage f).ι ≫ f) ≤ A := by
    rintro n _ ⟨v, rfl⟩
    exact v.2
  have hi' : SSet.Subcomplex.lift i hi ≫ (A.preimage f).ι = i := rfl
  obtain ⟨k, hk⟩ : ∃ k : (A.preimage f : SSet.{u}) ⟶ P, k ≫ i = (A.preimage f).ι :=
    ⟨h.lift (A.preimage f).ι (SSet.Subcomplex.lift _ hf) rfl, h.lift_fst ..⟩
  have hik : SSet.Subcomplex.lift i hi ≫ k ≫ i = i := by rw [hk, hi']
  refine ⟨⟨SSet.Subcomplex.lift i hi, k, h.hom_ext ?_ ?_, ?_⟩, rfl⟩
  · rw [Category.assoc, hik, Category.id_comp]
  · rw [← cancel_mono A.ι, Category.assoc, Category.assoc, Category.assoc, ← h.w,
      Category.id_comp, ← Category.assoc k, ← Category.assoc, hik]
  · rw [← cancel_mono (A.preimage f).ι, Category.assoc, hi', hk, Category.id_comp]

variable (Z : SimplicialObject SSet.{u}) (x y : (Z _⦋0⦌) _⦋0⦌)

/-- **Invertible arrows between two objects**: the space of invertible arrows from `x` to `y` of the
proofs is isomorphic to the official space `Published2.SegalSpace.hoequiv Z x y` by one isomorphism
that respects the inclusions in the space of arrows, for every simplicial space `Z`. -/
theorem existsUnique_iso_invMapSpace :
    ∃! e : invMapSpace Z x y ≅ (Published2.SegalSpace.hoequiv Z x y : SSet.{u}),
      e.hom ≫ (Published2.SegalSpace.hoequiv Z x y).ι = invMapInclusion Z x y := by
  obtain ⟨e, he⟩ := exists_iso_preimage (isPullback_invMapInclusion Z x y)
  refine ⟨e, he, fun e' he' => Iso.ext ?_⟩
  exact (cancel_mono _).1 (he'.trans he.symm)

end Published2.Links.SegalSpace
