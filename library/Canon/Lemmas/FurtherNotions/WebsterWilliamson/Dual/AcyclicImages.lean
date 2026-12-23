import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.DerivedBasis

/-!
# Derived direct images of single objects

Let `U` be an exact functor with a right adjoint, and let a map from the image of `M` to `N` give
all extensions of images by `N`. Then `M` is the derived direct image of `N`.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_shift_iso_rightDerived`
-/

open CategoryTheory Limits Abelian DerivedCategory
open StatementNotions.WebsterWilliamson StatementNotions.EtaleCohomology

universe w w'

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasExt.{w} A]
  [HasExt.{w'} B] [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives B] {U : A ⥤ B}
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] {G : B ⥤ A} [G.Additive]
  (adj : U ⊣ G) {M : A} {N : B} {r : U.obj M ⟶ N}
  (h : ∀ (X : A) (n : ℕ), Function.Bijective fun x : Ext X M n ↦
    (x.mapExactFunctor U).comp (Ext.mk₀ r) (add_zero n))

include adj h in
/-- If the extensions of all objects by `M` are those of their images by `N`, then `M` is the
derived direct image of `N`. -/
theorem nonempty_shift_iso_rightDerived (s : ℤ) :
    Nonempty (((Plus.singleFunctor A 0).obj M)⟦s⟧ ≅
      G.rightDerivedFunctorPlus.obj (((Plus.singleFunctor B 0).obj N)⟦s⟧)) := by
  have h' (X : A) (n : ℕ) : IsExtBasis U (fun _ : Unit ↦ Ext.mk₀ r) X n := fun z ↦ by
    have hs (y : Unit → 0 ≤ n → Ext X M n) : ∑ i, extTerm U (fun _ : Unit ↦ Ext.mk₀ r) i (y i) =
        ((y () n.zero_le).mapExactFunctor U).comp (Ext.mk₀ r) (add_zero n) :=
      (Fintype.sum_unique _).trans (dif_pos n.zero_le)
    obtain ⟨y, hy, hu⟩ := (h X n).existsUnique z
    exact ⟨fun _ _ ↦ y, (hs _).trans hy, fun y' hy' ↦ funext fun _ ↦ funext fun _ ↦
      hu _ ((hs y').symm.trans hy')⟩
  have := (isImageBasis_iff_isIso adj.derivedPlus _).1
    (isImageBasis_extBasis adj _ (s := fun _ ↦ s) (fun _ ↦ add_zero s) h')
  exact ⟨(biproductUniqueIso fun _ : Unit ↦ ((Plus.singleFunctor A 0).obj M)⟦s⟧).symm ≪≫
    @asIso _ _ _ _ _ this⟩

end FurtherNotions.WebsterWilliamson
