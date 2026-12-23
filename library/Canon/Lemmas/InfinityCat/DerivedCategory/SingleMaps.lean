import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Maps between objects with homology in one degree

In the derived infinity-category of an abelian category `A` the objects with homology in one degree
alone form a copy of `A`: maps between them are the maps of their homology.

## Main results

* `MainEquivalence.nonempty_hom_equiv_homology`
-/

universe w v u

open CategoryTheory Limits SSet Simplicial EnrichedDGCategory InfinityCat InfinityCat.DerivedHo

noncomputable section

namespace MainEquivalence

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- An object with homology in degree `n` alone is, in the derived category, its homology placed in
that degree. -/
theorem nonempty_iso_singleFunctor [HasDerivedCategory.{w} A] {n : ℤ}
    {x : (derivedInfinityCategory A) _⦋0⦌} (hx : x ∈ derivedGE A n ∩ derivedLE A n) :
    Nonempty ((toDerived A).obj (hoObj x) ≅ (DerivedCategory.singleFunctor A (-n)).obj
      ((derivedUnderlying A x).homology n)) := by
  have : (complexOf x).IsLE (-n) := (mem_derivedGE_iff x n (-n) rfl).1 hx.1
  have : (complexOf x).IsGE (-n) := (mem_derivedLE_iff x n (-n) rfl).1 hx.2
  obtain ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    (DerivedCategory.Q.obj (complexOf x)) (-n)
  let i : (derivedUnderlying A x).homology n ≅ X :=
    (homologyReindexIso _ (-n) n (neg_neg n)).symm ≪≫
      ((DerivedCategory.homologyFunctorFactors A (-n)).app (complexOf x)).symm ≪≫
        (DerivedCategory.homologyFunctor A (-n)).mapIso e ≪≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso A (-n)).app X
  exact ⟨toDerivedObjIso x ≪≫ e ≪≫ (DerivedCategory.singleFunctor A (-n)).mapIso i.symm⟩

/-- Maps between objects with homology in degree `n` alone are the maps of their homology. -/
theorem nonempty_hom_equiv_homology {n : ℤ} {x y : (derivedInfinityCategory A) _⦋0⦌}
    (hx : x ∈ derivedGE A n ∩ derivedLE A n) (hy : y ∈ derivedGE A n ∩ derivedLE A n) :
    Nonempty ((hoObj x ⟶ hoObj y) ≃
      ((derivedUnderlying A x).homology n ⟶ (derivedUnderlying A y).homology n)) := by
  let := HasDerivedCategory.standard A
  obtain ⟨i⟩ := nonempty_iso_singleFunctor hx
  obtain ⟨j⟩ := nonempty_iso_singleFunctor hy
  exact ⟨(Functor.FullyFaithful.ofFullyFaithful (toDerived A)).homEquiv.trans
    ((Iso.homCongr i j).trans (Functor.FullyFaithful.ofFullyFaithful
      (DerivedCategory.singleFunctor A (-n))).homEquiv.symm)⟩

end MainEquivalence

end
