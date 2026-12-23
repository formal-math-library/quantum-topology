/-
Complexes of sheaves of modules without cohomology at a point.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Stalks of zero complexes

Sheaves on an empty space are zero, and a complex of sheaves has no cohomology at a point in the
degrees in which it is zero.
-/

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- A sheaf of modules on an empty space is zero. -/
theorem isZero_sheaf_of_isEmpty {k : Type} [CommRing k] {X : TopCat.{0}} [IsEmpty X]
    (F : X.Sheaf (ModuleCat.{0} k)) : IsZero F := by
  have h : IsZero F.obj := (Functor.isZero_iff _).2 fun U => by
    obtain ⟨V⟩ := U
    obtain rfl : V = ⊥ := Opens.ext (Subsingleton.elim _ _)
    exact F.isTerminalOfEmpty.isZero
  exact (IsZero.iff_id_eq_zero _).2 (CategoryTheory.Sheaf.hom_ext (h.eq_of_src _ _))

/-- Where a complex is zero, its cohomology has no stalk of rank one. -/
theorem isEmpty_stalk_equiv_of_isZero {k : Type} [Field k] {P : TopCat.{0}}
    {K : CochainComplex (P.Sheaf (ModuleCat.{0} k)) ℤ} {j : ℤ} (h : IsZero (K.X j)) (x : P) :
    IsEmpty ((K.homology j).presheaf.stalk x ≃ₗ[k] k) := by
  have : (moduleStalk k x).Additive := Functor.additive_of_preserves_binary_products _
  have : Subsingleton ((K.homology j).presheaf.stalk x) :=
    ModuleCat.subsingleton_of_isZero ((moduleStalk k x).map_isZero
      (HomologicalComplex.ExactAt.isZero_homology (ShortComplex.exact_of_isZero_X₂ _ h)))
  exact ⟨fun e => one_ne_zero (e.symm.injective (Subsingleton.elim (e.symm 1) (e.symm 0)))⟩

end FurtherTheory.LagrangianFloer

end
