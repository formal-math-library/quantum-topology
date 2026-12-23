import Canon.Lemmas.GeometricCanonicalBasis.PointCover
import Canon.Lemmas.GeometricCanonicalBasis.PointSections
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# Sheaves of `ℚ̄_ℓ`-modules on a geometric point

Over an algebraically closed field the constant sheaf `ℚ̄_ℓ` is projective, so it has no maps to its
shifts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- A projective object has no maps to complexes in negative degrees. -/
theorem eq_zero_of_projective_of_isLE {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {P : A} [Projective P] {X : DerivedCategory.Plus A} (n : ℤ) [X.IsLE n] (hn : n < 0)
    (f : (DerivedCategory.Plus.singleFunctor A 0).obj P ⟶ X) : f = 0 := by
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE (DerivedCategory.Plus.ι.obj X) n
  refine DerivedCategory.Plus.ι.map_injective ((cancel_mono e.hom).1 ?_)
  rw [Functor.map_zero, zero_comp]
  exact DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective
    (DerivedCategory.Plus.ι.map f ≫ e.hom) n hn

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

/-- On a geometric point the constant sheaf has no maps to its shifts. -/
theorem constant_hom_shift_eq_zero {n : ℤ} (hn : n ≠ 0)
    (f : AdicComplex.constant ℓ (Spec (.of k)) ⟶ (AdicComplex.constant ℓ (Spec (.of k)))⟦n⟧) :
    f = 0 := by
  have : (AdicComplex.constant ℓ (Spec (.of k))).IsGE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj _).IsGE 0)
  have : (AdicComplex.constant ℓ (Spec (.of k))).IsLE 0 :=
    inferInstanceAs (((DerivedCategory.Plus.singleFunctor _ 0).obj _).IsLE 0)
  obtain hn | hn := hn.lt_or_gt
  · have : ((AdicComplex.constant ℓ (Spec (.of k)))⟦n⟧).IsGE (-n) :=
      DerivedCategory.Plus.TStructure.t.isGE_shift _ 0 n (-n) (by lia)
    exact DerivedCategory.Plus.TStructure.t.zero _ 0 (-n) (by lia)
  · have : ((AdicComplex.constant ℓ (Spec (.of k)))⟦n⟧).IsLE (-n) :=
      DerivedCategory.Plus.TStructure.t.isLE_shift _ 0 n (-n) (by lia)
    exact eq_zero_of_projective_of_isLE (-n) (by lia) f

/-- The functions in `adicFunctions` on a point are the numbers in `ℚ̄_ℓ`. -/
theorem bijective_eval_adicFunctions {U : Type*} [TopologicalSpace U] [Unique U] :
    Function.Bijective fun f : adicFunctions ℓ U ↦ f.1 default := by
  refine ⟨fun f g h ↦ Subtype.ext (ContinuousMap.ext fun x ↦ Unique.eq_default x ▸ h), fun a ↦ ?_⟩
  refine ⟨⟨.const _ a, fun x ↦ ⟨.adjoin _ {a}, ?_, .of_forall fun _ ↦ ?_⟩⟩, rfl⟩
  · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  · exact IntermediateField.mem_adjoin_simple_self _ a

end ComparisonTheorems.GeometricCanonicalBasis
