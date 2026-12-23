/-
A two-term complex of abelian groups on which the signs of a tensor product can be read off.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# A complex that detects signs

The complex `ℤ → ℤ` of abelian groups with the identity as differential, placed in the degrees
`0` and `1`, is bounded, its differential from degree `0` is an isomorphism, its differential
from degree `1` vanishes, and the identity of the tensor product of two of its non-zero terms is
not equal to its negative.  So tensoring its differential with one of its terms gives a morphism
which is not equal to its negative, and a formula for the differential of a tensor product with a
wrong sign is false on this complex.
-/

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category C] [Preadditive C]

/-- If an isomorphism is equal to its negative, then so is the identity of its target. -/
theorem id_eq_neg_id_of_isIso_of_eq_neg {X Y : C} (f : X ⟶ Y) [IsIso f] (h : f = -f) :
    𝟙 Y = -𝟙 Y := by
  have h' : inv f ≫ f = inv f ≫ (-f) := congrArg (fun g => inv f ≫ g) h
  simpa using h'

/-- If the identity of an object is equal to its negative, then so is the identity of every
isomorphic object. -/
theorem id_eq_neg_id_of_iso {X Y : C} (e : X ≅ Y) (h : 𝟙 X = -𝟙 X) : 𝟙 Y = -𝟙 Y := by
  have h' : e.inv ≫ 𝟙 X ≫ e.hom = e.inv ≫ (-𝟙 X) ≫ e.hom :=
    congrArg (fun g => e.inv ≫ g ≫ e.hom) h
  simpa using h'

end CategoryTheory.Preadditive

namespace HomologicalComplex

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]

/-- A complex with at most two non-zero terms is bounded. -/
theorem isBounded_double {c : ComplexShape ℤ} {X₀ X₁ : C} (f : X₀ ⟶ X₁) {i₀ i₁ : ℤ}
    (h : c.Rel i₀ i₁) : (double f h).IsBounded :=
  (Set.toFinite {i₀, i₁}).subset fun i hi => by
    by_contra hi'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi'
    exact hi (isZero_double_X f h i hi'.1 hi'.2)

/-- The differential of the two-term complex of an isomorphism is an isomorphism. -/
theorem isIso_double_d {ι : Type*} {c : ComplexShape ι} [DecidableEq ι] {X₀ X₁ : C}
    (f : X₀ ⟶ X₁) [IsIso f] {i₀ i₁ : ι} (h : c.Rel i₀ i₁) (h' : i₀ ≠ i₁) :
    IsIso ((double f h).d i₀ i₁) := by
  rw [double_d f h h']
  infer_instance

end HomologicalComplex

/-- The identity of the abelian group `ℤ` is not equal to its negative. -/
theorem ModuleCat.id_tensorUnit_int_ne_neg :
    𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ≠ -𝟙 (𝟙_ (ModuleCat.{0} ℤ)) := by
  intro h
  have h1 : (𝟙 (𝟙_ (ModuleCat.{0} ℤ)) : _ ⟶ _).hom (1 : ℤ) =
      (-𝟙 (𝟙_ (ModuleCat.{0} ℤ)) : _ ⟶ _).hom (1 : ℤ) := by rw [← h]
  have h2 : (1 : ℤ) = -1 := h1
  omega

/-- For the complex `ℤ → ℤ` in the degrees `0` and `1`, the identity of the tensor product of two
of the terms of degree `0` or `1` is not equal to its negative: this tensor product is the group
`ℤ` again. -/
theorem ModuleCat.id_tensor_double_X_ne_neg (hrel : (ComplexShape.up ℤ).Rel 0 1) (a b : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    𝟙 ((HomologicalComplex.double (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) hrel).X a ⊗
        (HomologicalComplex.double (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) hrel).X b) ≠
      -𝟙 ((HomologicalComplex.double (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) hrel).X a ⊗
        (HomologicalComplex.double (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) hrel).X b) := by
  have h01 : (0 : ℤ) ≠ 1 := by decide
  have e : ∀ a : ℤ, a = 0 ∨ a = 1 →
      Nonempty ((HomologicalComplex.double (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) hrel).X a ≅
        𝟙_ (ModuleCat.{0} ℤ)) := by
    rintro a (rfl | rfl)
    · exact ⟨HomologicalComplex.doubleXIso₀ _ hrel⟩
    · exact ⟨HomologicalComplex.doubleXIso₁ _ hrel h01⟩
  obtain ⟨ea⟩ := e a ha
  obtain ⟨eb⟩ := e b hb
  exact fun h => ModuleCat.id_tensorUnit_int_ne_neg
    (Preadditive.id_eq_neg_id_of_iso ((ea ⊗ᵢ eb) ≪≫ λ_ _) h)

/-- There is a bounded complex of abelian groups, the complex `ℤ → ℤ` in the degrees `0` and `1`
with the identity as differential, whose differential from degree `1` vanishes and for which
neither `d ⊗ id` nor `id ⊗ d`, formed with the differential `d` from degree `0`, is equal to its
negative. -/
theorem BoundedHomotopyCategory.exists_koszulSignModel :
    ∃ X : BoundedHomotopyCategory (ModuleCat.{0} ℤ),
      X.obj.as.d 1 2 = 0 ∧
        X.obj.as.d 0 1 ▷ X.obj.as.X 1 ≠ -(X.obj.as.d 0 1 ▷ X.obj.as.X 1) ∧
        X.obj.as.X 0 ◁ X.obj.as.d 0 1 ≠ -(X.obj.as.X 0 ◁ X.obj.as.d 0 1) := by
  have hrel : (ComplexShape.up ℤ).Rel 0 1 := by simp
  have h10 : (1 : ℤ) ≠ 0 := by decide
  let K : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
    HomologicalComplex.double (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) hrel
  have hd : IsIso (K.d 0 1) := HomologicalComplex.isIso_double_d _ hrel h10.symm
  refine ⟨⟨(HomotopyCategory.quotient _ _).obj K, HomologicalComplex.isBounded_double _ hrel⟩,
    HomologicalComplex.double_d_eq_zero₀ _ hrel 1 2 h10, ?_, ?_⟩
  · exact fun h => ModuleCat.id_tensor_double_X_ne_neg hrel 1 1 (Or.inr rfl) (Or.inr rfl)
      (Preadditive.id_eq_neg_id_of_isIso_of_eq_neg (K.d 0 1 ▷ K.X 1) h)
  · exact fun h => ModuleCat.id_tensor_double_X_ne_neg hrel 0 1 (Or.inl rfl) (Or.inr rfl)
      (Preadditive.id_eq_neg_id_of_isIso_of_eq_neg (K.X 0 ◁ K.d 0 1) h)
