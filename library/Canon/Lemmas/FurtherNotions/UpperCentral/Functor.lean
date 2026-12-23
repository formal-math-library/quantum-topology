/-
The upper central series of a tensor category under monoidal functors.
-/
import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.FurtherNotions.NilpotentTensor.UnitSerreClass

/-!
# The upper central series under monoidal functors

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with duals. The
objects that `F` sends into a tensor Serre subcategory of `D` form a tensor Serre subcategory of
`C`. If `F` sends simple objects to simple objects, then it sends every term of the upper central
series of `C` into the corresponding term of the series of `D`.

* `FurtherNotions.UpperCentral.isSerreTensorSubcategory_inverseImage`
* `FurtherNotions.UpperCentral.adjointSeries_le_inverseImage`
* `FurtherNotions.UpperCentral.nonempty_iso_unit_of_isEquivalence`: the condition that the unit object
  is the only simple object of a term is invariant under monoidal equivalences. In particular it
  does not depend on the chosen structures of an abelian category and of duals.
-/

namespace FurtherNotions.UpperCentral

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v v' u u'

attribute [local instance] Abelian.hasFiniteBiproducts

section General

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- A tensor Serre subcategory contains every right dual of each of its objects. -/
theorem prop_of_exactPairing_left {Q : ObjectProperty C} (hQ : Q.IsSerreTensorSubcategory)
    (X Y : C) [ExactPairing X Y] (hX : Q X) : Q Y :=
  have := hQ.1
  Q.prop_of_iso (rightDualIso inferInstance ‹ExactPairing X Y›) (hQ.2.2 X hX).1

/-- A tensor Serre subcategory contains every left dual of each of its objects. -/
theorem prop_of_exactPairing_right {Q : ObjectProperty C} (hQ : Q.IsSerreTensorSubcategory)
    (X Y : C) [ExactPairing X Y] (hY : Q Y) : Q X :=
  have := hQ.1
  Q.prop_of_iso (leftDualIso inferInstance ‹ExactPairing X Y›) (hQ.2.2 Y hY).2

/-- The adjoint subcategory of any class of objects is a tensor Serre subcategory. -/
theorem isSerreTensorSubcategory_adjointClosure (D : ObjectProperty C) :
    D.adjointClosure.IsSerreTensorSubcategory := by
  refine ⟨?_, ?_, fun X hX => ⟨fun Q hQ h => (hQ.2.2 X (hX Q hQ h)).1,
    fun Q hQ h => (hQ.2.2 X (hX Q hQ h)).2⟩⟩
  · exact
      { exists_zero := by
          obtain ⟨Z, hZ, -⟩ := (⊤ : ObjectProperty C).exists_prop_of_containsZero
          exact ⟨Z, hZ, fun Q hQ _ => have := hQ.1; Q.prop_of_isZero hZ⟩
        prop_of_mono := fun f _ hY Q hQ h => have := hQ.1; Q.prop_of_mono f (hY Q hQ h)
        prop_of_epi := fun f _ hX Q hQ h => have := hQ.1; Q.prop_of_epi f (hX Q hQ h)
        prop_X₂_of_shortExact := fun hT h₁ h₃ Q hQ h =>
          have := hQ.1; Q.prop_X₂_of_shortExact hT (h₁ Q hQ h) (h₃ Q hQ h) }
  · exact
      { prop_unit := fun Q hQ _ => have := hQ.2.1; Q.prop_unit
        prop_tensor := fun _ _ h₁ h₂ Q hQ h =>
          have := hQ.2.1; Q.prop_tensor (h₁ Q hQ h) (h₂ Q hQ h) }

/-- Every term of the upper central series is a tensor Serre subcategory. -/
theorem isSerreTensorSubcategory_adjointSeries :
    ∀ n : ℕ, (adjointSeries C n).IsSerreTensorSubcategory
  | 0 => ⟨inferInstanceAs (⊤ : ObjectProperty C).IsSerreClass,
      { prop_unit := trivial, prop_tensor := fun _ _ _ _ => trivial },
      fun _ _ => ⟨trivial, trivial⟩⟩
  | n + 1 => isSerreTensorSubcategory_adjointClosure (adjointSeries C n)

/-- The direct sums of copies of the unit object lie in every tensor Serre subcategory. -/
theorem prop_of_iso_biproduct_unit {Q : ObjectProperty C} (hQ : Q.IsSerreTensorSubcategory) {X : C}
    {m : ℕ} (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) : Q X :=
  have := hQ.1
  have := hQ.2.1
  Q.prop_of_iso e.symm (prop_biproduct Q _ fun _ => Q.prop_unit)

/-- The direct sums of copies of the unit object lie in every term of the upper central series whose
terms need not be closed under extensions. -/
theorem upperCentralTerm_of_iso_biproduct_unit {X : C} {m : ℕ}
    (e : X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :
    ∀ n : ℕ, Supplements.NilpotentSeries.upperCentralTerm C n X
  | 0 => trivial
  | _ + 1 => fun P hP _ => by
    have := hP.1
    have := hP.2.1
    have : P.IsClosedUnderLimitsOfShape (Discrete (Fin m)) := by apply hP.2.2.2.1.1
    have h := ObjectProperty.prop_of_isLimit (P := P)
      (biproduct.isLimit fun _ : Fin m => 𝟙_ C) fun _ => P.prop_unit
    exact P.prop_of_mono e.hom h

/-- The upper central series reaches the trivial subcategory exactly when every object of one of its
terms is a direct sum of copies of the unit object. -/
theorem isUpperCentralNilpotent_iff_exists_unit_sums :
    IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Supplements.NilpotentSeries.upperCentralTerm C n X →
        ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) :=
  exists_congr fun n => forall_congr' fun _ => ⟨Iff.mp, fun h => ⟨h, fun ⟨_, ⟨e⟩⟩ =>
    upperCentralTerm_of_iso_biproduct_unit e n⟩⟩

/-- The term `C⁽ⁿ⁺¹⁾` of the upper central series contains `X ⊗ Y` for every simple object `X` of
`C⁽ⁿ⁾` and every right dual `Y` of it. -/
theorem adjointSeries_succ_tensor (n : ℕ) (X Y : C) [ExactPairing X Y] (hX : Simple X)
    (hn : adjointSeries C n X) : adjointSeries C (n + 1) (X ⊗ Y) :=
  have := (isSerreTensorSubcategory_adjointSeries (C := C) (n + 1)).1
  (adjointSeries C (n + 1)).prop_of_iso
    (whiskerLeftIso X (rightDualIso inferInstance ‹ExactPairing X Y›)) fun _ _ h => h X hX hn

end General

section Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] {D : Type u'} [Category.{v'} D] [Abelian D] [MonoidalCategory D]
  [RightRigidCategory D] [LeftRigidCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The objects that an exact monoidal functor sends into a tensor Serre subcategory form a tensor
Serre subcategory. -/
theorem isSerreTensorSubcategory_inverseImage [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {Q : ObjectProperty D} (hQ : Q.IsSerreTensorSubcategory) :
    (Q.inverseImage F).IsSerreTensorSubcategory := by
  have := hQ.1
  have := hQ.2.1
  refine ⟨inferInstance, ?_, fun X hX => ⟨?_, ?_⟩⟩
  · exact
      { prop_unit := Q.prop_of_iso (Functor.Monoidal.εIso F) Q.prop_unit
        prop_tensor := fun X Y hX hY =>
          Q.prop_of_iso (Functor.Monoidal.μIso F X Y) (Q.prop_tensor hX hY) }
  · have : ExactPairing (F.obj X) (F.obj Xᘁ) := Functor.Monoidal.mapExactPairing F X Xᘁ
    exact prop_of_exactPairing_left hQ (F.obj X) (F.obj Xᘁ) hX
  · have : ExactPairing (F.obj (ᘁX)) (F.obj X) := Functor.Monoidal.mapExactPairing F (ᘁX) X
    exact prop_of_exactPairing_right hQ (F.obj (ᘁX)) (F.obj X) hX

/-- An exact monoidal functor that sends simple objects to simple objects sends every term of the
upper central series into the corresponding term. -/
theorem adjointSeries_le_inverseImage [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ X : C, Simple X → Simple (F.obj X)) :
    ∀ n : ℕ, adjointSeries C n ≤ (adjointSeries D n).inverseImage F
  | 0 => fun _ _ => trivial
  | n + 1 => fun Y hY => hY _ (isSerreTensorSubcategory_inverseImage F
      (isSerreTensorSubcategory_adjointSeries (n + 1))) fun X hX hn => by
    have := (isSerreTensorSubcategory_adjointSeries (C := D) (n + 1)).1
    have : ExactPairing (F.obj X) (F.obj Xᘁ) := Functor.Monoidal.mapExactPairing F X Xᘁ
    exact (adjointSeries D (n + 1)).prop_of_iso (Functor.Monoidal.μIso F X Xᘁ)
      (adjointSeries_succ_tensor n (F.obj X) (F.obj Xᘁ) (hF X hX)
        (adjointSeries_le_inverseImage hF n X hn))

/-- The condition that the unit object is the only simple object of the `n`-th term of the upper
central series is invariant under monoidal equivalences, whatever structures of an abelian category
and of duals are chosen on the two categories. -/
theorem nonempty_iso_unit_of_isEquivalence [F.IsEquivalence] {n : ℕ}
    (h : ∀ X : C, Simple X → adjointSeries C n X → Nonempty (X ≅ 𝟙_ C)) (Y : D) (hY : Simple Y)
    (hn : adjointSeries D n Y) : Nonempty (Y ≅ 𝟙_ D) := by
  let _ : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let _ : F.asEquivalence.inverse.Monoidal := F.asEquivalence.inverseMonoidal
  obtain ⟨e⟩ := h _ (simple_obj F.asEquivalence.inverse Y) (adjointSeries_le_inverseImage
    F.asEquivalence.inverse (fun X _ => simple_obj F.asEquivalence.inverse X) n Y hn)
  exact ⟨(F.asEquivalence.counitIso.app Y).symm ≪≫ F.mapIso e ≪≫ (Functor.Monoidal.εIso F).symm⟩

end Functor

end FurtherNotions.UpperCentral
