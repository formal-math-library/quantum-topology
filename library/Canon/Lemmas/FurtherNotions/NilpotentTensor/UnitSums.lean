import Canon.Lemmas.FurtherNotions.UpperCentral.Functor
import Canon.Lemmas.TensorCat.SplitSimple

/-!
# The trivial tensor subcategory of a semisimple category

The objects of the least tensor Serre subcategory of a semisimple tensor category are the direct
sums of copies of the unit object. So the category is nilpotent exactly when some term of its upper
central series is the least tensor Serre subcategory.

## Main results

* `FurtherNotions.forall_isSerreTensorSubcategory_iff`
* `FurtherNotions.forall_le_iff_forall_simple`
* `FurtherNotions.isUpperCentralNilpotent_iff_exists_le`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

namespace FurtherNotions

attribute [local instance] Abelian.hasFiniteBiproducts

/-- An object of a semisimple tensor category lies in every tensor Serre subcategory exactly when it
is a direct sum of copies of the unit object. -/
theorem forall_isSerreTensorSubcategory_iff (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsTensor k C]
    [IsSemisimple C] (X : C) :
    (∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q X) ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) := by
  constructor
  · intro hX
    have := simple_unit_of_isSemisimple k (C := C)
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    have h : ∀ i, Nonempty (S i ≅ 𝟙_ C) := fun i => by
      have := hS i
      refine nonempty_iso_unit_of_forall_isSerreTensorSubcategory fun Q hQ => ?_
      have := hQ.1
      have : IsSplitMono (b.ι i ≫ e.inv) := IsSplitMono.mk' ⟨e.hom ≫ b.π i, by simp⟩
      exact Q.prop_of_mono (b.ι i ≫ e.inv) (hX Q hQ)
    exact ⟨n, ⟨e ≪≫ biproduct.uniqueUpToIso S hb ≪≫ biproduct.mapIso fun i => (h i).some⟩⟩
  · rintro ⟨m, ⟨e⟩⟩ Q hQ
    have := hQ.1
    have := hQ.2.1
    exact Q.prop_of_iso e.symm (prop_biproduct Q _ fun _ => Q.prop_unit)

/-- A tensor Serre subcategory `P` of a tensor category is the least one exactly when the unit object
is its only simple object. -/
theorem forall_le_iff_forall_simple (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsTensor k C]
    [Simple (𝟙_ C)] {P : ObjectProperty C} (hP : P.IsSerreTensorSubcategory) :
    (∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → P ≤ Q) ↔
      ∀ X : C, Simple X → P X → Nonempty (X ≅ 𝟙_ C) := by
  refine ⟨fun h X _ hX => nonempty_iso_unit_of_forall_isSerreTensorSubcategory
    fun Q hQ => h Q hQ X hX, fun h Q hQ X => ?_⟩
  have := hP.1
  have := hQ.1
  have := hQ.2.1
  induction IsLocallyFinite.hasFiniteLength (k := k) X with
  | zero X hX => exact fun _ => Q.prop_of_isZero hX
  | @step X Y Z i p w hi hp _ hZ ih =>
    intro hY
    obtain ⟨hp⟩ := hp
    have : Epi p := Cofork.IsColimit.epi hp
    have hS : (ShortComplex.mk i p w).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hp }
    obtain ⟨e⟩ := h Z hZ (P.prop_of_epi p hY)
    exact Q.prop_X₂_of_shortExact hS (ih (P.prop_of_mono i hY)) (Q.prop_of_iso e.symm Q.prop_unit)

/-- Every tensor subcategory of a semisimple tensor category is a Serre subcategory. -/
theorem isTensorSubcategory_iff_isSerreTensorSubcategory (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsTensor k C]
    [IsSemisimple C] (P : ObjectProperty C) :
    Supplements.NilpotentSeries.IsTensorSubcategory P ↔ P.IsSerreTensorSubcategory := by
  constructor
  · rintro ⟨hmon, hsub, hquot, hprod, hdual⟩
    have : P.ContainsZero := by
      obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
      have : Mono (0 : Z ⟶ 𝟙_ C) := ⟨fun _ _ _ => hZ.eq_of_tgt _ _⟩
      exact ⟨Z, hZ, P.prop_of_mono (0 : Z ⟶ 𝟙_ C) P.prop_unit⟩
    have : P.IsClosedUnderExtensions := ⟨fun {T} hT h₁ h₃ => by
      obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k T.X₂
      have h : ∀ i, P (S i) := fun i => by
        have := hS i
        have := hT.mono_f
        have : IsSplitMono (b.ι i ≫ e.inv) := IsSplitMono.mk' ⟨e.hom ≫ b.π i, by simp⟩
        by_cases h0 : (b.ι i ≫ e.inv) ≫ T.g = 0
        · have : Mono (hT.exact.lift (b.ι i ≫ e.inv) h0) :=
            mono_of_mono_fac (hT.exact.lift_f _ h0)
          exact P.prop_of_mono (hT.exact.lift (b.ι i ≫ e.inv) h0) h₁
        · have := mono_of_nonzero_from_simple h0
          exact P.prop_of_mono ((b.ι i ≫ e.inv) ≫ T.g) h₃
      have hb' : P b.toCone.pt :=
        ObjectProperty.prop_of_isLimit (P := P) hb.isLimit fun j => h j.as
      exact P.prop_of_mono e.hom hb'⟩
    have hserre : P.IsSerreClass := { }
    exact ⟨hserre, hmon, hdual⟩
  · intro hP
    have := hP.1
    have hprod : P.IsClosedUnderFiniteProducts := ⟨fun J _ => ⟨by
      rintro X ⟨h⟩
      obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
      let f : X ⟶ ⨁ fun i : Fin n => h.diag.obj ⟨e.symm i⟩ :=
        biproduct.lift fun i => h.π.app ⟨e.symm i⟩
      have : Mono f := ⟨fun u v huv => h.isLimit.hom_ext fun ⟨j⟩ => by
        obtain ⟨i, rfl⟩ := e.symm.surjective j
        simpa [f] using huv =≫ biproduct.π _ i⟩
      exact P.prop_of_mono f (prop_biproduct P _ fun i => h.prop_diag_obj _)⟩⟩
    exact ⟨hP.2.1, inferInstance, inferInstance, hprod, hP.2.2⟩

/-- The terms of the upper central series of a semisimple tensor category are those of the series of
tensor Serre subcategories. -/
theorem upperCentralTerm_eq_adjointSeries (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsTensor k C]
    [IsSemisimple C] (n : ℕ) :
    Supplements.NilpotentSeries.upperCentralTerm C n = adjointSeries C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Supplements.NilpotentSeries.adjointOf
      (Supplements.NilpotentSeries.upperCentralTerm C n) = _
    rw [ih]
    exact funext fun Y => propext
      ⟨fun h P hP => h P ((isTensorSubcategory_iff_isSerreTensorSubcategory k P).2 hP),
        fun h P hP => h P ((isTensorSubcategory_iff_isSerreTensorSubcategory k P).1 hP)⟩

/-- A semisimple tensor category is nilpotent exactly when some term of its upper central series lies
in every tensor Serre subcategory. -/
theorem isUpperCentralNilpotent_iff_exists_le (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsTensor k C]
    [IsSemisimple C] :
    IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → adjointSeries C n ≤ Q :=
  UpperCentral.isUpperCentralNilpotent_iff_exists_unit_sums.trans <| exists_congr fun n => by
    rw [upperCentralTerm_eq_adjointSeries k (C := C) n]
    exact ⟨fun h Q hQ X hX => (forall_isSerreTensorSubcategory_iff k X).2 (h X hX) Q hQ,
      fun h X hX => (forall_isSerreTensorSubcategory_iff k X).1 fun Q hQ => h Q hQ X hX⟩

end FurtherNotions
