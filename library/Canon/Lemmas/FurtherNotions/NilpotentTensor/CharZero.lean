import Canon.Lemmas.FurtherTheory.ExtAlgebra.UnitSelfExtension
import Canon.Lemmas.FurtherNotions.NilpotentTensor.UnitSums

/-!
# The trivial tensor subcategory in characteristic zero

In a finite tensor category over a field of characteristic zero the extensions of the unit object by
itself split.  So the objects of the least tensor Serre subcategory are the direct sums of copies of
the unit object, whether or not the category is semisimple.

## Main results

* `FurtherNotions.forall_isSerreTensorSubcategory_iff_of_charZero`
* `FurtherNotions.isUpperCentralNilpotent_iff_forall_simple_of_charZero`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory TensorCat

universe t w v u

namespace FurtherNotions

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A split extension of an object by a direct sum of `m` copies of it is a direct sum of `m + 1`
copies. -/
theorem nonempty_iso_biproduct_succ {C : Type u} [Category.{v} C] [Abelian C] {A : C} {m : ℕ}
    {S : ShortComplex C} (s : S.Splitting) (e₁ : S.X₁ ≅ ⨁ fun _ : Fin m => A) (e₃ : S.X₃ ≅ A) :
    Nonempty (S.X₂ ≅ ⨁ fun _ : Fin (m + 1) => A) := by
  refine ⟨{
    hom := biproduct.lift <| Fin.cons (α := fun _ => S.X₂ ⟶ A) (S.g ≫ e₃.hom) fun j =>
      s.r ≫ e₁.hom ≫ biproduct.π (fun _ : Fin m => A) j
    inv := biproduct.desc <| Fin.cons (α := fun _ => A ⟶ S.X₂) (e₃.inv ≫ s.s) fun j =>
      biproduct.ι (fun _ : Fin m => A) j ≫ e₁.inv ≫ S.f
    hom_inv_id := ?_
    inv_hom_id := ?_ }⟩
  · have h : ∑ j, s.r ≫ e₁.hom ≫ biproduct.π (fun _ : Fin m => A) j ≫
        biproduct.ι (fun _ : Fin m => A) j ≫ e₁.inv ≫ S.f = s.r ≫ S.f := by
      have ht := congrArg (fun t => s.r ≫ e₁.hom ≫ t ≫ e₁.inv ≫ S.f)
        (biproduct.total (f := fun _ : Fin m => A))
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc] at ht
      rw [ht, Category.id_comp, e₁.hom_inv_id_assoc]
    rw [biproduct.lift_desc, Fin.sum_univ_succ, ← s.id, ← h]
    simp [add_comm]
  · refine biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun b => ?_
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [biproduct.ι_π, (Fin.succ_ne_zero _).symm]

variable (k : Type w) [Field k] [CharZero k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsTensor k C]
  [TensorCat.IsFiniteAbelian k C]

include k in
/-- The objects of the least tensor Serre subcategory are direct sums of copies of the unit object,
and the unit object has only the trivial extension by them. -/
theorem exists_unit_sum_and_ext_eq_zero [HasExt.{t} C] {X : C} (hX : HasFiniteLength X)
    (h : ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q X) :
    (∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C)) ∧ ∀ α : Ext (𝟙_ C) X 1, α = 0 := by
  induction hX with
  | zero X hX =>
    refine ⟨⟨0, ⟨hX.iso ((IsZero.iff_id_eq_zero _).2 ?_)⟩⟩, fun α => ?_⟩
    · rw [← biproduct.total, Finset.univ_eq_empty, Finset.sum_empty]
    · rw [← α.comp_mk₀_id, hX.eq_of_src (𝟙 X) 0, Ext.mk₀_zero, Ext.comp_zero]
  | @step X Y Z i p w hi hp _ hZ ih =>
    obtain ⟨hp⟩ := hp
    have : Epi p := Cofork.IsColimit.epi hp
    have hS : (ShortComplex.mk i p w).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ hp }
    have hZ' : ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q Z := fun Q hQ =>
      have := hQ.1
      Q.prop_of_epi p (h Q hQ)
    have hX' : ∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q X := fun Q hQ =>
      have := hQ.1
      Q.prop_of_mono i (h Q hQ)
    obtain ⟨⟨m, ⟨e₁⟩⟩, hext⟩ := ih hX'
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
    have := IsMultitensor.monoidalLinear (k := k) (C := C)
    have := simple_tensorUnit_of_isTensor k C
    obtain ⟨e₃⟩ := nonempty_iso_unit_of_forall_isSerreTensorSubcategory hZ'
    obtain ⟨r', hr'⟩ := Ext.covariant_sequence_exact₃ (X := 𝟙_ C) hS (Ext.mk₀ e₃.inv) (zero_add 1)
      (hext _)
    obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective _ _).2 r'
    rw [Ext.mk₀_comp_mk₀] at hr'
    have hr : r ≫ p = e₃.inv := (Ext.mk₀_bijective _ _).1 hr'
    let sp := ShortComplex.Splitting.ofExactOfSection _ hS.exact (e₃.hom ≫ r) (by simp [hr]) hi
    refine ⟨⟨m + 1, nonempty_iso_biproduct_succ sp e₁ e₃⟩, fun α => ?_⟩
    have h0 : (α.comp (Ext.mk₀ p) (add_zero 1)).comp (Ext.mk₀ e₃.hom) (add_zero 1) = 0 :=
      FurtherTheory.ext_one_unit_eq_zero k _
    obtain ⟨β, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS α (by
      rw [← Ext.comp_mk₀_id (α.comp _ _), ← e₃.hom_inv_id, ← Ext.mk₀_comp_mk₀,
        ← Ext.comp_assoc_of_second_deg_zero, h0, Ext.zero_comp])
    rw [hext β, Ext.zero_comp]

include k in
/-- **In characteristic zero** an object of a finite tensor category lies in every tensor Serre
subcategory exactly when it is a direct sum of copies of the unit object. -/
theorem forall_isSerreTensorSubcategory_iff_of_charZero (X : C) :
    (∀ Q : ObjectProperty C, Q.IsSerreTensorSubcategory → Q X) ↔
      ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) := by
  have := HasExt.standard C
  refine ⟨fun h => (exists_unit_sum_and_ext_eq_zero k
    (IsLocallyFinite.hasFiniteLength (k := k) X) h).1, ?_⟩
  rintro ⟨m, ⟨e⟩⟩ Q hQ
  have := hQ.1
  have := hQ.2.1
  exact Q.prop_of_iso e.symm (prop_biproduct Q _ fun _ => Q.prop_unit)

include k in
/-- **In characteristic zero** a finite tensor category, semisimple or not, is nilpotent exactly when
the unit object is the only simple object of some term of its upper central series. -/
theorem isUpperCentralNilpotent_iff_forall_simple_of_charZero :
    IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Simple X → Supplements.NilpotentSeries.upperCentralTerm C n X →
        Nonempty (X ≅ 𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := simple_tensorUnit_of_isTensor k C
  have hT (P : ObjectProperty C) (hP : Supplements.NilpotentSeries.IsTensorSubcategory P) :
      P.IsClosedUnderSubobjects ∧ P.IsClosedUnderQuotients := by
    refine ⟨hP.2.1, ?_⟩
    first
    | exact hP.2.2.1
    | exact hP.2.2
    | exact hP.2.2.2.1
    | exact hP.2.2.2
    | exact hP.2.2.2.2.1
    | exact hP.2.2.2.2
  have hsub (n : ℕ) {X Y : C} (i : X ⟶ Y) [Mono i]
      (hY : Supplements.NilpotentSeries.upperCentralTerm C n Y) :
      Supplements.NilpotentSeries.upperCentralTerm C n X := by
    cases n with
    | zero => exact trivial
    | succ n =>
      intro Q h₁ h₂
      have := (hT Q (by assumption)).1
      exact Q.prop_of_mono i (hY Q h₁ h₂)
  have hquot (n : ℕ) {X Y : C} (p : X ⟶ Y) [Epi p]
      (hX : Supplements.NilpotentSeries.upperCentralTerm C n X) :
      Supplements.NilpotentSeries.upperCentralTerm C n Y := by
    cases n with
    | zero => exact trivial
    | succ n =>
      intro Q h₁ h₂
      have := (hT Q (by assumption)).2
      exact Q.prop_of_epi p (hX Q h₁ h₂)
  have hU : IsUpperCentralNilpotent C ↔
      ∃ n : ℕ, ∀ X : C, Supplements.NilpotentSeries.upperCentralTerm C n X →
        ∃ m : ℕ, Nonempty (X ≅ ⨁ fun _ : Fin m => 𝟙_ C) := by
    first
    | exact UpperCentral.isUpperCentralNilpotent_iff_exists_unit_sums
    | exact Iff.rfl
  refine hU.trans <| exists_congr fun n => ⟨fun h X hX hn => ?_, fun h X hn => ?_⟩
  · exact nonempty_iso_unit_of_forall_isSerreTensorSubcategory
      ((forall_isSerreTensorSubcategory_iff_of_charZero k X).2 (h X hn))
  · refine (forall_isSerreTensorSubcategory_iff_of_charZero k X).1 fun Q hQ => ?_
    have := hQ.1
    have := hQ.2.1
    have hl := IsLocallyFinite.hasFiniteLength (k := k) X
    induction hl with
    | zero X hX =>
      have : Mono (0 : X ⟶ 𝟙_ C) := ⟨fun f g _ => hX.eq_of_tgt f g⟩
      exact Q.prop_of_mono (0 : X ⟶ 𝟙_ C) Q.prop_unit
    | @step X Y Z i p w hi hp _ hZ ih =>
      obtain ⟨hp⟩ := hp
      have : Epi p := Cofork.IsColimit.epi hp
      have hS : (ShortComplex.mk i p w).ShortExact :=
        { exact := ShortComplex.exact_of_g_is_cokernel _ hp }
      obtain ⟨e⟩ := h Z hZ (hquot n p hn)
      exact Q.prop_X₂_of_shortExact hS (ih (hsub n i hn)) (Q.prop_of_iso e.symm Q.prop_unit)

end FurtherNotions
