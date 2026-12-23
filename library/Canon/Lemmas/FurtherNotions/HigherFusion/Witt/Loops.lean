/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Dominant
import Canon.Lemmas.FurtherNotions.WittBimodule.WittEquivalence
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs

/-!
# Witt equivalences between super vector spaces

A fusion category that is a Witt equivalence over `sVec` between `sVec` and itself is `sVec`, with
both actions by equivalences.

* `TensorCat.DrinfeldCenter.braiding_self_of_iso_unit`: an object of the Drinfeld centre over the
  unit object has trivial self-braiding.
* `TensorCat.IsWittEquivalenceOver.isEquivalence_of_symmetric`: the two actions are equivalences.
* `ShortProofs.HigherFusion.InvertibleContext.isEquivalence_actLeft`: the same in a context of
  invertible bimodules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u₁ u₂ u₃

namespace TensorCat

section Centre

variable {C : Type u₃} [Category.{v} C] [MonoidalCategory C]

/-- The half-braiding of an object with itself is trivial when the object is isomorphic to the unit
object. -/
theorem halfBraiding_self_of_iso_unit {X : C} (b : HalfBraiding X) (g : X ≅ 𝟙_ C) :
    (b.β X).hom = 𝟙 (X ⊗ X) := by
  have h := b.naturality g.hom
  have h' : X ◁ g.hom ≫ (ρ_ X).hom = g.hom ▷ X ≫ (λ_ X).hom := by
    rw [← cancel_mono g.hom, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      ← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]
  rw [HalfBraiding.β_tensorUnit_hom_eq, reassoc_of% h', Iso.hom_inv_id, Category.comp_id] at h
  exact (cancel_mono (g.hom ▷ X)).1 (h.symm.trans (Category.id_comp _).symm)

/-- An object of the Drinfeld centre whose underlying object is the unit object has trivial
self-braiding. -/
theorem DrinfeldCenter.braiding_self_of_iso_unit (Z : DrinfeldCenter C)
    (g : (DrinfeldCenter.forget C).obj Z ≅ 𝟙_ C) : (β_ Z Z).hom = 𝟙 (Z ⊗ Z) :=
  DrinfeldCenter.hom_ext (halfBraiding_self_of_iso_unit (show Center C from Z).2 g)

end Centre

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The underlying object of the odd line under a braided functor from super vector spaces to a
Drinfeld centre has no non-zero morphism to the unit object. -/
theorem hom_forget_fermionLine_eq_zero [MonoidalPreadditive C] [MonoidalLinear k C]
    (G : (SuperVec k).1 ⥤ DrinfeldCenter C) [G.Braided] [G.Additive]
    (f : (DrinfeldCenter.forget C).obj (G.obj (SuperVec.fermionLine k)) ⟶ 𝟙_ C) : f = 0 := by
  by_contra hf
  have := IsLocallyFinite.hasKernels k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k (G ⋙ DrinfeldCenter.forget C)
  have : Simple ((DrinfeldCenter.forget C).obj (G.obj (SuperVec.fermionLine k))) :=
    simple_of_tensor_self_iso_unit k t
  have := isIso_of_hom_simple hf
  have h := DrinfeldCenter.braiding_self_of_iso_unit _ (asIso f)
  rw [SuperVec.braiding_map_fermionLine k G, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul k,
    smul_eq_zero_iff_right two_ne_zero] at h
  refine id_nonzero (𝟙_ C) ?_
  rw [← t.inv_hom_id, ← Category.id_comp t.hom]
  exact (congrArg (fun φ => t.inv ≫ φ ≫ t.hom) (congrArg (DrinfeldCenter.forget C).map h)).trans
    ((congrArg (t.inv ≫ ·) zero_comp).trans comp_zero)

omit [CharZero k] in
/-- A linear monoidal functor out of a copy of super vector spaces is full when it sends the odd
line to an object without non-zero morphisms to the unit object. -/
theorem full_of_hom_fermionLine_eq_zero (e : (SuperVec k).1 ⥤ A) [e.Monoidal] [e.Additive]
    [e.Linear k] [e.Full] [e.Faithful] (he : e.essImage = mugerCenter A)
    (hA : ∀ a : A, mugerCenter A a) (F : A ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k]
    (h : ∀ f : F.obj (e.obj (SuperVec.fermionLine k)) ⟶ 𝟙_ C, f = 0) : F.Full := by
  refine full_of_forall_hom_unit_eq_zero k F fun X _ f hf => ?_
  obtain i | ⟨⟨i⟩⟩ := iso_unit_or_iso_map_fermionLine k e he (hA X)
  · exact i
  · exact (hf ((cancel_epi (F.map i.inv)).1 ((h _).trans comp_zero.symm))).elim

namespace IsWittEquivalenceOver

variable {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {eA : (SuperVec k).1 ⥤ A} [eA.Braided] [eA.Additive] [eA.Linear k] [eA.Full] [eA.Faithful]
  {eB : (SuperVec k).1 ⥤ B} [eB.Braided] [eB.Additive] [eB.Linear k] [eB.Full] [eB.Faithful]
  {L : A ⥤ DrinfeldCenter C} [L.Braided] {R : B ⥤ DrinfeldCenter C} [R.Monoidal]
  {α : eB ⋙ R ≅ eA ⋙ L}

/-- **The only Witt equivalence from super vector spaces to themselves is `sVec`.**  When a fusion
category `C` is a Witt equivalence over `sVec` between two symmetric categories, both act on it by
equivalences. -/
theorem isEquivalence_of_symmetric (h : IsWittEquivalenceOver k eA eB L R α)
    (heA : eA.essImage = mugerCenter A) (heB : eB.essImage = mugerCenter B)
    (hA : ∀ a : A, mugerCenter A a) (hB : ∀ b : B, mugerCenter B b) :
    (L ⋙ DrinfeldCenter.forget C).IsEquivalence ∧
      (R ⋙ DrinfeldCenter.forget C).IsEquivalence := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : L.Additive :=
    ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext (h.linear_left.1.map_add (f := f) (g := g))⟩
  have := h.linear_left.1
  have := h.linear_left.2
  have := h.linear_right.1
  have := h.linear_right.2
  have hψ := hom_forget_fermionLine_eq_zero (eA ⋙ L)
  have hL : (L ⋙ DrinfeldCenter.forget C).Full := full_of_hom_fermionLine_eq_zero eA heA hA _ hψ
  have hR : (R ⋙ DrinfeldCenter.forget C).Full :=
    full_of_hom_fermionLine_eq_zero eB heB hB _ fun f => by
      have i := (DrinfeldCenter.forget C).mapIso (α.app (SuperVec.fermionLine k))
      exact (cancel_epi i.inv).1 ((hψ _).trans comp_zero.symm)
  have h₁ : 𝟙 (𝟙_ C) ≠ 0 := by
    have := IsFusion.simple_unit k C
    exact id_nonzero _
  have := faithful_of_monoidal k (L ⋙ DrinfeldCenter.forget C) h₁
  have := faithful_of_monoidal k (R ⋙ DrinfeldCenter.forget C) h₁
  have h₂ := h.FPdimCat_mul_FPdimCat heA heB
  have h₃ := FPdimCat_le_of_fullyFaithful k (L ⋙ DrinfeldCenter.forget C)
  have h₄ := FPdimCat_le_of_fullyFaithful k (R ⋙ DrinfeldCenter.forget C)
  have h₅ := FPdimCat_pos k C
  have h₆ := FPdimCat_pos k A
  have h₇ := FPdimCat_pos k B
  have := essSurj_of_FPdimCat_le k (L ⋙ DrinfeldCenter.forget C) (by nlinarith)
  have := essSurj_of_FPdimCat_le k (R ⋙ DrinfeldCenter.forget C) (by nlinarith)
  exact ⟨{}, {}⟩

end IsWittEquivalenceOver

end TensorCat

namespace ShortProofs.HigherFusion.InvertibleContext

open TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type}
  {X : HigherFusion.CentralCat.{v, v} k ι (SuperVec k).1}

/-- **The only loop at super vector spaces.**  Let the endomorphisms of the units of two objects of
a context be super vector spaces.  For a simple morphism between these objects, both actions on its
endomorphisms are equivalences. -/
theorem isEquivalence_actLeft (hX : InvertibleContext k X) {i j : ι} (x : X.toGrayCat.hom i j)
    [Simple (𝟙 x)] (hi : (X.central.fn i).IsEquivalence) (hj : (X.central.fn j).IsEquivalence) :
    (X.toGrayCat.actLeft x).IsEquivalence ∧ (X.toGrayCat.actRight x).IsEquivalence := by
  have h := hX.isNondegenerateOver
  have hx := hX.isWittEquivalenceOver x (Simple.not_isZero (𝟙 x))
  have h₁ := hX.isFusion
  have h₂ i := (h i).linear.1
  have h₃ i := (h i).linear.2
  have h₄ i := (h i).fullyFaithful.1
  have h₅ i := (h i).fullyFaithful.2
  have hm := hx.isMultifusion
  have : Simple (𝟙_ (x ⟶ x)) := ‹Simple (𝟙 x)›
  have : IsFusion k (x ⟶ x) :=
    { hm with unit_end := IsLocallyFinite.bijective_algebraMap_end k _ }
  have hs {i : ι} (hi : (X.central.fn i).IsEquivalence) (z : X.toGrayCat.EndUnit i) :
      mugerCenter _ z := (h i).essImage_eq ▸ hi.essSurj.mem_essImage z
  exact hx.isEquivalence_of_symmetric (h j).essImage_eq (h i).essImage_eq (hs hj) (hs hi)

end ShortProofs.HigherFusion.InvertibleContext
