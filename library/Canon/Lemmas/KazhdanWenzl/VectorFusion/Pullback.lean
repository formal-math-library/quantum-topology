/-
The simple objects of a tensor category with a generator, embedded in a semisimple one.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# Simple objects along an embedding

Let `F` embed a semisimple tensor category with a generator `V` in another one, and let `L` be a
family of simple objects there that contains the unit and with an object also the summands of its
tensor product with `F V`, each object being reached in this way from the unit. Then the simple
objects of the first category are the objects that `F` takes to the members of the family.

* `TubaWenzl.exists_pullback_family`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Module

universe w v u v₂ u₂

namespace TubaWenzl

variable (k : Type w) [Field k] [IsAlgClosed k] {A : Type u} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [IsTensor k A] [IsSemisimple A] {Q : Type u₂}
  [Category.{v₂} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q] [IsTensor k Q]
  [IsSemisimple Q] (F : A ⥤ Q) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

omit [IsAlgClosed k] [MonoidalCategory A] [IsTensor k A] [IsSemisimple A] [MonoidalCategory Q]
  [IsTensor k Q] [IsSemisimple Q] in
/-- A full and faithful linear functor preserves the dimensions of the spaces of morphisms. -/
theorem finrank_map_hom (X Y : A) : finrank k (F.obj X ⟶ F.obj Y) = finrank k (X ⟶ Y) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

include k in
/-- Such a functor between semisimple tensor categories preserves and reflects simple objects. -/
theorem simple_obj_iff (X : A) : Simple (F.obj X) ↔ Simple X := by
  have hA : ∀ X Y : A, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hQ : ∀ X Y : Q, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  let := IsLocallyFinite.toAbelian k A
  let := IsLocallyFinite.toAbelian k Q
  constructor
  · intro h
    refine simple_of_finrank_end_eq_one k X ?_
    rw [← finrank_map_hom k F, finrank_endomorphism_simple_eq_one]
  · intro h
    refine simple_of_finrank_end_eq_one k (F.obj X) ?_
    rw [finrank_map_hom k F, finrank_endomorphism_simple_eq_one]

omit [F.Linear k] [F.Full] [F.Faithful] [IsAlgClosed k] [MonoidalCategory Q] [IsTensor k Q]
  [IsSemisimple Q] [Linear k Q] in
include k in
/-- A nonzero morphism into the image of an object under an additive functor is nonzero on a simple
summand of the object. -/
theorem exists_simple_of_hom_obj {W : Q} {P : A} (h : Nontrivial (W ⟶ F.obj P)) :
    ∃ S : A, Simple S ∧ Nontrivial (S ⟶ P) ∧ Nontrivial (W ⟶ F.obj S) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k P
  obtain ⟨g, hg⟩ := exists_ne (0 : W ⟶ F.obj P)
  by_contra hne
  push Not at hne
  have h0 (i : Fin n) : g ≫ F.map (e.hom ≫ b.π i) = 0 := by
    have := hne (S i) (hS i) ⟨b.ι i ≫ e.inv, 0, fun h0 => ?_⟩
    · exact Subsingleton.elim _ _
    · have := hS i
      refine id_nonzero (S i) ?_
      rw [← bicone_ι_π_self b i, ← Iso.inv_hom_id_assoc e (b.π i), ← Category.assoc, h0, zero_comp]
  refine hg ?_
  have h1 : 𝟙 P = ∑ i, (e.hom ≫ b.π i) ≫ b.ι i ≫ e.inv := by
    have h2 : e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv = 𝟙 P := by
      rw [IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
    simp only [← h2, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [← Category.comp_id g, ← F.map_id, h1, F.map_sum, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [F.map_comp, ← Category.assoc, h0, zero_comp]

variable [BraidedCategory A] [F.Monoidal] {V : A} {ι : Type*} {S : Set ι} {o : ι} {L : ι → Q}

include k in
/-- The simple summands of the tensor powers of the generator go to members of the family. -/
theorem exists_iso_of_hom_tensorPow (ho : o ∈ S) (hunit : Nonempty (𝟙_ Q ≅ L o))
    (hclosed : ∀ x ∈ S, ∀ Z : Q, Simple Z → Nontrivial (Z ⟶ L x ⊗ F.obj V) →
      ∃ y ∈ S, Nonempty (Z ≅ L y)) (e : ℕ) (T : A) [Simple T]
    (hT : Nontrivial (T ⟶ BraidRep.tensorPow V e)) : ∃ x ∈ S, Nonempty (F.obj T ≅ L x) := by
  have : MonoidalPreadditive A := IsMultitensor.monoidalPreadditiveB k
  induction e generalizing T with
  | zero =>
    have : Nontrivial (T ⟶ 𝟙_ A) := hT
    obtain ⟨f, hf⟩ := exists_ne (0 : T ⟶ 𝟙_ A)
    have := simple_unit k (C := A)
    let := IsLocallyFinite.toAbelian k A
    have := isIso_of_hom_simple hf
    exact ⟨o, ho, ⟨F.mapIso (asIso f) ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ hunit.some⟩⟩
  | succ e ih =>
    have : Nontrivial (T ⟶ V ⊗ BraidRep.tensorPow V e) := hT
    have h1 : Nontrivial (T ⟶ (tensorRight V).obj (BraidRep.tensorPow V e)) :=
      ((Iso.refl T).homCongr (β_ V (BraidRep.tensorPow V e))).symm.nontrivial
    obtain ⟨T', hT', h2, h3⟩ := exists_simple_of_hom_obj k (tensorRight V) h1
    obtain ⟨x, hx, ⟨i⟩⟩ := ih T' h2
    refine hclosed x hx (F.obj T) ((simple_obj_iff k F T).2 ‹_›) ?_
    have : Nontrivial (T ⟶ T' ⊗ V) := h3
    have h4 : Nontrivial (F.obj T ⟶ F.obj (T' ⊗ V)) := F.map_injective.nontrivial
    exact ((Iso.refl _).homCongr ((Functor.Monoidal.μIso F T' V).symm ≪≫
      whiskerRightIso i (F.obj V))).symm.nontrivial

omit [BraidedCategory A] in
include k in
/-- The members of the family that are reached from the unit come from objects of the first
category. -/
theorem exists_obj_iso (hunit : Nonempty (𝟙_ Q ≅ L o)) (hL : ∀ x ∈ S, Simple (L x)) {x : ι}
    (hx : Relation.ReflTransGen (fun x y => y ∈ S ∧ Nontrivial (L y ⟶ L x ⊗ F.obj V)) o x) :
    ∃ Z : A, Nonempty (F.obj Z ≅ L x) := by
  induction hx with
  | refl => exact ⟨𝟙_ A, ⟨(Functor.Monoidal.εIso F).symm ≪≫ hunit.some⟩⟩
  | @tail x y _ h ih =>
    obtain ⟨Z, ⟨i⟩⟩ := ih
    have := h.2
    have h1 : Nontrivial (L y ⟶ F.obj (Z ⊗ V)) :=
      ((Iso.refl _).homCongr ((Functor.Monoidal.μIso F Z V).symm ≪≫
        whiskerRightIso i (F.obj V))).nontrivial
    obtain ⟨T, hT, -, h2⟩ := exists_simple_of_hom_obj k F h1
    obtain ⟨f, hf⟩ := exists_ne (0 : L y ⟶ F.obj T)
    have := hL y h.1
    have := (simple_obj_iff k F T).2 hT
    let := IsLocallyFinite.toAbelian k Q
    have := isIso_of_hom_simple hf
    exact ⟨T, ⟨(asIso f).symm⟩⟩

include k in
/-- **The simple objects along an embedding.** If the generator `V` of the first category is taken
to an object whose products with the members of a family of simple objects decompose into members,
and if every member is reached from the unit, then the simple objects of the first category are
those that are taken to the members of the family. -/
theorem exists_pullback_family
    (hgen : ∀ Y : A, ∃ (l : ℕ) (e : Fin l → ℕ) (i : ∀ j, Y ⟶ BraidRep.tensorPow V (e j))
      (p : ∀ j, BraidRep.tensorPow V (e j) ⟶ Y), ∑ j, i j ≫ p j = 𝟙 Y)
    (ho : o ∈ S) (hunit : Nonempty (𝟙_ Q ≅ L o)) (hL : ∀ x ∈ S, Simple (L x))
    (hinj : ∀ x ∈ S, ∀ y ∈ S, Nonempty (L x ≅ L y) → x = y)
    (hclosed : ∀ x ∈ S, ∀ Z : Q, Simple Z → Nontrivial (Z ⟶ L x ⊗ F.obj V) →
      ∃ y ∈ S, Nonempty (Z ≅ L y))
    (hreach : ∀ x ∈ S,
      Relation.ReflTransGen (fun x y => y ∈ S ∧ Nontrivial (L y ⟶ L x ⊗ F.obj V)) o x) :
    ∃ L' : ι → A, (∀ x ∈ S, Nonempty (F.obj (L' x) ≅ L x)) ∧ Nonempty (𝟙_ A ≅ L' o) ∧
      (∀ x ∈ S, Simple (L' x)) ∧ (∀ Z : A, Simple Z → ∃! x, x ∈ S ∧ Nonempty (Z ≅ L' x)) ∧
      ∀ x ∈ S, ∀ y ∈ S, finrank k (L' y ⟶ L' x ⊗ V) = finrank k (L y ⟶ L x ⊗ F.obj V) := by
  have hex : ∀ x, ∃ Z : A, x ∈ S → Nonempty (F.obj Z ≅ L x) := fun x => by
    by_cases hx : x ∈ S
    · obtain ⟨Z, hZ⟩ := exists_obj_iso k F hunit hL (hreach x hx)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨𝟙_ A, fun h => absurd h hx⟩
  choose L' hL' using hex
  refine ⟨L', hL', ?_, fun x hx => ?_, fun Z hZ => ?_, fun x hx y hy => ?_⟩
  · obtain ⟨i⟩ := hL' o ho
    exact ⟨F.preimageIso ((Functor.Monoidal.εIso F).symm ≪≫ hunit.some ≪≫ i.symm)⟩
  · obtain ⟨i⟩ := hL' x hx
    have := hL x hx
    exact (simple_obj_iff k F _).1 (Simple.of_iso i)
  · obtain ⟨l, e, i, p, h⟩ := hgen Z
    obtain ⟨j, hj⟩ : ∃ j, i j ≠ 0 := by
      by_contra hne
      push Not at hne
      exact id_nonzero Z (h.symm.trans (Finset.sum_eq_zero fun j _ => by rw [hne j, zero_comp]))
    obtain ⟨x, hx, ⟨f⟩⟩ := exists_iso_of_hom_tensorPow k F ho hunit hclosed (e j) Z
      ⟨i j, 0, hj⟩
    obtain ⟨f'⟩ := hL' x hx
    refine ⟨x, ⟨hx, ⟨F.preimageIso (f ≪≫ f'.symm)⟩⟩, ?_⟩
    rintro y ⟨hy, ⟨g⟩⟩
    obtain ⟨g'⟩ := hL' y hy
    exact hinj y hy x hx ⟨g'.symm ≪≫ F.mapIso g.symm ≪≫ f⟩
  · obtain ⟨i⟩ := hL' x hx
    obtain ⟨j⟩ := hL' y hy
    rw [← finrank_map_hom k F]
    exact (Linear.homCongr k j ((Functor.Monoidal.μIso F _ V).symm ≪≫
      whiskerRightIso i (F.obj V))).finrank_eq

end TubaWenzl
