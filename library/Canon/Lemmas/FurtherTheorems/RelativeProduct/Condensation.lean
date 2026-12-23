import Canon.Lemmas.FurtherTheorems.RelativeProduct.FreeOn
import Canon.Lemmas.ModularExtension.EquivalentExtension

/-!
# Condensation of an algebra

Let `t : D ⥤ P` be a monoidal functor and `A` a commutative algebra in the braided category `P`.  A
braided category `Z` with a functor `j : D ⥤ Z` is obtained from `P` by condensing `A` when it is
equivalent to the category of local modules over `A`, and `j` becomes the functor of the free
modules on the values of `t`.

* `FurtherTheorems.RelativeProduct.IsCondensation t A j`: the relation.
* `FurtherTheorems.RelativeProduct.IsCondensation.map`, `.of_isIso`: it is carried along equivalences
  of `P` and isomorphisms of algebras.
* `FurtherTheorems.RelativeProduct.IsCondensation.stage`: condensing an algebra `B` of local modules
  over `A` is the same as condensing its underlying algebra.
* `FurtherTheorems.RelativeProduct.IsCondensation.isEquivalentExtension`: two categories obtained by
  condensing the same algebra are equivalent extensions of `D`.
-/

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory MonoidalCategory Limits MonObj TensorCat TensorCat.LocalMod
  Published.LocalModule

namespace FurtherTheorems.RelativeProduct

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  {Z : Type u₂} [Category.{v₂} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The category `Z` with the functor `j : D ⥤ Z` is obtained from `P` by condensing the algebra
`A`: a linear braided equivalence of `Z` with the category of local `A`-modules takes `j` to the
functor of the free modules on the values of `t : D ⥤ P`. -/
def IsCondensation (t : D ⥤ P) [t.LaxMonoidal] (A : P) [MonObj A] [IsCommMonObj A] (j : D ⥤ Z)
    [j.LaxMonoidal] : Prop :=
  ∃ (H : Z ⥤ LocalMod A) (_ : H.Braided), H.IsEquivalence ∧ H.Additive ∧ H.Linear ℂ ∧
    IsFreeOn t A (j ⋙ H)

namespace IsCondensation

variable {t : D ⥤ P} [t.LaxMonoidal] {A : P} [MonObj A] [IsCommMonObj A] {j : D ⥤ Z}
  [j.LaxMonoidal]

/-- A condensation, along an isomorphism of the functor `t`. -/
theorem of_iso (h : IsCondensation t A j) {t' : D ⥤ P} [t'.LaxMonoidal] (g : t' ≅ t)
    [NatTrans.IsMonoidal g.hom] : IsCondensation t' A j := by
  obtain ⟨H, _, h1, h2, h3, h4⟩ := h
  exact ⟨H, _, h1, h2, h3, h4.of_iso_left g⟩

open scoped Obj in
/-- A condensation, along a linear braided equivalence. -/
theorem map {P' : Type u₃} [Category.{v₃} P'] [Preadditive P'] [Linear ℂ P'] [MonoidalCategory P']
    [BraidedCategory P'] [MonoidalPreadditive P'] [MonoidalLinear ℂ P'] [HasCoequalizers P']
    [∀ X : P', PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P', PreservesColimitsOfSize.{0, 0} (tensorRight X)] (h : IsCondensation t A j)
    (hA : IsSeparableAlgebra A) (F : P ⥤ P') [F.Braided] [F.IsEquivalence] [F.Additive]
    [F.Linear ℂ] : IsCondensation (t ⋙ F) (F.obj A) j := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  let _ := mapBraided F hA
  exact ⟨H ⋙ Published.LocalModule.map F A, inferInstance, inferInstance, inferInstance,
    inferInstance, (h.map hA F).of_iso_right (Functor.associator j H _)⟩

/-- A condensation, along an isomorphism of algebras. -/
theorem of_isIso (h : IsCondensation t A j) {A' : P} [MonObj A'] [IsCommMonObj A'] (f : A' ⟶ A)
    [IsMonHom f] [IsIso f] : IsCondensation t A' j := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  let _ := restrictScalarsBraided f
  exact ⟨H ⋙ restrictScalars f, inferInstance, inferInstance, inferInstance,
    inferInstance, (h.restrictScalars f).of_iso_right (Functor.associator j H _)⟩

section Stage

variable [HasCoequalizers (LocalMod A)]
  [∀ X : LocalMod A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : LocalMod A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] underlyingMonObj isCommMonObj_underlying

/-- **Condensation in stages.**  Let `Z` be obtained by condensing an algebra `B` in the category of
local modules over `A`.  Then it is obtained by condensing the underlying algebra of `B`. -/
theorem stage {s : D ⥤ LocalMod A} [s.LaxMonoidal] {B : LocalMod A} [MonObj B] [IsCommMonObj B]
    (h : IsCondensation s B j) (ht : IsFreeOn t A s) : IsCondensation t B.X j := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  let _ := stageBraided B
  exact ⟨H ⋙ RelativeProduct.stage B, inferInstance, inferInstance, inferInstance,
    inferInstance, (ht.stage h).of_iso_right (Functor.associator j H _)⟩

end Stage

/-- **Condensation is unique.**  Two categories that are obtained by condensing the same algebra are
equivalent extensions. -/
theorem isEquivalentExtension {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [BraidedCategory D] {t : D ⥤ P} [t.LaxMonoidal] {j : D ⥤ Z} [j.Braided]
    (h : IsCondensation t A j) {Z' : Type u₃} [Category.{v₃} Z'] [Preadditive Z'] [Linear ℂ Z']
    [MonoidalCategory Z'] [BraidedCategory Z'] {j' : D ⥤ Z'} [j'.Braided]
    (h' : IsCondensation t A j') : IsEquivalentExtension j j' := by
  obtain ⟨H, _, _, _, _, h⟩ := h
  obtain ⟨H', _, _, _, _, h'⟩ := h'
  obtain ⟨φ, hφ⟩ := h.exists_iso h'
  exact ((IsEquivalentExtension.comp_equivalence j H).trans (.of_iso φ)).trans
    (IsEquivalentExtension.comp_equivalence j' H').symm

end IsCondensation

end FurtherTheorems.RelativeProduct
