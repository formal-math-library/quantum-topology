/-
Uniqueness of a labelled category from towers whose traces are not yet known to be tracial.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Canon.Lemmas.KazhdanWenzl.BCD.LabelledEquivalence

/-!
# Uniqueness of a labelled category

The tower of the tensor powers of a generating object has a trace that kills no nonzero right
ideal; that it is tracial follows only once the tower is reached by its generators. A labelled
category with a nondegenerate generated tower gives both.

* `TubaWenzl.Tower.isNondegenerate_of_labelled`: the tower of a labelled category is then
  nondegenerate.
* `TubaWenzl.Tower.exists_equivalence_of_reference`: two labelled categories with towers for the
  same parameters are then braided equivalent.
-/

namespace TubaWenzl.Tower

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

universe w v u v' u' v'' u''

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C'] [BraidedCategory C']
  {D : Type u''} [Category.{v''} D] [Preadditive D] [Linear k D] [HasKernels D]
  [∀ Y Z : D, FiniteDimensional k (Y ⟶ Z)] [MonoidalCategory D] [MonoidalPreadditive D]
  [BraidedCategory D] {S : Set YoungDiagram} {Y : YoungDiagram → C} {Z : YoungDiagram → D}

omit [CharZero k] [MonoidalLinear k C] in
/-- Beside a labelled category with a nondegenerate generated tower, the tower of a category with
the same labels is nondegenerate as soon as its bottom level is the field and its trace kills no
nonzero right ideal. -/
theorem isNondegenerate_of_labelled [IsMultitensor k C] [IsSemisimple C]
    (hY : IsBoxRuleLabelling S Y) (hZ : IsBoxRuleLabelling S Z)
    (T : Tower P fun n => End (lpow (Y oneBox) n))
    (hbot : Function.Bijective (algebraMap k (End (lpow (Y oneBox) 0))))
    (hright : ∀ n (x : End (lpow (Y oneBox) n)), (∀ y, T.trace n (x * y) = 0) → x = 0)
    (T₀ : Tower P fun n => End (lpow (Z oneBox) n)) (h₀ : T₀.IsNondegenerate)
    (hgen : ∀ n, Function.Surjective (T₀.genHom n)) : T.IsNondegenerate := by
  have : ∀ n, Module.Finite k (End (lpow (Y oneBox) n)) := fun n =>
    IsLocallyFinite.finite_hom (k := k) (lpow (Y oneBox) n) (lpow (Y oneBox) n)
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  have hs := T.genHom_surjective_of_finrank_le T₀ hbot.injective h₀ hgen fun n =>
    ((finrank_end_lpow k hY n).trans (finrank_end_lpow k hZ n).symm).le
  exact ⟨hbot, T.trace_comm_of_surjective T₀ h₀ hs, hright⟩

/-- **Uniqueness.** Two semisimple braided tensor categories labelled by a set connected below, with
power towers for the same parameters and scalar whose traces kill no nonzero right ideal, are
braided equivalent when a third labelled category has a nondegenerate generated tower for these
parameters. -/
theorem exists_equivalence_of_reference [IsMultitensor k C] [IsSemisimple C]
    [IsMultitensor k C'] [IsSemisimple C'] (hS : IsConnectedBelow S)
    (hY : IsBoxRuleLabelling S Y) {Y' : YoungDiagram → C'} (hY' : IsBoxRuleLabelling S Y')
    (hZ : IsBoxRuleLabelling S Z) {T : Tower P fun n => End (lpow (Y oneBox) n)}
    {T' : Tower P fun n => End (lpow (Y' oneBox) n)}
    {p : ExactPairing (Y oneBox) (Y oneBox)} {p' : ExactPairing (Y' oneBox) (Y' oneBox)}
    (hγ : γ ≠ 0) (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hbot : Function.Bijective (algebraMap k (End (lpow (Y oneBox) 0))))
    (hright : ∀ n (x : End (lpow (Y oneBox) n)), (∀ y, T.trace n (x * y) = 0) → x = 0)
    (hbot' : Function.Bijective (algebraMap k (End (lpow (Y' oneBox) 0))))
    (hright' : ∀ n (x : End (lpow (Y' oneBox) n)), (∀ y, T'.trace n (x * y) = 0) → x = 0)
    (T₀ : Tower P fun n => End (lpow (Z oneBox) n)) (h₀ : T₀.IsNondegenerate)
    (hgen : ∀ n, Function.Surjective (T₀.genHom n)) :
    ∃ (F : C ⥤ C') (_ : F.Braided),
      IsBraidedEquivalence k F ∧ Nonempty (F.obj (Y oneBox) ≅ Y' oneBox) :=
  haveI := IsLocallyFinite.hasKernels k C
  haveI := IsLocallyFinite.hasKernels k C'
  haveI : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  haveI : ∀ A B : C', FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  exists_braided_equivalence_of_labelled hS hY hY' hZ hγ hT hT'
    (isNondegenerate_of_labelled hY hZ T hbot hright T₀ h₀ hgen)
    (isNondegenerate_of_labelled hY' hZ T' hbot' hright' T₀ h₀ hgen) T₀ h₀ hgen

end TubaWenzl.Tower
