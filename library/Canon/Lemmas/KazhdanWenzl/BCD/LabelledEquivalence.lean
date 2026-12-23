/-
Two categories labelled by one set of diagrams, with power towers for the same parameters, are
braided equivalent.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.TowerEquivalence

/-!
# Uniqueness of a labelled category

* `TubaWenzl.Tower.exists_braided_equivalence_of_labelled`: two semisimple braided multitensor
  categories whose simple objects are labelled by the same set `S` of Young diagrams under the
  one-box rule, with nondegenerate power towers for the same parameters and the same scalar on
  the objects of the one-box diagram, are braided equivalent, respecting these objects, if some
  category labelled by `S` has a nondegenerate generated tower with these parameters.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory Limits TensorCat KazhdanWenzl

universe w v u v' u' v'' u''

variable {k : Type w} [Field k] [IsAlgClosed k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasKernels C]
  [∀ Y Z : C, FiniteDimensional k (Y ⟶ Z)] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C]
  {C' : Type u'} [Category.{v'} C'] [Preadditive C'] [Linear k C'] [HasKernels C']
  [∀ Y Z : C', FiniteDimensional k (Y ⟶ Z)] [MonoidalCategory C'] [MonoidalPreadditive C']
  [MonoidalLinear k C'] [BraidedCategory C']
  {D : Type u''} [Category.{v''} D] [Preadditive D] [Linear k D] [HasKernels D]
  [∀ Y Z : D, FiniteDimensional k (Y ⟶ Z)] [MonoidalCategory D] [MonoidalPreadditive D]
  [BraidedCategory D]

namespace Tower

/-- **Uniqueness of a labelled category.** Let two semisimple braided multitensor categories be
labelled by a set `S` of diagrams connected below, with nondegenerate power
towers for the same parameters and the same scalar `γ` on the objects of the one-box diagram. If a
third category labelled by `S` has a nondegenerate tower with these parameters that is generated,
the first two are braided equivalent by an equivalence that respects these objects. -/
theorem exists_braided_equivalence_of_labelled [CharZero k] [IsMultitensor k C] [IsSemisimple C]
    [IsMultitensor k C'] [IsSemisimple C'] {S : Set YoungDiagram}
    (hS : IsConnectedBelow S) {Y : YoungDiagram → C} (hY : IsBoxRuleLabelling S Y)
    {Y' : YoungDiagram → C'} (hY' : IsBoxRuleLabelling S Y') {Z : YoungDiagram → D}
    (hZ : IsBoxRuleLabelling S Z) {T : Tower P fun n => End (lpow (Y oneBox) n)}
    {T' : Tower P fun n => End (lpow (Y' oneBox) n)}
    {p : ExactPairing (Y oneBox) (Y oneBox)} {p' : ExactPairing (Y' oneBox) (Y' oneBox)}
    (hγ : γ ≠ 0) (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ)
    (hnd : T.IsNondegenerate) (hnd' : T'.IsNondegenerate)
    (T₀ : Tower P fun n => End (lpow (Z oneBox) n)) (h₀ : T₀.IsNondegenerate)
    (hgen : ∀ n, Function.Surjective (T₀.genHom n)) :
    ∃ (F : C ⥤ C') (_ : F.Braided),
      IsBraidedEquivalence k F ∧ Nonempty (F.obj (Y oneBox) ≅ Y' oneBox) :=
  haveI : ∀ n, Module.Finite k (End (lpow (Y oneBox) n)) := fun n =>
    inferInstanceAs (Module.Finite k (lpow (Y oneBox) n ⟶ lpow (Y oneBox) n))
  haveI : ∀ n, Module.Finite k (End (lpow (Y' oneBox) n)) := fun n =>
    inferInstanceAs (Module.Finite k (lpow (Y' oneBox) n ⟶ lpow (Y' oneBox) n))
  exists_braided_equivalence (fun W hW => exists_retract_lpow k hY hS W hW)
    (fun W hW => exists_retract_lpow k hY' hS W hW)
    (fun _ _ hm => hom_lpow_eq_zero_of_not_modEq k hY hm)
    (fun _ _ hm => hom_lpow_eq_zero_of_not_modEq k hY' hm) hγ hT hT' hnd hnd' T₀ h₀ hgen
    (fun n => ((finrank_end_lpow k hY n).trans (finrank_end_lpow k hZ n).symm).le)
    fun n => ((finrank_end_lpow k hY' n).trans (finrank_end_lpow k hZ n).symm).le

end Tower

end TubaWenzl
