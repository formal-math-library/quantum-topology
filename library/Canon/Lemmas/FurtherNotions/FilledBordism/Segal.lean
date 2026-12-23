/-
Arrows between filled surfaces glue in exactly one way.
-/
import Canon.Lemmas.Bordism.Higher.ColouredBoundary.Segal
import Canon.Lemmas.HigherCat.ClosedCellsGluing
import Canon.FurtherNotions.FilledBordism

/-!
# The strict Segal condition for filled cobordisms

Bordisms with coloured boundary that agree on the part between them are the parts of exactly one
bordism.  Hence this holds for the closed 3-morphisms and the bordisms between them.  So two arrows
between fillings that meet at an object are the short sides of exactly one triangle.

## Main results

* `FurtherNotions.isPullback_filledBord`: the strict Segal condition for filled cobordisms.
* `FurtherNotions.existsUnique_triangle`: arrows between fillings glue.
-/

open Bundle CategoryTheory Opposite Limits HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace AdditionalLemmas.PBordSegal
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace FurtherNotions

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

variable (E) in
/-- **The strict Segal condition** for filled cobordisms: a row of `p + q` of them is the same as
one of `p` and one of `q` that agree on the object between them. -/
theorem isPullback_filledBord (p q : ℕ) (m : SegalGamma) :
    IsPullback
      (((filledBord E).obj m).zeroSlice.map
        (SimplexCategory.subinterval 0 p (by omega) : ⦋p⦌ ⟶ ⦋p + q⦌).op)
      (((filledBord E).obj m).zeroSlice.map
        (SimplexCategory.subinterval p q le_rfl : ⦋q⦌ ⟶ ⦋p + q⦌).op)
      (((filledBord E).obj m).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
      (((filledBord E).obj m).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op) := by
  have key (m : SegalGamma) : GluesOver (n := 1)
      (((consFunctor 0).map ((SimplexCategory.subinterval 0 p (by omega), 𝟙 (zeroIndex 0)) :
        (⦋p⦌, zeroIndex 0) ⟶ (⦋p + q⦌, zeroIndex 0))).op)
      (((consFunctor 0).map ((SimplexCategory.subinterval p q le_rfl, 𝟙 (zeroIndex 0)) :
        (⦋q⦌, zeroIndex 0) ⟶ (⦋p + q⦌, zeroIndex 0))).op)
      (((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p), 𝟙 (zeroIndex 0)) :
        (⦋0⦌, zeroIndex 0) ⟶ (⦋p⦌, zeroIndex 0))).op)
      (((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋q⦌ 0, 𝟙 (zeroIndex 0)) :
        (⦋0⦌, zeroIndex 0) ⟶ (⦋q⦌, zeroIndex 0))).op)
      3 ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj m) := by
    intro a b c
    refine PBordStrBdryGamma.isPullback_map (i := 3) ?_ ?_ ?_ m
    · refine Quiver.Hom.unop_inj (funext fun j => ?_)
      fin_cases j
      · rfl
      · rfl
      · rfl
      · exact const_last_subinterval_eq p q (by omega) le_rfl
    · exact isConcat_map (F := 𝟭 _) rfl p q
    · intro j hj
      fin_cases j
      · exact isRepeat_map (F := (Functor.const _).obj a.unop) rfl p q
      · exact isRepeat_map (F := (Functor.const _).obj b.unop) rfl p q
      · exact isRepeat_map (F := (Functor.const _).obj c.unop) rfl p q
      · exact absurd rfl hj
  exact isPullback_relLooping (n := 1) (k := 3) _ (key (0 : ℕ)) (key m)

/-- **Arrows between fillings glue**: two arrows that meet at an object are the short sides of
exactly one triangle. -/
theorem existsUnique_triangle {c c' : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    (h : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice c') :
    ∃! T : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌,
      (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 2).op).app (op ⦋0⦌) T = c ∧
        (((filledBord E).obj (1 : ℕ)).zeroSlice.map (SimplexCategory.δ 0).op).app (op ⦋0⦌) T =
          c' := by
  have h₂ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) =
      SimplexCategory.δ (2 : Fin 3) := by
    ext x
    fin_cases x <;> rfl
  have h₀ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl =
      SimplexCategory.δ (0 : Fin 3) := by
    ext x
    fin_cases x <;> rfl
  have key := isPullback_filledBord E 1 1 (1 : ℕ)
  rw [h₂, h₀] at key
  obtain ⟨-, hi, hs⟩ := (Types.isPullback_iff _ _ _ _).1 (key.map ((evaluation _ _).obj (op ⦋0⦌)))
  obtain ⟨T, hT⟩ := hs c c' h
  exact ⟨T, hT, fun T' hT' => hi _ _ ⟨hT'.1.trans hT.1.symm, hT'.2.trans hT.2.symm⟩⟩

end FurtherNotions
