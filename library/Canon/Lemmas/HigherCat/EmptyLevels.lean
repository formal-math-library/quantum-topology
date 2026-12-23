import Canon.HigherCat.NFold
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.EmptySource

/-!
# Uple simplicial spaces with empty levels

An n-uple simplicial space all of whose levels are empty is an n-fold Segal space: a map
between empty simplicial sets is an isomorphism. The underlying n-fold Segal space of such a
space has empty levels too, since it maps to it.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- A simplicial space all of whose levels are empty is a Segal space. -/
theorem isSegalSpace_of_forall_isEmpty (S : SimplicialObject SSet.{u})
    (hS : ∀ m, IsEmpty ((S.obj m) _⦋0⦌)) : IsSegalSpace S := by
  have hK : ∀ m : SimplexCategoryᵒᵖ, SSet.KanComplex (S.obj m) := fun m => by
    have := hS m
    exact kanComplex_of_isEmpty _
  refine ⟨fun n => hK _, fun m n => ?_⟩
  have := hS (op ⦋m + n⦌)
  have := hS (op ⦋m⦌)
  have hP : IsEmpty ((hoPullback (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) _⦋0⦌) :=
    ⟨fun x => isEmptyElim ((hoPullback.fst _ _).app _ x)⟩
  have := hK (op ⦋m⦌)
  have := hK (op ⦋n⦌)
  have := hK (op ⦋0⦌)
  refine .of_isWeakEquivalence_lift (hom_ext_of_isEmpty_vertices _ _) ?_
  have := @isIso_of_isEmpty_vertices _ _ (hoPullback.lift (a := S.map
    (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op) (b := S.map
    (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
    (f := S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
    (g := S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) (hom_ext_of_isEmpty_vertices _ _)) hP
  exact isWeakEquivalence_of_isIso _

/-- An n-uple simplicial space all of whose levels are empty is an n-fold Segal space. -/
theorem isNFoldSegal_of_forall_isEmpty {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, IsEmpty ((X.obj k) _⦋0⦌)) : IsNFoldSegal X := by
  refine ⟨fun i k => isSegalSpace_of_forall_isEmpty _ fun m => hX _, fun i k l => ?_⟩
  have := @isIso_of_isEmpty_vertices _ _ (((freezeFunctor i k).op ⋙ X).map (toZero l).op) (hX _)
  exact isWeakEquivalence_of_isIso _

/-- The underlying n-fold Segal space of an n-uple simplicial space with empty levels has
empty levels. -/
theorem isEmpty_underlyingSegal_obj_of_isEmpty (n : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, IsEmpty ((X.obj k) _⦋0⦌)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsEmpty ((((underlyingSegal n).obj X).obj k) _⦋0⦌) :=
  ⟨fun x => (hX k).false ((((underlyingSegalCounit n).app X).app k).app _ x)⟩

/-- The underlying n-fold Segal space of an n-uple simplicial space with empty levels is an
n-fold Segal space. -/
theorem isNFoldSegal_underlyingSegal_of_isEmpty (n : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, IsEmpty ((X.obj k) _⦋0⦌)) : IsNFoldSegal ((underlyingSegal n).obj X) :=
  isNFoldSegal_of_forall_isEmpty _ (isEmpty_underlyingSegal_obj_of_isEmpty n X hX)

end HigherCat
