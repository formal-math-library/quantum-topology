import Canon.HigherCat.NFold
import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.VertexPower

/-!
# The underlying n-fold Segal space of a diagram of points

If every level of an n-uple simplicial space is a terminal simplicial set, then so is every
level of its underlying n-fold Segal space, in any number of directions: a homotopy fibre
product of points is a point. The natural map to the original space is then an isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

open NUpleSimplicialSpace

/-- The simplicial set of paths in a terminal simplicial set is terminal. -/
noncomputable def pathSpace.isTerminal {Z : SSet.{u}} (hZ : IsTerminal Z) :
    IsTerminal (pathSpace Z) :=
  IsTerminal.ofUniqueHom (fun _ => MonoidalClosed.curry (hZ.from _))
    fun _ _ => MonoidalClosed.uncurry_injective (hZ.hom_ext _ _)

/-- A homotopy fibre product of terminal simplicial sets is terminal. -/
noncomputable def hoPullback.isTerminal {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsTerminal X) (hY : IsTerminal Y) (hZ : IsTerminal Z) :
    IsTerminal (hoPullback f g) :=
  IsTerminal.ofUniqueHom
    (fun K => hoPullback.lift (a := hX.from K) (b := hY.from K) (hZ.hom_ext _ _))
    fun _ _ => hoPullback.hom_ext (hX.hom_ext _ _) (hY.hom_ext _ _)
      ((pathSpace.isTerminal hZ).hom_ext _ _)

/-- A power of a terminal simplicial set by the set of vertices of a simplex is terminal. -/
def vertexPower.isTerminal (a : SimplexCategoryᵒᵖ) {A : SSet.{u}} (hA : IsTerminal A) :
    IsTerminal ((vertexPower.obj a).obj A) :=
  IsTerminal.ofUniqueHom (fun K => vertexPower.lift a fun _ => hA.from K)
    fun _ _ => vertexPower.hom_ext fun _ => hA.hom_ext _ _

/-- If every level of an n-uple simplicial space is terminal, then so is every level of its
underlying n-fold Segal space. -/
theorem nonempty_isTerminal_underlyingSegal_obj_obj :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n), (∀ k, Nonempty (IsTerminal (X.obj k))) →
      ∀ k, Nonempty (IsTerminal (((underlyingSegal n).obj X).obj k))
  | 0, _, hX, k => hX k
  | 1, _, hX, k => hX k
  | n + 2, X, hX, k => by
    have hR : ∀ (a : SimplexCategoryᵒᵖ) (κ : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        Nonempty (IsTerminal ((((restrictObjects (n + 1)).obj
          ((splitFirst (n + 1)).obj X)).obj a).obj κ)) := fun a κ =>
      ⟨hoPullback.isTerminal _ _ (hX _).some (vertexPower.isTerminal a (hX _).some)
        (vertexPower.isTerminal a (hX _).some)⟩
    exact nonempty_isTerminal_underlyingSegal_obj_obj (n + 1)
      (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op (k.unop 0)))
      (hR _) (op fun j => k.unop j.succ)

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A terminal simplicial set is a Kan complex. -/
theorem kanComplex_of_isTerminal {W : SSet.{u}} (h : IsTerminal W) : SSet.KanComplex W :=
  (isFibrant_iff_of_isTerminal (𝟙 W) h).2 inferInstance

/-- A simplicial space all of whose levels are terminal is a Segal space. -/
theorem isSegalSpace_of_forall_isTerminal (S : SimplicialObject SSet.{u})
    (hS : ∀ m, Nonempty (IsTerminal (S.obj m))) : IsSegalSpace S := by
  have hK : ∀ m : SimplexCategoryᵒᵖ, SSet.KanComplex (S.obj m) := fun m =>
    kanComplex_of_isTerminal (hS m).some
  refine ⟨fun n => hK _, fun m n => ?_⟩
  have := hK (op ⦋m⦌)
  have := hK (op ⦋n⦌)
  have := hK (op ⦋0⦌)
  refine .of_isWeakEquivalence_lift ((hS _).some.hom_ext _ _) ?_
  exact @isWeakEquivalence_of_isIso _ _ _ (isIso_of_isTerminal (hS _).some
    (hoPullback.isTerminal _ _ (hS _).some (hS _).some (hS _).some) _)

/-- An n-uple simplicial space all of whose levels are terminal is an n-fold Segal space. -/
theorem isNFoldSegal_of_forall_isTerminal {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, Nonempty (IsTerminal (X.obj k))) : IsNFoldSegal X := by
  refine ⟨fun i k => isSegalSpace_of_forall_isTerminal _ fun m => hX _, fun i k l => ?_⟩
  exact @isWeakEquivalence_of_isIso _ _ _ (isIso_of_isTerminal (hX _).some (hX _).some _)

/-- The underlying n-fold Segal space of a diagram of points is an n-fold Segal space. -/
theorem isNFoldSegal_underlyingSegal_of_isTerminal (n : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, Nonempty (IsTerminal (X.obj k))) : IsNFoldSegal ((underlyingSegal n).obj X) :=
  isNFoldSegal_of_forall_isTerminal _ (nonempty_isTerminal_underlyingSegal_obj_obj n X hX)

/-- If every level of an n-uple simplicial space is terminal, the natural map from its
underlying n-fold Segal space is an isomorphism: nothing is discarded from a diagram of
points. -/
theorem isIso_underlyingSegalCounit_of_isTerminal (n : ℕ) (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, Nonempty (IsTerminal (X.obj k))) :
    IsIso ((underlyingSegalCounit n).app X) := by
  have : ∀ k, IsIso (((underlyingSegalCounit n).app X).app k) := fun k =>
    isIso_of_isTerminal (nonempty_isTerminal_underlyingSegal_obj_obj n X hX k).some
      (hX k).some _
  exact NatIso.isIso_of_isIso_app _

end HigherCat
