import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.DiscreteMapSpace
import Canon.Lemmas.HigherCat.ToInvSpace

/-!
# Nerves of categories as complete Segal spaces

The nerve of a category `C`, viewed as a simplicial space with discrete levels, is a Segal
space. Its invertible arrows are the isomorphisms of `C`, and it is a complete Segal space
exactly when every isomorphism of `C` is an identity arrow. So nerves of partially ordered sets
are complete Segal spaces, while the nerve of the category with two different isomorphic objects
is a Segal space that is not complete.

## Main results

* `HigherCat.isSegalSpace_comp_discrete_of_isStrictSegal`
* `HigherCat.isInvertible_nerve_comp_discrete_iff`
* `HigherCat.isCompleteSegalSpace_nerve_comp_discrete_iff`
* `HigherCat.isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder`
* `HigherCat.not_isCompleteSegalSpace_nerve_comp_discrete_codiscrete_bool`
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite

/-- A strict Segal simplicial set, such as the nerve of a category, is a Segal space when viewed
as a simplicial space with discrete levels. -/
theorem isSegalSpace_comp_discrete_of_isStrictSegal (Y : SSet.{u}) [Y.IsStrictSegal] :
    IsSegalSpace (Y ⋙ discrete) :=
  ⟨fun _ => discrete_kanComplex _,
    (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal Y).2 inferInstance⟩

/-- A simplicial set is strict Segal exactly when it is a Segal space when viewed as a simplicial
space with discrete levels. -/
theorem isSegalSpace_comp_discrete_iff_isStrictSegal (Y : SSet.{u}) :
    IsSegalSpace (Y ⋙ discrete) ↔ Y.IsStrictSegal :=
  ⟨fun h => (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal Y).1 h.2,
    fun _ => isSegalSpace_comp_discrete_of_isStrictSegal Y⟩

/-- In the simplicial space with discrete levels of a simplicial set `Y`, an arrow `e` is
invertible exactly when some edge `g` back from its target to its source bounds a `2`-simplex
with `e` and the degenerate edge on the source of `e`, and some edge `h` bounds a `2`-simplex
with `e` and the degenerate edge on the target of `e`. -/
theorem isInvertible_comp_discrete_iff_exists_compStruct (Y : SSet.{u}) (e : Y _⦋1⦌) :
    IsInvertible (Y ⋙ discrete) e ↔
      (∃ g : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e),
        Nonempty (SSet.Edge.CompStruct (edgeOfSimplex Y e) g (SSet.Edge.id _))) ∧
      ∃ h : Y.Edge (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e),
        Nonempty (SSet.Edge.CompStruct h (edgeOfSimplex Y e) (SSet.Edge.id _)) := by
  refine and_congr ?_ ?_
  · refine (bijective_π₀_mk_edgePoint _ _).surjective.exists.trans (exists_congr fun g => ?_)
    exact exists_π₀_mk_app_hoPullback_map_eq_iff (edgeOfSimplex Y e) g (SSet.Edge.id _)
      _ _ _ _ _ _ _ _ _
  · refine (bijective_π₀_mk_edgePoint _ _).surjective.exists.trans (exists_congr fun h => ?_)
    exact exists_π₀_mk_app_hoPullback_map_eq_iff h (edgeOfSimplex Y e) (SSet.Edge.id _)
      _ _ _ _ _ _ _ _ _

/-- In the nerve of a category, viewed as a simplicial space with discrete levels, an arrow is
invertible exactly when it is an isomorphism of the category. -/
theorem isInvertible_nerve_comp_discrete_iff (C : Type u) [Category.{v} C] {a b : C}
    (f : a ⟶ b) : IsInvertible (nerve C ⋙ discrete) (ComposableArrows.mk₁ f) ↔ IsIso f :=
  (isInvertible_comp_discrete_iff_exists_compStruct _ _).trans
    (exists_compStruct_edgeOfSimplex_mk₁_iff_isIso f)

/-- The simplicial space with discrete levels of a simplicial set `Y` is a complete Segal space
exactly when `Y` is strict Segal and its invertible arrows are exactly its degenerate edges. -/
theorem isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (Y : SSet.{u}) :
    IsCompleteSegalSpace (Y ⋙ discrete) ↔
      Y.IsStrictSegal ∧
        ∀ e : Y _⦋1⦌, IsInvertible (Y ⋙ discrete) e ↔ ∃ v, Y.σ (0 : Fin 1) v = e := by
  have hm : ∀ e : Y _⦋1⦌, e ∈ (invSpace (Y ⋙ discrete)).obj (op ⦋0⦌) ↔
      IsInvertible (Y ⋙ discrete) e := fun e => ⟨fun h => h 0, fun h _ => h⟩
  rw [isCompleteSegalSpace_iff_exists]
  exact ⟨fun h => ⟨(forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal Y).1 h.1.2,
      fun e => (hm e).symm.trans ((exists_isWeakEquivalence_σ_comp_discrete_iff Y _).1 h.2 e)⟩,
    fun h => ⟨⟨fun m => discrete_kanComplex (Y _⦋m⦌),
      (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal Y).2 h.1⟩,
      (exists_isWeakEquivalence_σ_comp_discrete_iff Y _).2 fun e => (hm e).trans (h.2 e)⟩⟩

/-- The nerve of a category, viewed as a simplicial space with discrete levels, is a complete
Segal space exactly when every isomorphism of the category is an identity arrow. -/
theorem isCompleteSegalSpace_nerve_comp_discrete_iff (C : Type u) [Category.{v} C] :
    IsCompleteSegalSpace (nerve C ⋙ discrete) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h := by
  have hi : ∀ e : ComposableArrows C 1, IsInvertible (nerve C ⋙ discrete) e ↔ IsIso e.hom :=
    fun e => by
      have h := isInvertible_nerve_comp_discrete_iff C e.hom
      rwa [ComposableArrows.mk₁_hom] at h
  exact (isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (nerve C)).trans
    ((and_iff_right (inferInstance : (nerve C).IsStrictSegal)).trans
      ((forall_congr' fun e => iff_congr (hi e) Iff.rfl).trans
        (forall_isIso_hom_iff_exists_σ_eq_iff C)))

/-- The nerve of a partially ordered set is a complete Segal space. -/
theorem isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder (P : Type u)
    [PartialOrder P] : IsCompleteSegalSpace (nerve P ⋙ discrete) :=
  (isCompleteSegalSpace_nerve_comp_discrete_iff P).2 (forall_isIso_eq_eqToHom_of_partialOrder P)

/-- The nerve of the category with two objects and exactly one arrow between any two of them,
in which the two objects are isomorphic but different, is not a complete Segal space. -/
theorem not_isCompleteSegalSpace_nerve_comp_discrete_codiscrete_bool :
    ¬ IsCompleteSegalSpace (nerve (Codiscrete Bool) ⋙ discrete) := fun h =>
  not_forall_isIso_eq_eqToHom_codiscrete_bool
    ((isCompleteSegalSpace_nerve_comp_discrete_iff (Codiscrete Bool)).1 h)

end HigherCat
