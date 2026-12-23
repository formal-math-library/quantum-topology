import Canon.Lemmas.HigherCat.ArrowOfVertex
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Arrows of a space whose levels over the objects are points

Let `X` be an (n+1)-uple simplicial space. Where a level `X_{0, K}` has at most one simplex in
each dimension, the level `K` of every space of arrows of `X` is the level `X_{1, K}`, by the
projection that forgets the paths. This file records two consequences, for levels with at
most one simplex and for levels with two distinct vertices, and the criterion that they
feed: a space whose level `(0, 0, …, 0)` has at most one simplex in each dimension and whose
level `(1, 0, …, 0)` has two distinct vertices has, at every object, an arrow to itself other
than the identity arrow.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A simplicial set isomorphic to one with at most one simplex in each dimension has at most
one simplex in each dimension. -/
theorem subsingleton_obj_of_isIso {A B : SSet.{u}} {φ : A ⟶ B} (hφ : IsIso φ)
    (h : ∀ j, Subsingleton (B.obj j)) (j : SimplexCategoryᵒᵖ) : Subsingleton (A.obj j) := by
  refine ⟨fun a b => ?_⟩
  have ha : (inv φ).app j (φ.app j a) = a :=
    congrArg (fun t => t.app j a) (IsIso.hom_inv_id φ)
  have hb : (inv φ).app j (φ.app j b) = b :=
    congrArg (fun t => t.app j b) (IsIso.hom_inv_id φ)
  rw [← ha, ← hb, (h j).elim (φ.app j a) (φ.app j b)]

/-- A simplicial set isomorphic to one with two distinct vertices has two distinct
vertices. -/
theorem exists_vertex_ne_of_isIso {A B : SSet.{u}} {φ : A ⟶ B} (hφ : IsIso φ)
    (h : ∃ c c₀ : B _⦋0⦌, c ≠ c₀) : ∃ c c₀ : A _⦋0⦌, c ≠ c₀ := by
  obtain ⟨c, c₀, hc⟩ := h
  refine ⟨(inv φ).app _ c, (inv φ).app _ c₀, fun h' => hc ?_⟩
  have h₁ : φ.app _ ((inv φ).app _ c) = c :=
    congrArg (fun t => t.app (op ⦋0⦌) c) (IsIso.inv_hom_id φ)
  have h₂ : φ.app _ ((inv φ).app _ c₀) = c₀ :=
    congrArg (fun t => t.app (op ⦋0⦌) c₀) (IsIso.inv_hom_id φ)
  rw [← h₁, ← h₂, h']

namespace NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Over a level `X_{0, K}` with at most one simplex in each dimension, the projection of the
level `K` of a space of arrows to the level `X_{1, K}` is an isomorphism. -/
theorem isIso_homSpace_fst (x y : X.Obj) (K : Fin n → SimplexCategory)
    (h₀ : ∀ j, Subsingleton ((X.obj (op ((consFunctor n).obj (⦋0⦌, K)))).obj j)) :
    IsIso (hoPullback.fst
      ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K))
      ((lift (X.objPoint x) (X.objPoint y)).app (op K))) :=
  hoPullback.isIso_fst_of_subsingleton
    (fun j => ⟨fun _ _ => Prod.ext ((h₀ j).elim _ _) ((h₀ j).elim _ _)⟩) _ _

/-- If the levels `X_{0, K}` and `X_{1, K}` have at most one simplex in each dimension, then
so has the level `K` of every space of arrows of `X`. -/
theorem subsingleton_homSpace_obj_obj (x y : X.Obj) (K : Fin n → SimplexCategory)
    (h₀ : ∀ j, Subsingleton ((X.obj (op ((consFunctor n).obj (⦋0⦌, K)))).obj j))
    (h₁ : ∀ j, Subsingleton ((X.obj (op ((consFunctor n).obj (⦋1⦌, K)))).obj j))
    (j : SimplexCategoryᵒᵖ) : Subsingleton (((X.homSpace x y).obj (op K)).obj j) :=
  subsingleton_obj_of_isIso (isIso_homSpace_fst x y K h₀) h₁ j

/-- If the level `X_{0, K}` has at most one simplex in each dimension and the level `X_{1, K}`
has two distinct vertices, then the level `K` of every space of arrows of `X` has two distinct
vertices. -/
theorem exists_vertex_ne_homSpace (x y : X.Obj) (K : Fin n → SimplexCategory)
    (h₀ : ∀ j, Subsingleton ((X.obj (op ((consFunctor n).obj (⦋0⦌, K)))).obj j))
    (h₁ : ∃ c c₀ : (X.obj (op ((consFunctor n).obj (⦋1⦌, K)))) _⦋0⦌, c ≠ c₀) :
    ∃ c c₀ : ((X.homSpace x y).obj (op K)) _⦋0⦌, c ≠ c₀ :=
  exists_vertex_ne_of_isIso (isIso_homSpace_fst x y K h₀) h₁

/-- In a space whose level `(0, 0, …, 0)` has at most one simplex in each dimension and whose
level `(1, 0, …, 0)` has two distinct vertices, every object has an arrow to itself that is not
its identity arrow. -/
theorem exists_hom_ne_idHom_of_subsingleton
    (h₀ : ∀ j, Subsingleton ((X.obj (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))).obj j))
    (h₁ : ∃ c c₀ : (X.obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌, c ≠ c₀)
    (x : X.Obj) : ∃ f : (X.homSpace x x).Obj, f ≠ X.idHom x := by
  obtain ⟨c, c₀, hc⟩ := h₁
  have key : ∀ a : ((X.curry _⦋1⦌).obj (op (zeroIndex n))) _⦋0⦌,
      a ≠ arrowVertex (X.idHom x) → ∃ f : (X.homSpace x x).Obj, f ≠ X.idHom x := by
    intro a ha
    refine ⟨arrowOfVertex a (hom_ext_of_subsingleton (fun j => ?_) _ _), fun h => ha ?_⟩
    · exact ⟨fun _ _ => Prod.ext ((h₀ j).elim _ _) ((h₀ j).elim _ _)⟩
    · rw [← h, arrowVertex_arrowOfVertex]
  by_cases h : c = arrowVertex (X.idHom x)
  · exact key c₀ fun h' => hc (h.trans h'.symm)
  · exact key c h

end NUpleSimplicialSpace

end HigherCat
