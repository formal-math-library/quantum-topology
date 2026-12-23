import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.UnderlyingSegalProduct

/-!
# Spaces of arrows of a product of n-uple simplicial spaces

A cone of n-uple simplicial spaces `p : C ⟶ A`, `q : C ⟶ B` is a product cone when at every
level the pairing `C ⟶ A ⊗ B` is an isomorphism. The spaces of arrows and of composition
witnesses of a product cone form product cones, and the objects of a product cone are the
pairs of objects of its factors. This is the route by which notions defined by recursion on
the spaces of arrows are computed on products.

## Main statements

* `HigherCat.isIso_lift_tensorHom`: a product of two product cones of simplicial sets is a
  product cone.
* `HigherCat.NUpleSimplicialSpace.isIso_lift_homSpaceMap_app`,
  `HigherCat.NUpleSimplicialSpace.isIso_lift_compSpaceMap_app`: the spaces of arrows and of
  composition witnesses of a levelwise product cone are levelwise product cones.
* `HigherCat.exists_objMap_eq_of_isIso_lift`, `HigherCat.eq_of_objMap_eq_of_isIso_lift`: the
  objects of a product cone are the pairs of objects of the two factors.
* `HigherCat.isIso_lift_fst_snd_app`: the projections of a levelwise product form a product
  cone.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section ProductCone

variable {C A B C' A' B' : SSet.{u}}

/-- The product of two product cones of simplicial sets is a product cone. -/
theorem isIso_lift_tensorHom (p : C ⟶ A) (q : C ⟶ B) (p' : C' ⟶ A') (q' : C' ⟶ B')
    (h : IsIso (lift p q)) (h' : IsIso (lift p' q')) :
    IsIso (lift (p ⊗ₘ p') (q ⊗ₘ q')) := by
  refine ⟨⟨lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ inv (lift p q))
    (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ inv (lift p' q')), ?_, ?_⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp, ← Category.assoc]
      have e : lift (p ⊗ₘ p') (q ⊗ₘ q') ≫ lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) =
          fst _ _ ≫ lift p q := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      rw [e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.id_comp, ← Category.assoc]
      have e : lift (p ⊗ₘ p') (q ⊗ₘ q') ≫ lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) =
          snd _ _ ≫ lift p' q' := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
      rw [e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, inv_lift_comp_fst,
          lift_fst]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc, inv_lift_comp_fst,
          lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, inv_lift_comp_snd,
          lift_snd]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc, inv_lift_comp_snd,
          lift_snd]

/-- The point is the product of two points. -/
theorem isIso_lift_id_stdSimplex_zero :
    IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 (Δ[0] : SSet.{u}))) := by
  refine ⟨⟨fst _ _, lift_fst _ _, ?_⟩⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

end ProductCone

namespace NUpleSimplicialSpace

variable {n : ℕ} {C A B : NUpleSimplicialSpace.{u} (n + 1)}

/-- The spaces of arrows of a levelwise product cone form a levelwise product cone: the space
of arrows between two objects is the product of the spaces of arrows between their components
in the two factors. -/
theorem isIso_lift_homSpaceMap_app (p : C ⟶ A) (q : C ⟶ B)
    (h : ∀ k, IsIso (lift (p.app k) (q.app k))) (x y : C.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (lift ((homSpaceMap p x y).app k) ((homSpaceMap q x y).app k)) := by
  have h₀ := h (op ((consFunctor n).obj (⦋0⦌, k.unop)))
  dsimp only [homSpaceMap, hoPullbackFunctor.map]
  exact isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _
    (h (op ((consFunctor n).obj (⦋1⦌, k.unop)))) isIso_lift_id_stdSimplex_zero
    (isIso_lift_tensorHom _ _ _ _ h₀ h₀)

/-- The spaces of composition witnesses of a levelwise product cone form a levelwise product
cone. -/
theorem isIso_lift_compSpaceMap_app (p : C ⟶ A) (q : C ⟶ B)
    (h : ∀ k, IsIso (lift (p.app k) (q.app k))) (x y z : C.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsIso (lift ((compSpaceMap p x y z).app k) ((compSpaceMap q x y z).app k)) := by
  have h₀ := h (op ((consFunctor n).obj (⦋0⦌, k.unop)))
  dsimp only [compSpaceMap, hoPullbackFunctor.map]
  exact isIso_lift_hoPullback_map _ _ _ _ _ _ _ _ _ _
    (h (op ((consFunctor n).obj (⦋2⦌, k.unop)))) isIso_lift_id_stdSimplex_zero
    (isIso_lift_tensorHom _ _ _ _ h₀ (isIso_lift_tensorHom _ _ _ _ h₀ h₀))

/-- The map induced on spaces of arrows, with the images of the objects given names, depends
only on the map of (n+1)-uple simplicial spaces. -/
theorem homSpaceMapOfEq_congr {X Y : NUpleSimplicialSpace.{u} (n + 1)} {φ ψ : X ⟶ Y}
    (e : φ = ψ) {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')
    (hx' : objMap ψ x = x') (hy' : objMap ψ y = y') :
    homSpaceMapOfEq φ hx hy = homSpaceMapOfEq ψ hx' hy' := by
  subst e
  rfl

end NUpleSimplicialSpace

section Objects

open NUpleSimplicialSpace

variable {m : ℕ} {C A B : NUpleSimplicialSpace.{u} m}

/-- The objects of a product cone are the pairs of objects of its two factors: every pair is
the pair of components of an object. -/
theorem exists_objMap_eq_of_isIso_lift (p : C ⟶ A) (q : C ⟶ B)
    (h : IsIso (lift (p.app (op (zeroIndex m))) (q.app (op (zeroIndex m))))) (a : A.Obj)
    (b : B.Obj) : ∃ c : C.Obj, objMap p c = a ∧ objMap q c = b := by
  refine ⟨(inv (lift (p.app (op (zeroIndex m))) (q.app (op (zeroIndex m))))).app (op ⦋0⦌)
    ((a, b) : (A.obj (op (zeroIndex m)) ⊗ B.obj (op (zeroIndex m))).obj (op ⦋0⦌)), ?_, ?_⟩
  · exact congrArg (fun t => t.app (op ⦋0⦌)
      ((a, b) : (A.obj (op (zeroIndex m)) ⊗ B.obj (op (zeroIndex m))).obj (op ⦋0⦌)))
      (inv_lift_comp_fst (p.app (op (zeroIndex m))) (q.app (op (zeroIndex m))))
  · exact congrArg (fun t => t.app (op ⦋0⦌)
      ((a, b) : (A.obj (op (zeroIndex m)) ⊗ B.obj (op (zeroIndex m))).obj (op ⦋0⦌)))
      (inv_lift_comp_snd (p.app (op (zeroIndex m))) (q.app (op (zeroIndex m))))

/-- An object of a product cone is determined by its two components. -/
theorem eq_of_objMap_eq_of_isIso_lift (p : C ⟶ A) (q : C ⟶ B)
    (h : IsIso (lift (p.app (op (zeroIndex m))) (q.app (op (zeroIndex m))))) {c c' : C.Obj}
    (h₁ : objMap p c = objMap p c') (h₂ : objMap q c = objMap q c') : c = c' := by
  have key : ∀ d : C.Obj, (inv (lift (p.app (op (zeroIndex m)))
      (q.app (op (zeroIndex m))))).app (op ⦋0⦌)
      ((objMap p d, objMap q d) :
        (A.obj (op (zeroIndex m)) ⊗ B.obj (op (zeroIndex m))).obj (op ⦋0⦌)) = d := fun d =>
    congrArg (fun t => t.app (op ⦋0⦌) d)
      (IsIso.hom_inv_id (lift (p.app (op (zeroIndex m))) (q.app (op (zeroIndex m)))))
  rw [← key c, ← key c', h₁, h₂]

/-- The projections of a levelwise product of n-uple simplicial spaces form a product cone at
every level. -/
theorem isIso_lift_fst_snd_app (A B : NUpleSimplicialSpace.{u} m)
    (k : (Fin m → SimplexCategory)ᵒᵖ) : IsIso (lift ((fst A B).app k) ((snd A B).app k)) := by
  have e : lift ((fst A B).app k) ((snd A B).app k) = 𝟙 (A.obj k ⊗ B.obj k) :=
    lift_fst_snd (X := A.obj k) (Y := B.obj k)
  rw [e]
  exact inferInstanceAs (IsIso (𝟙 (A.obj k ⊗ B.obj k)))

end Objects

end HigherCat
