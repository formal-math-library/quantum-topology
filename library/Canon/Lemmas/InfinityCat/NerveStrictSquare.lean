import Canon.Lemmas.InfinityCat.CoherentStrictSquare

/-!
# Commutative squares as squares of a nerve

A functor on `Fin 2 × Fin 2` gives a square of the nerve of its target, in any universe, and is
determined by its corners and its four sides.

## Main definitions and results

* `CoherentNerve.squareNerveMap S`, with `squareNerveMap_edge`;
* `CoherentNerve.functor_ext_square`.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet

namespace CoherentNerve

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C]

/-- The square of the nerve given by a commutative square. -/
noncomputable def squareNerveMap (S : Fin 2 × Fin 2 ⥤ C) :
    ((Δ[1] : SSet.{max u v}) ⊗ Δ[1] : SSet.{max u v}) ⟶ nerve C where
  app _ := ↾fun x => (squareVertices x).monotone.functor ⋙ S
  naturality _ _ _ := rfl

/-- The edges of the square are the maps of the functor. -/
theorem squareNerveMap_edge (S : Fin 2 × Fin 2 ⥤ C) (i j l m : Fin 2) (h₁ : i ≤ l) (h₂ : j ≤ m) :
    (squareNerveMap S).app (op ⦋1⦌) (unitSquareEdge.{max u v} i j l m h₁ h₂).edge =
      ComposableArrows.mk₁ (S.map (homOfLE (show (i, j) ≤ (l, m) from ⟨h₁, h₂⟩))) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The corners of the square are the values of the functor. -/
theorem squareNerveMap_vertex (S : Fin 2 × Fin 2 ⥤ C) (i j : Fin 2) :
    (squareNerveMap S).app (op ⦋0⦌) (unitSquareVertex.{max u v} i j) =
      nerveEquiv.symm (S.obj (i, j)) :=
  ComposableArrows.ext₀ rfl

/-- Commutative squares with the same corners and the same sides are equal. -/
theorem functor_ext_square {U V : Fin 2 × Fin 2 ⥤ C} (hobj : ∀ c, U.obj c = V.obj c)
    (h₁ : ∀ h : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0), U.map (homOfLE h) =
      eqToHom (hobj _) ≫ V.map (homOfLE h) ≫ eqToHom (hobj _).symm)
    (h₂ : ∀ h : ((0, 0) : Fin 2 × Fin 2) ≤ (0, 1), U.map (homOfLE h) =
      eqToHom (hobj _) ≫ V.map (homOfLE h) ≫ eqToHom (hobj _).symm)
    (h₃ : ∀ h : ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1), U.map (homOfLE h) =
      eqToHom (hobj _) ≫ V.map (homOfLE h) ≫ eqToHom (hobj _).symm)
    (h₄ : ∀ h : ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1), U.map (homOfLE h) =
      eqToHom (hobj _) ≫ V.map (homOfLE h) ≫ eqToHom (hobj _).symm) : U = V := by
  refine CategoryTheory.Functor.ext hobj fun x y f => ?_
  obtain ⟨h, rfl⟩ : ∃ h : x ≤ y, f = homOfLE h := ⟨leOfHom f, Subsingleton.elim _ _⟩
  have hid : ∀ (c : Fin 2 × Fin 2) (h : c ≤ c), U.map (homOfLE h) =
      eqToHom (hobj _) ≫ V.map (homOfLE h) ≫ eqToHom (hobj _).symm := fun c h => by
    rw [(congrArg U.map (Subsingleton.elim _ _)).trans (U.map_id c),
      (congrArg V.map (Subsingleton.elim _ _)).trans (V.map_id c), Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  have h₀₁ : ∀ h : ((0, 0) : Fin 2 × Fin 2) ≤ (1, 1), U.map (homOfLE h) =
      eqToHom (hobj _) ≫ V.map (homOfLE h) ≫ eqToHom (hobj _).symm := fun h => by
    let e₁ := homOfLE (show ((0, 0) : Fin 2 × Fin 2) ≤ (1, 0) from ⟨Fin.zero_le _, le_rfl⟩)
    let e₃ := homOfLE (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) from ⟨le_rfl, Fin.zero_le _⟩)
    rw [(congrArg U.map (Subsingleton.elim _ _)).trans (U.map_comp e₁ e₃),
      (congrArg V.map (Subsingleton.elim _ _)).trans (V.map_comp e₁ e₃), h₁, h₃]
    simp only [e₁, e₃]
    simp
  obtain ⟨i, j⟩ := x
  obtain ⟨l, m⟩ := y
  fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
    first
    | exact hid _ h
    | exact h₁ h
    | exact h₂ h
    | exact h₃ h
    | exact h₄ h
    | exact h₀₁ h
    | exact absurd h (by decide)

end CoherentNerve
