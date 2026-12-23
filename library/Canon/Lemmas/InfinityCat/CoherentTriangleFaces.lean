import Canon.Lemmas.InfinityCat.CoherentTriangle

/-!
# The 2-simplices of a coherent nerve with given edges

* `CoherentNerve.exists_eq_triangle`: the 2-simplices of the homotopy coherent nerve of a
  simplicial category with given edges `f` from the vertex `0` to `1` and `g` from `1` to `2` are
  the triangles `CoherentNerve.triangle f g e he` of `f`, `g` and the edges `e` of the mapping
  object that end at the composite `f ≫ g`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

/-- A 2-simplex of the coherent nerve whose edges from the vertex `0` to `1` and from `1` to `2`
are those of `f` and `g` is the triangle of `f`, `g` and a homotopy. -/
theorem exists_eq_triangle (f : X ⟶ Y) (g : Y ⟶ Z) (S : (SimplicialNerve C) _⦋2⦌)
    (h2 : (SimplicialNerve C).δ 2 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (h0 : (SimplicialNerve C).δ 0 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) :
    ∃ (e : (sHom X Z) _⦋1⦌) (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)),
      S = triangle f g e he := by
  have key : ∀ {X' Y' Z' : C} (f' : X' ⟶ Y') (g' : Y' ⟶ Z') (e' : (sHom X' Z') _⦋1⦌)
      (he' : (sHom X' Z').δ 0 e' = homEquiv' X' Z' (f' ≫ g')),
      ComposableArrows.mk₁ f' = ComposableArrows.mk₁ f →
      ComposableArrows.mk₁ g' = ComposableArrows.mk₁ g →
      ∃ (e : (sHom X Z) _⦋1⦌) (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)),
        triangle f' g' e' he' = triangle f g e he := by
    intro X' Y' Z' f' g' e' he' hf hg
    obtain rfl : X' = X := congrArg (fun F : ComposableArrows C 1 => F.obj 0) hf
    obtain rfl : Y' = Y := congrArg (fun F : ComposableArrows C 1 => F.obj 1) hf
    obtain rfl : Z' = Z := congrArg (fun F : ComposableArrows C 1 => F.obj 1) hg
    obtain rfl : f' = f := (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv hf)
    obtain rfl : g' = g := (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv hg)
    exact ⟨e', he', rfl⟩
  have hS := eq_triangle S
  obtain ⟨e, he, h⟩ := key (edge₀₁ S) (edge₁₂ S) (twoCell S) (δ_zero_twoCell S)
    (ofNerve_app_injective C (op ⦋1⦌) ((δ_two_triangle _ _ _ _).symm.trans
      ((congrArg ((SimplicialNerve C).δ 2) hS).symm.trans h2)))
    (ofNerve_app_injective C (op ⦋1⦌) ((δ_zero_triangle _ _ _ _).symm.trans
      ((congrArg ((SimplicialNerve C).δ 0) hS).symm.trans h0)))
  exact ⟨e, he, hS.trans h⟩

end CoherentNerve
