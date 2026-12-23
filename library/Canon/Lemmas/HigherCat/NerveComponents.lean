import Canon.Lemmas.HigherCat.SimplicialUnder

/-!
# Path components of the classifying space of a simplicial category

## Main results

* `HigherCat.π₀_mk_eq_of_hom`: a morphism joins the components of two objects.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace HigherCat

variable {D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- Objects over the point with a morphism between them lie in the same path component of the
classifying space. -/
theorem π₀_mk_eq_of_hom {F G : Fin (0 + 1) ⥤ D.obj (op ⦋0⦌)} (f : F.obj 0 ⟶ G.obj 0) :
    SSet.π₀.mk (X := diagNerve.obj D) F = SSet.π₀.mk (X := diagNerve.obj D) G := by
  let e : Fin (1 + 1) ⥤ D.obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ f ⋙ (D.map (SimplexCategory.σ 0).op).toFunctor
  have h (d : ⦋0⦌ ⟶ ⦋1⦌) (hd : d ≫ SimplexCategory.σ 0 = 𝟙 _) (x : D.obj (op ⦋0⦌)) :
      (D.map d.op).toFunctor.obj ((D.map (SimplexCategory.σ 0).op).toFunctor.obj x) = x := by
    have h' : D.map (SimplexCategory.σ 0).op ≫ D.map d.op = 𝟙 _ := by
      rw [← D.map_comp, ← op_comp, hd]
      exact D.map_id _
    exact congrArg (fun G => G.toFunctor.obj x) h'
  refine SSet.π₀.sound (SSet.Edge.mk (X := diagNerve.obj D) e ?_ ?_)
  · exact ComposableArrows.ext₀ (h (SimplexCategory.δ 1) SimplexCategory.δ_comp_σ_succ _)
  · exact ComposableArrows.ext₀ (h (SimplexCategory.δ 0) SimplexCategory.δ_comp_σ_self _)

end HigherCat
