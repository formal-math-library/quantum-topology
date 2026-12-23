import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OrderedActionFunctor

/-!
# Sections of the base with one further object

The category `Δᵒᵖ` gets one further object over `[0]`: the morphism from `[1]` to `[0]` that is
given by a vertex `i` of `[1]`.  No section sends this morphism to a coCartesian edge, since the
identity of `[1]` does not factor through `[0]`.

## Main results

* `InfinityCat.OrderedAction.not_isCoCartesianEdge_further`: the edge of `i` is not coCartesian.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.OrderedAction

/-- The objects of the base as identities, and the morphism of the vertex `i` of `[1]`. -/
abbrev furtherArrow (i : Fin 2) (o : Option (DeltaN.{u} 1)ᵒᵖ) : Arrow (DeltaN.{u} 1)ᵒᵖ :=
  o.elim (Arrow.mk (endHom.{u} i)) fun b => Arrow.mk (𝟙 b)

/-- The identity of `[1]` does not factor through `[0]`. -/
theorem comp_ne_id (f : level.{u} 1 ⟶ level 0) (g : level 0 ⟶ level.{u} 1) :
    f ≫ g ≠ 𝟙 _ := fun h => by
  have e : ∀ j : Fin 2, (f.unop 0).toOrderHom ((g.unop 0).toOrderHom j) = j := fun j =>
    congrArg (fun φ : ⦋1⦌ ⟶ ⦋1⦌ => φ.toOrderHom j) (congrFun (congrArg Quiver.Hom.unop h) 0)
  have h₀ : (g.unop 0).toOrderHom (0 : Fin 2) = (g.unop 0).toOrderHom (1 : Fin 2) :=
    Subsingleton.elim (α := Fin 1) _ _
  exact absurd ((e 0).symm.trans ((congrArg _ h₀).trans (e 1))) (by decide)

/-- A section does not send the morphism of the vertex `i` to a coCartesian edge. -/
theorem not_isCoCartesianEdge_further (i : Fin 2)
    (F : NDelta.{u} 1 ⟶ nerve (InducedCategory _ (furtherArrow.{u} i)))
    (hF : F ≫ nerveMap (inducedFunctor (furtherArrow i) ⋙ Arrow.rightFunc) = 𝟙 _) :
    ¬ IsCoCartesianEdge (nerveMap (inducedFunctor (furtherArrow i) ⋙ Arrow.rightFunc))
      (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (endHom.{u} i))) := fun he => by
  obtain ⟨G, rfl⟩ : ∃ G, nerveMap G = F := ⟨_, nerveMap_functorOfNerveMap F⟩
  replace he := (congrArg (IsCoCartesianEdge _) (nerveMap_app_mk₁ G (endHom i))).mp he
  have hG : (ComposableArrows.mk₁ (G.map (endHom.{u} i)).hom.right :
      ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1) = ComposableArrows.mk₁ (endHom i) :=
    (nerveMap_app_mk₁ (G ⋙ inducedFunctor _ ⋙ Arrow.rightFunc) (endHom i)).symm.trans
      (congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (endHom.{u} i))) hF)
  have hs : G.map (Quiver.Hom.op fun _ => SimplexCategory.σ 0 : level.{u} 0 ⟶ level 1) ≫
      G.map (endHom i) = 𝟙 _ := by
    rw [← G.map_comp, ← G.map_id]
    exact congrArg G.map (Quiver.Hom.unop_inj (funext fun _ => SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
  generalize G.obj (level 1) = x, G.obj (level 0) = y, G.map (endHom i) = g,
    G.map (Quiver.Hom.op fun _ => SimplexCategory.σ 0 : level.{u} 0 ⟶ level 1) = s at he hG hs
  have hx : (Arrow.rightFunc.obj (furtherArrow i x)) = level 1 :=
    congrArg (fun t : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 => t.obj 0) hG
  have hy : (Arrow.rightFunc.obj (furtherArrow i y)) = level 0 :=
    congrArg (fun t : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 => t.obj 1) hG
  cases x with
  | none =>
    exact absurd (congrArg (fun b : (DeltaN.{u} 1)ᵒᵖ => (b.unop.shape 0).len) hx)
      (show (0 : ℕ) ≠ 1 by decide)
  | some b =>
    obtain rfl : b = level 1 := hx
    cases y with
    | none =>
      have h₁ : s.hom.left = endHom i ≫ s.hom.right := by simpa using Arrow.w s.hom
      exact comp_ne_id (endHom i) (s.hom.right ≫ g.hom.left) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ g.hom.left) h₁.symm).trans (congrArg (fun m => m.hom.left) hs)))
    | some c =>
      obtain rfl : c = level 0 := hy
      have h₁ : g.hom.right = endHom.{u} i :=
        eq_of_heq (congr_arg_heq (fun t : ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 => t.hom) hG)
      obtain ⟨l, ⟨-, hl⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff _ g).1 he (z := none)
        (InducedCategory.homMk (Arrow.homMk (𝟙 _) (endHom.{u} i) rfl)) (𝟙 _)
        ((Category.comp_id _).trans h₁)
      exact comp_ne_id g.hom.left l.hom.left (congrArg (fun m => m.hom.left) hl)

end InfinityCat.OrderedAction
