/-
The product of a category with the interval, over the category.
-/
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveFibration
import Mathlib.CategoryTheory.Products.Basic

/-!
# The product of a category with the interval

For a category `B`, the projection from `B × Fin 2` to `B` gives a map of nerves for which the
coCartesian edges are the morphisms that are an identity in the `Fin 2` direction.  A morphism
`a` of `B`, regarded as a functor from `Fin 2` to `B`, has two lifts to `B × Fin 2`: the flat
one, which is coCartesian, and the tilted one, which is not.  These are the test objects for
notions defined by preservation of coCartesian edges.

## Main results

* `InfinityCat.ProductInterval.isCoCartesianEdge_fst_iff`: the coCartesian edges of the
  projection.
* `InfinityCat.ProductInterval.isCoCartesianEdge_arrow`: the non-degenerate edge of the nerve of
  `Fin 2` is coCartesian over a morphism that is left cancellable against endomorphisms of its
  target and has no left inverse.
* `InfinityCat.ProductInterval.edge_cases`: the three edges of the nerve of `Fin 2`.
-/

namespace InfinityCat.ProductInterval

open CategoryTheory SSet Simplicial Opposite

variable {B : Type} [SmallCategory B]

/-- The non-identity morphism of `Fin 2`. -/
def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The edge of an identity morphism is coCartesian for the map of nerves of any functor. -/
theorem isCoCartesianEdge_mk₁_id {E : Type} [SmallCategory E] (P : E ⥤ B) (x : E) :
    IsCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ (𝟙 x)) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  refine ⟨g, ⟨?_, Category.id_comp g⟩, fun h hh => ?_⟩
  · rw [← hw, P.map_id, Category.id_comp]
  · rw [← hh.2, Category.id_comp]

/-- The edge of a morphism of `B × Fin 2` is coCartesian for the projection to `B` exactly when
its two ends have the same second coordinate. -/
theorem isCoCartesianEdge_fst_iff {x y : B × Fin 2} (φ : x ⟶ y) :
    IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst B (Fin 2))) (ComposableArrows.mk₁ φ) ↔ x.2 = y.2 := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  constructor
  · intro h
    obtain ⟨k, -, -⟩ := h (z := (y₁, x₂)) (φ.1, 𝟙 x₂) (𝟙 y₁) (Category.comp_id _)
    exact le_antisymm (leOfHom φ.2) (leOfHom k.2)
  · intro h z g w hw
    have h' : x₂ = y₂ := h
    subst h'
    refine ⟨(w, g.2), ⟨rfl, Prod.ext hw (Subsingleton.elim _ _)⟩, fun k hk => ?_⟩
    exact Prod.ext hk.1 (Subsingleton.elim _ _)

/-- Every edge of the nerve of `Fin 2` is the edge of one of its three morphisms. -/
theorem edge_cases (e : (nerve (Fin 2)) _⦋1⦌) :
    e = ComposableArrows.mk₁ (𝟙 (0 : Fin 2)) ∨ e = ComposableArrows.mk₁ (𝟙 (1 : Fin 2)) ∨
      e = ComposableArrows.mk₁ step := by
  have key : ∀ (a b : Fin 2) (f : a ⟶ b),
      ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 (0 : Fin 2)) ∨
        ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 (1 : Fin 2)) ∨
          ComposableArrows.mk₁ f = ComposableArrows.mk₁ step := by
    intro a b f
    fin_cases a <;> fin_cases b
    · exact Or.inl (congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _))
    · exact Or.inr (Or.inr (congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)))
    · exact absurd (leOfHom f) (by decide)
    · exact Or.inr (Or.inl (congrArg ComposableArrows.mk₁ (Subsingleton.elim _ _)))
  have he : e = ComposableArrows.mk₁ (ComposableArrows.hom e) :=
    ComposableArrows.ext₁ rfl rfl (by
      change _ = 𝟙 _ ≫ ComposableArrows.hom e ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  rw [he]
  exact key _ _ _

/-- The non-degenerate edge of the nerve of `Fin 2` is coCartesian over a morphism `a` of `B`,
regarded as a functor from `Fin 2`, as soon as `a` is left cancellable against the
endomorphisms of its target and has no left inverse. -/
theorem isCoCartesianEdge_arrow {X Y : B} (a : X ⟶ Y) (hc : ∀ w : Y ⟶ Y, a ≫ w = a → w = 𝟙 Y)
    (hr : ∀ w : Y ⟶ X, a ≫ w ≠ 𝟙 X) :
    IsCoCartesianEdge (nerveMap (ComposableArrows.mk₁ a)) (ComposableArrows.mk₁ step) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z g w hw
  fin_cases z
  · exfalso
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    subst hg
    exact hr w (hw.trans ((ComposableArrows.mk₁ a).map_id _))
  · have hg : g = step := Subsingleton.elim _ _
    subst hg
    have hw' : w = 𝟙 Y := hc w hw
    refine ⟨𝟙 _, ⟨((ComposableArrows.mk₁ a).map_id _).trans hw'.symm, Category.comp_id _⟩,
      fun k _ => Subsingleton.elim _ _⟩

/-- The flat lift of a morphism `a` of `B` to `B × Fin 2`: the functor from `Fin 2` with second
coordinate constant at `0`. -/
def flat {X Y : B} (a : X ⟶ Y) : Fin 2 ⥤ B × Fin 2 :=
  (ComposableArrows.mk₁ a).prod' ((Functor.const (Fin 2)).obj 0)

/-- The tilted lift of a morphism `a` of `B` to `B × Fin 2`: the functor from `Fin 2` whose
second coordinate is the identity. -/
def tilted {X Y : B} (a : X ⟶ Y) : Fin 2 ⥤ B × Fin 2 :=
  (ComposableArrows.mk₁ a).prod' (𝟭 (Fin 2))

/-- The edge of the tilted lift is not coCartesian for the projection. -/
theorem not_isCoCartesianEdge_tilted {X Y : B} (a : X ⟶ Y) :
    ¬ IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst B (Fin 2)))
      (ComposableArrows.mk₁ ((tilted a).map step)) := fun h =>
  absurd (show (0 : Fin 2) = 1 from (isCoCartesianEdge_fst_iff _).1 h) (by decide)

/-- The edge of the flat lift is coCartesian for the projection. -/
theorem isCoCartesianEdge_flat {X Y : B} (a : X ⟶ Y) {i j : Fin 2} (f : i ⟶ j) :
    IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst B (Fin 2)))
      (ComposableArrows.mk₁ ((flat a).map f)) :=
  (isCoCartesianEdge_fst_iff _).2 rfl

/-- Every edge of the nerve of `Fin 2` goes to a coCartesian edge under the flat lift. -/
theorem isCoCartesianEdge_app_flat {X Y : B} (a : X ⟶ Y) (e : (nerve (Fin 2)) _⦋1⦌) :
    IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst B (Fin 2)))
      ((nerveMap (flat a)).app (op ⦋1⦌) e) := by
  have he : e = ComposableArrows.mk₁ (ComposableArrows.hom e) :=
    ComposableArrows.ext₁ rfl rfl (by
      change _ = 𝟙 _ ≫ ComposableArrows.hom e ≫ 𝟙 _
      rw [Category.id_comp, Category.comp_id])
  rw [he, nerveMap_app_mk₁]
  exact isCoCartesianEdge_flat _ _

/-- The non-degenerate edge of the nerve of `Fin 2` does not go to a coCartesian edge under the
tilted lift. -/
theorem not_isCoCartesianEdge_app_tilted {X Y : B} (a : X ⟶ Y) :
    ¬ IsCoCartesianEdge (nerveMap (CategoryTheory.Prod.fst B (Fin 2)))
      ((nerveMap (tilted a)).app (op ⦋1⦌) (ComposableArrows.mk₁ step)) := by
  rw [nerveMap_app_mk₁]
  exact not_isCoCartesianEdge_tilted a

/-- The degenerate edges of the nerve of `Fin 2` go to coCartesian edges under any functor. -/
theorem isCoCartesianEdge_app_mk₁_id {E : Type} [SmallCategory E] (P : E ⥤ B) (S : Fin 2 ⥤ E)
    (i : Fin 2) :
    IsCoCartesianEdge (nerveMap P)
      ((nerveMap S).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 i))) := by
  rw [nerveMap_app_mk₁, S.map_id]
  exact isCoCartesianEdge_mk₁_id P _

/-- A morphism, regarded as a functor from `Fin 2`, sends the non-degenerate edge of the nerve
of `Fin 2` to its own edge. -/
theorem app_mk₁_step {X Y : B} (a : X ⟶ Y) :
    (nerveMap (ComposableArrows.mk₁ a)).app (op ⦋1⦌) (ComposableArrows.mk₁ step) =
      ComposableArrows.mk₁ a :=
  nerveMap_app_mk₁ _ _

end InfinityCat.ProductInterval
