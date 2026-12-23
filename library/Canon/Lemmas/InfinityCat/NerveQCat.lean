import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NervePrism
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Nerves of categories as quasicategories, and adjunctions of functors

The nerve of a category is a quasicategory and the nerve of a functor is a functor of
quasicategories.  A unit and a counit for an adjunction of functors give maps out of the
cylinders on the nerves, and the triangle identities give maps out of the prisms; conversely
maps of this kind between nerves come from a unique adjunction.

## Main results

* `InfinityCat.comp_eq_of_prism`: a map out of the prism `nerve J ⊗ Δ[2]` whose faces are the
  maps of three natural transformations exhibits the third as the composite of the others.
* `InfinityCat.exists_prisms_of_adjunction`: the prisms of the triangle identities.
* `InfinityCat.exists_adjunction_of_prisms`: a unit, a counit and two prisms between nerves
  come from an adjunction of functors.
* `InfinityCat.isInvertibleTransformation_nerveHomotopy_iff`: the map of a natural
  transformation is an invertible transformation exactly for a natural isomorphism.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J C D : Type u} [Category.{v} J] [Category.{v} C] [Category.{v} D]

/-- The nerve of a category, as an object of the bicategory of quasicategories. -/
def nerveQCat (C : Type u) [Category.{v} C] : SSet.QCat.{max u v} :=
  ⟨nerve C, inferInstance⟩

/-- The nerve of a functor, as a functor between the quasicategories of nerves. -/
def nerveQCatMap (F : C ⥤ D) : nerveQCat C ⟶ nerveQCat D :=
  ObjectProperty.homMk (nerveMap F)

/-- Restricting a prism `K ⊗ Δ[2]` to a face and then to `{k} × Δ[1]` is restricting it to
`{k} × Δ[2]` and then to the face. -/
theorem lift_const_comp_whiskerLeft_δ {K : SSet.{u}} (k : K _⦋0⦌) (i : Fin 3) :
    lift (const k) (𝟙 Δ[1]) ≫ (K ◁ stdSimplex.δ i) =
      stdSimplex.δ i ≫ lift (const k) (𝟙 (Δ[2] : SSet.{u})) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- A map from the prism `nerve J ⊗ Δ[2]` to the nerve of `D` whose faces opposite to the
vertices `2`, `0` and `1` are the maps of natural transformations `α`, `β` and `γ` exhibits
`γ` as the composite of `α` and `β`. -/
theorem comp_eq_of_prism {F₀ F₁ F₂ : J ⥤ D} {α : F₀ ⟶ F₁} {β : F₁ ⟶ F₂} {γ : F₀ ⟶ F₂}
    (σ : nerve J ⊗ Δ[2] ⟶ nerve D) (h₂ : (nerve J ◁ stdSimplex.δ 2) ≫ σ = nerveHomotopy α)
    (h₀ : (nerve J ◁ stdSimplex.δ 0) ≫ σ = nerveHomotopy β)
    (h₁ : (nerve J ◁ stdSimplex.δ 1) ≫ σ = nerveHomotopy γ) : α ≫ β = γ := by
  ext j
  have face : ∀ (i : Fin 3) {G G' : J ⥤ D} (θ : G ⟶ G'),
      (nerve J ◁ stdSimplex.δ i) ≫ σ = nerveHomotopy θ →
      (nerve D).δ i (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[2]) ≫ σ)) =
        ComposableArrows.mk₁ (θ.app j) := by
    intro i G G' θ h
    refine (yonedaEquiv_δ_comp i _).symm.trans (Eq.trans (congrArg SSet.yonedaEquiv ?_)
      (component_nerveHomotopy θ j))
    rw [← h, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (lift_const_comp_whiskerLeft_δ _ i).symm
  exact (nerve.nonempty_compStruct_iff _ _ _).1
    ⟨Edge.CompStruct.mk _ (face 2 α h₂) (face 0 β h₀) (face 1 γ h₁)⟩

/-- The triangle identities of an adjunction `F ⊣ G`, as maps out of prisms: there is a map
from `nerve C ⊗ Δ[2]` to the nerve of `D` whose faces are the unit followed by `F`, the counit
restricted along `F`, and the constant homotopy of `F`; and a map from `nerve D ⊗ Δ[2]` to
the nerve of `C` whose faces are the unit restricted along `G`, the counit followed by `G`,
and the constant homotopy of `G`. -/
theorem exists_prisms_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) :
    (∃ σ : nerve C ⊗ Δ[2] ⟶ nerve D,
      (nerve C ◁ stdSimplex.δ 2) ≫ σ = nerveHomotopy a.unit ≫ nerveMap F ∧
        (nerve C ◁ stdSimplex.δ 0) ≫ σ = (nerveMap F ▷ Δ[1]) ≫ nerveHomotopy a.counit ∧
        (nerve C ◁ stdSimplex.δ 1) ≫ σ = fst (nerve C) Δ[1] ≫ nerveMap F) ∧
      ∃ τ : nerve D ⊗ Δ[2] ⟶ nerve C,
        (nerve D ◁ stdSimplex.δ 2) ≫ τ = (nerveMap G ▷ Δ[1]) ≫ nerveHomotopy a.unit ∧
          (nerve D ◁ stdSimplex.δ 0) ≫ τ = nerveHomotopy a.counit ≫ nerveMap G ∧
          (nerve D ◁ stdSimplex.δ 1) ≫ τ = fst (nerve D) Δ[1] ≫ nerveMap G := by
  have hl : Functor.whiskerRight a.unit F ≫ Functor.whiskerLeft F a.counit = 𝟙 F := by
    ext X
    exact a.left_triangle_components X
  have hr : Functor.whiskerLeft G a.unit ≫ Functor.whiskerRight a.counit G = 𝟙 G := by
    ext Y
    exact a.right_triangle_components Y
  refine ⟨⟨nervePrism (Functor.whiskerRight a.unit F) (Functor.whiskerLeft F a.counit),
    ?_, ?_, ?_⟩, ⟨nervePrism (Functor.whiskerLeft G a.unit) (Functor.whiskerRight a.counit G),
    ?_, ?_, ?_⟩⟩
  · rw [δ_two_nervePrism, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  · rw [δ_zero_nervePrism, whiskerRight_nerveMap_comp_nerveHomotopy]
  · rw [δ_one_nervePrism]
    exact (congrArg nerveHomotopy hl).trans (nerveHomotopy_id F)
  · rw [δ_two_nervePrism, whiskerRight_nerveMap_comp_nerveHomotopy]
  · rw [δ_zero_nervePrism, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  · rw [δ_one_nervePrism]
    exact (congrArg nerveHomotopy hr).trans (nerveHomotopy_id G)

/-- Maps `U` and `K` out of the cylinders on the nerves of `C` and `D`, from the identity to
the nerve of `F ⋙ G` and from the nerve of `G ⋙ F` to the identity, together with prisms for
the two triangle identities, are the maps of the unit and the counit of an adjunction
`F ⊣ G`. -/
theorem exists_adjunction_of_prisms {F : C ⥤ D} {G : D ⥤ C}
    (U : nerve C ⊗ Δ[1] ⟶ nerve C) (K : nerve D ⊗ Δ[1] ⟶ nerve D)
    (hU₀ : ι₀ ≫ U = 𝟙 (nerve C)) (hU₁ : ι₁ ≫ U = nerveMap F ≫ nerveMap G)
    (hK₀ : ι₀ ≫ K = nerveMap G ≫ nerveMap F) (hK₁ : ι₁ ≫ K = 𝟙 (nerve D))
    (hl : ∃ σ : nerve C ⊗ Δ[2] ⟶ nerve D, (nerve C ◁ stdSimplex.δ 2) ≫ σ = U ≫ nerveMap F ∧
      (nerve C ◁ stdSimplex.δ 0) ≫ σ = (nerveMap F ▷ Δ[1]) ≫ K ∧
      (nerve C ◁ stdSimplex.δ 1) ≫ σ = fst (nerve C) Δ[1] ≫ nerveMap F)
    (hr : ∃ τ : nerve D ⊗ Δ[2] ⟶ nerve C,
      (nerve D ◁ stdSimplex.δ 2) ≫ τ = (nerveMap G ▷ Δ[1]) ≫ U ∧
        (nerve D ◁ stdSimplex.δ 0) ≫ τ = K ≫ nerveMap G ∧
        (nerve D ◁ stdSimplex.δ 1) ≫ τ = fst (nerve D) Δ[1] ≫ nerveMap G) :
    ∃ a : F ⊣ G, U = nerveHomotopy a.unit ∧ K = nerveHomotopy a.counit := by
  obtain ⟨η, rfl⟩ : ∃ η : 𝟭 C ⟶ F ⋙ G, U = nerveHomotopy η :=
    ⟨_, eq_nerveHomotopy (F := 𝟭 C) (F' := F ⋙ G) U hU₀ hU₁⟩
  obtain ⟨ε, rfl⟩ : ∃ ε : G ⋙ F ⟶ 𝟭 D, K = nerveHomotopy ε :=
    ⟨_, eq_nerveHomotopy (F := G ⋙ F) (F' := 𝟭 D) K hK₀ hK₁⟩
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := hl
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := hr
  rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight] at hσ₂ hτ₀
  rw [whiskerRight_nerveMap_comp_nerveHomotopy] at hσ₀ hτ₂
  rw [← nerveHomotopy_id] at hσ₁ hτ₁
  have hl : Functor.whiskerRight η F ≫ Functor.whiskerLeft F ε = 𝟙 F :=
    comp_eq_of_prism σ hσ₂ hσ₀ hσ₁
  have hr : Functor.whiskerLeft G η ≫ Functor.whiskerRight ε G = 𝟙 G :=
    comp_eq_of_prism τ hτ₂ hτ₀ hτ₁
  exact ⟨{ unit := η
           counit := ε
           left_triangle_components := fun X => congrArg (fun t => t.app X) hl
           right_triangle_components := fun Y => congrArg (fun t => t.app Y) hr }, rfl, rfl⟩

/-- In the nerve of a category, the edge of an isomorphism is invertible. -/
theorem isInvertibleEdge_edgeMk_of_isIso {x y : D} (f : x ⟶ y) [IsIso f] :
    IsInvertibleEdge (nerve.edgeMk f) :=
  ⟨nerve.edgeMk (inv f), nerve.edgeMk (inv f),
    (nerve.edgeMk_id x) ▸ (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f),
    (nerve.edgeMk_id y) ▸ (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)⟩

/-- The map of a natural transformation is an invertible transformation exactly when every
component of the transformation is an isomorphism. -/
theorem isInvertibleTransformation_nerveHomotopy_iff {F F' : J ⥤ D} (α : F ⟶ F') :
    IsInvertibleTransformation (nerveHomotopy α) ↔ ∀ j, IsIso (α.app j) := by
  have key : ∀ j, IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ nerveHomotopy α))) ↔
      IsInvertibleEdge (nerve.edgeMk (α.app j)) := fun j =>
    ⟨isInvertibleEdge_of_edge_eq (component_nerveHomotopy α j),
      isInvertibleEdge_of_edge_eq (component_nerveHomotopy α j).symm⟩
  constructor
  · intro h j
    exact isIso_of_isInvertibleEdge_edgeMk _ ((key j).1 (h (nerveEquiv.symm j)))
  · intro h k
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
    have := h j
    exact (key j).2 (isInvertibleEdge_edgeMk_of_isIso _)

end InfinityCat
