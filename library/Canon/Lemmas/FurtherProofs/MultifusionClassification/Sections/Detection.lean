import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FamilyMap
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FirstSection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Probe
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.VerticesEquivalence

/-!
# Equivariant functors and sections over flags

A string of equivariant functors from `Q` to `V` gives a map from a cylinder on the nerve of `Q` to
the space of flags of `V`, so every simplex of the cylinder has an object of sections. Up to a
natural transformation it is the value of the functors at the first vertex of the simplex, so the
functors can be recovered from it.

## Main results

* `isWeakEquivalence_familyValue_comp_flagElement`: the map from strings of equivariant functors to
  these objects of sections is a weak equivalence.
-/

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {Q V : Type w} [Category.{v} Q] [Category.{v} V] {τ : IdInvolution Q}
  {θ : IdInvolution V}

/-- Pulling back elements is natural in the presheaf. -/
theorem pullElement_comp {Z W : Superspace.{u}}
    {Φ Ψ : ((ActionSimplex BZTwo.{u}.X)ᵒᵖ ⥤ Type u)ᵒᵖ ⥤ Type u} (α : Φ ⟶ Ψ)
    (t : Φ.obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj W))) :
    pullElement Z Φ t ≫ Functor.whiskerLeft _ α = pullElement Z Ψ (α.app _ t) := by
  ext n a
  exact NatTrans.naturality_apply α (cylinderMap a).op t

/-- Pulling back elements is natural in the space of values. -/
theorem familyValue_comp_pullElement {W W' : Superspace.{max w v}} (e : θ.superspace ⟶ W)
    (g : W ⟶ W') (Φ : ((ActionSimplex BZTwo.{max w v}.X)ᵒᵖ ⥤ Type (max w v))ᵒᵖ ⥤ Type (max w v))
    (t : Φ.obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj W'))) :
    familyValue (e ≫ g) ≫ pullElement τ.superspace Φ t = familyValue e ≫
      pullElement τ.superspace Φ (Φ.map ((ActionSimplex.toPresheaf BZTwo.X).map g).op t) := by
  ext n F
  exact Φ.map_comp_apply ((ActionSimplex.toPresheaf BZTwo.X).map g).op
    (cylinderMap ((familyValue e).app n F)).op t

/-- Signs are taken out of the values of equivariant functors. -/
theorem EquivariantFunctor.map_comp_pow {F G : EquivariantFunctor τ θ} (η : F ⟶ G) {x y : Q}
    (f : x ⟶ y) (z : Parity.{max w v}) :
    F.obj.map ((f ≫ τ.pow z y) ≫ 𝟙 y) ≫ η.hom.app y =
      (F.obj.map f ≫ η.hom.app y) ≫ θ.pow z _ := by
  rw [Category.comp_id, F.obj.map_comp, F.map_pow, Category.assoc, Category.assoc, θ.pow_naturality]

/-- The values of a string of functors at first vertices are the first vertices of its values. -/
theorem vertexValue_eq {n : SimplexCategoryᵒᵖ}
    (F : ComposableArrows (EquivariantFunctor τ θ) n.unop.len) :
    vertexValue τ θ (n := n.unop) F =
      (simplices.map (cylinderMap ((familyValue (𝟙 θ.superspace)).app n F))).1 ⋙ nerveVertex θ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    let X := SignedSimplex.toAction.op ⋙
      (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n.unop
    have key (z : X.obj y.1) (h : X.map f.1 x.2 = z) :
        (vertexValue τ θ (n := n.unop) F).map (Y := ⟨y.1, z⟩) ⟨f.1, h⟩ =
          ((simplices.map (cylinderMap ((familyValue (𝟙 θ.superspace)).app n F))).1 ⋙
            nerveVertex θ).map (Y := ⟨y.1, z⟩) ⟨f.1, h⟩ := by
      subst h
      exact (EquivariantFunctor.map_comp_pow _ _ _).trans (Category.comp_id _).symm
    exact key y.2 f.2

variable (θ) in
/-- The strings of equivariant functors on the simplices of a presheaf. -/
noncomputable abbrev simplicesFunctors (m : SimplexCategory) :
    ((ActionSimplex BZTwo.{max w v}.X)ᵒᵖ ⥤ Type (max w v))ᵒᵖ ⥤ Type (max w v) :=
  simplices.op ⋙ functorSpace θ ⋙ (evaluation _ _).obj (op m)

variable (θ) in
/-- The faces of strings of equivariant functors. -/
noncomputable abbrev simplicesFunctorsMap {m n : SimplexCategory} (f : m ⟶ n) :
    simplicesFunctors θ n ⟶ simplicesFunctors θ m :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((evaluation _ _).map f.op))

variable (θ) in
/-- The first vertices of the simplices of the nerve, as an element. -/
noncomputable def vertexElement :
    (simplicesFunctors θ ⦋0⦌).obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj θ.superspace)) :=
  ComposableArrows.mk₀ ⟨nerveVertex θ, nerveVertex_map_involution θ⟩

/-- The sections over the flags of the simplices of the space of flags, as an element. -/
noncomputable def flagElement (S : SmallSections.{u, v, w, 0} θ) :
    (simplicesFunctors θ ⦋0⦌).obj
      (op ((ActionSimplex.toPresheaf BZTwo.X).obj (flagSuperspace θ))) :=
  ComposableArrows.mk₀ ⟨flagSections S, flagSections_map_involution S⟩

/-- The comparison of first vertices with sections over flags, as an element. -/
noncomputable def comparisonElement (S : SmallSections.{u, v, w, 0} θ) :
    (simplicesFunctors θ ⦋1⦌).obj (op ((ActionSimplex.toPresheaf BZTwo.X).obj θ.superspace)) :=
  ComposableArrows.mk₁ (X₀ := ⟨nerveVertex θ, nerveVertex_map_involution θ⟩)
    (X₁ := ⟨(simplices.map ((ActionSimplex.toPresheaf BZTwo.X).map (toFlagSuperspace θ))).1 ⋙
      flagSections S, fun _ => flagSections_map_involution S _⟩)
    (ObjectProperty.homMk (toFlagSections S))

/-- The values at first vertices as a pull back. -/
theorem familyValue_comp_vertexElement : familyValue (𝟙 θ.superspace) ≫
    pullElement τ.superspace (simplicesFunctors θ ⦋0⦌) (vertexElement θ) =
      (evalVertices τ θ : nerve (EquivariantFunctor τ θ) ⟶ (cylinders ((ActionSimplex.toPresheaf
        BZTwo.X).obj τ.superspace)).op ⋙ simplicesFunctors θ ⦋0⦌) := by
  refine NatTrans.ext (funext fun n => ?_)
  ext F
  exact (ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext (vertexValue_eq F))).symm

variable (τ θ) in
/-- The faces of strings of equivariant functors on cylinders are weak equivalences. -/
theorem isWeakEquivalence_face (i : ⦋0⦌ ⟶ ⦋1⦌) :
    IsWeakEquivalence (Functor.whiskerLeft
      (cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).op
        (simplicesFunctorsMap θ i)) := by
  have h : IsWeakEquivalence (X := (cylinderFunctors θ τ.superspace).flip.obj (op ⦋1⦌))
      (Y := (cylinderFunctors θ τ.superspace).flip.obj (op ⦋0⦌))
        ((cylinderFunctors θ τ.superspace).flip.map i.op) := by
    refine (isWeakEquivalence_column θ _ (baseVertex _) (fun f x => rfl) ⦋1⦌).of_comp_left ?_
    rw [← Functor.map_comp, ← op_comp, Subsingleton.elim (i ≫ _) (𝟙 ⦋0⦌), op_id,
      CategoryTheory.Functor.map_id]
    exact isWeakEquivalence_id _
  exact h

/-- The source of the comparison is the first vertex. -/
theorem comparisonElement_zero (S : SmallSections.{u, v, w, 0} θ) :
    (simplicesFunctorsMap θ (⦋0⦌.const ⦋1⦌ 0)).app _ (comparisonElement S) = vertexElement θ :=
  ComposableArrows.ext₀ rfl

/-- The target of the comparison is the object of sections. -/
theorem comparisonElement_one (S : SmallSections.{u, v, w, 0} θ) :
    (simplicesFunctorsMap θ (⦋0⦌.const ⦋1⦌ 1)).app _ (comparisonElement S) =
      (simplicesFunctors θ ⦋0⦌).map ((ActionSimplex.toPresheaf BZTwo.X).map
        (toFlagSuperspace θ)).op (flagElement S) :=
  ComposableArrows.ext₀ rfl

/-- The sections over the flags of the values of equivariant functors detect equivalences. -/
theorem isWeakEquivalence_familyValue_comp_flagElement [Small.{u} Q] [LocallySmall.{u} Q]
    (S : Sections.{u} θ) (S' : SmallSections.{u, v, w, 0} θ)
    (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) :
    IsWeakEquivalence (familyValue (toFlagSuperspace θ) ≫
      pullElement τ.superspace (simplicesFunctors θ ⦋0⦌) (flagElement S')) := by
  let h := familyValue (𝟙 θ.superspace) ≫
    pullElement τ.superspace (simplicesFunctors θ ⦋1⦌) (comparisonElement S')
  have h₀ : h ≫ Functor.whiskerLeft _ (simplicesFunctorsMap θ (⦋0⦌.const ⦋1⦌ 0)) =
      (evalVertices τ θ : nerve (EquivariantFunctor τ θ) ⟶ (cylinders ((ActionSimplex.toPresheaf
        BZTwo.X).obj τ.superspace)).op ⋙ simplicesFunctors θ ⦋0⦌) := by
    rw [Category.assoc, pullElement_comp, comparisonElement_zero, familyValue_comp_vertexElement]
  have h₁ : h ≫ Functor.whiskerLeft _ (simplicesFunctorsMap θ (⦋0⦌.const ⦋1⦌ 1)) =
      familyValue (toFlagSuperspace θ) ≫
        pullElement τ.superspace (simplicesFunctors θ ⦋0⦌) (flagElement S') := by
    rw [Category.assoc, pullElement_comp, comparisonElement_one, ← familyValue_comp_pullElement,
      Category.id_comp]
  rw [← h₁]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_face τ θ _)
  refine (isWeakEquivalence_face τ θ (⦋0⦌.const ⦋1⦌ 0)).of_comp_right ?_
  rw [h₀]
  exact isWeakEquivalence_evalVertices S hτ

end FurtherProofs.MultifusionClassification
