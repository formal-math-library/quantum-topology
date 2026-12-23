import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BisimplicialZero
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Columns
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.FirstVertex
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Restriction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.SimplicesSmall
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Strings
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Vertices

/-!
# Equivariant functors on simplices

Let `τ` be a free involution of a category `Q` and `θ` one of a category `V` with sections of
contractible diagrams. The strings of equivariant functors from `Q` to `V` are equivalent to the
equivariant functors on the simplices of the cylinders on the nerve of `Q`, by their values at first
vertices: this is restriction along the first vertex, whose slices contract.

## Main definitions

* `vertexFunctor τ θ n`: the values of strings of `n` morphisms at first vertices.

## Main results

* `isWeakEquivalence_evalVertices`: equivariant functors are determined up to equivalence by their
  values at first vertices.
-/

universe u v w p

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- The values of diagrams of equivariant functors at places that depend on the object. -/
def mixAt {P : Type p} [Category.{p} P] {σ : IdInvolution P} {V : Type w} [Category.{v} V]
    {θ : IdInvolution V} {K : Type} [PartialOrder K] (a : P ⥤ K) :
    (K ⥤ EquivariantFunctor σ θ) ⥤ EquivariantFunctor σ θ where
  obj F := (mixFunctor F).obj a
  map {F G} t := ObjectProperty.homMk
    { app := fun x => (t.app (a.obj x)).hom.app x
      naturality := fun x y g => by
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
        exact (congrArg (_ ≫ ·) (congrArg (fun f => f.hom.app y) (t.naturality (a.map g)))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            ((t.app (a.obj x)).hom.naturality g))) }

variable {Q V : Type w} [Category.{v} Q] [Category.{v} V] (τ : IdInvolution Q)
  (θ : IdInvolution V)

/-- The values of strings of equivariant functors at first vertices, as a functor. -/
noncomputable def vertexFunctor (n : SimplexCategory) :
    EquivariantFunctor (trivialInvolution (Fin (n.len + 1)))
      (trivialInvolution (EquivariantFunctor τ θ)) ⥤
      EquivariantFunctor (simplicesInvolution
        ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj τ.superspace)).obj n)) θ :=
  ObjectProperty.ι _ ⋙ (Functor.whiskeringRight _ _ _).obj
    (EquivariantFunctor.restrict (firstVertex τ n) θ (firstVertex_map_involution τ n)) ⋙
      mixAt (baseVertex _ n)

/-- The values of strings of equivariant functors at first vertices are natural. -/
noncomputable def vertexMap :
    simplexDiagram.op ⋙ functorSpace (trivialInvolution (EquivariantFunctor τ θ)) ⟶
      cylinderFunctors θ τ.superspace where
  app n := nerveMap (vertexFunctor τ θ n.unop)
  naturality n n' f := by
    ext m F
    rfl

variable {τ θ}

/-- The values of constant strings at first vertices. -/
noncomputable def constVertices (n : SimplexCategory) :
    EquivariantFunctor.restrict (firstVertex τ n) θ (firstVertex_map_involution τ n) ⟶
      constString _ n.len ⋙ vertexFunctor τ θ n where
  app _ := ObjectProperty.homMk
    { app := fun _ => 𝟙 _
      naturality := fun _ _ _ => (Category.id_comp _).symm }
  naturality _ _ _ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm))

variable [Small.{u} Q] [LocallySmall.{u} Q] (S : Sections.{u} θ)

include S in
/-- Strings of equivariant functors are determined up to equivalence by their values at first
vertices. -/
theorem isWeakEquivalence_vertexFunctor (s : Sign τ) (n : SimplexCategory) :
    IsWeakEquivalence (nerveMap (vertexFunctor τ θ n)) := by
  have := small_simplices.{u} ((cylinders ((ActionSimplex.toPresheaf BZTwo.X).obj
    τ.superspace)).obj n) fun m => inferInstanceAs (Small.{u}
      (ComposableArrows Q m.unop.of.len × (m.unop.of ⟶ n)))
  exact (isWeakEquivalence_constString _ n.len).of_comp_left
    ((isWeakEquivalence_nerveMap_restrict S s (firstVertex τ n) (firstVertex_map_involution τ n)
      (contracts_positiveSlice_firstVertex s n)).of_homotopyClass_eq
        (homotopyClass_nerveMap_eq (constVertices n)))

include S in
/-- Equivariant functors are determined up to equivalence by their values at first vertices. -/
theorem isWeakEquivalence_evalVertices (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f) :
    IsWeakEquivalence (evalVertices τ θ) := by
  obtain ⟨s⟩ := nonempty_sign hτ
  have e : evalVertices τ θ = (nerveIsoColumn _).hom ≫
      ((flipFunctor _ _ _).map (vertexMap τ θ)).app (op ⦋0⦌) := by
    ext n F
    exact ComposableArrows.ext₀ rfl
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_flip_zero (vertexMap τ θ)
    (fun n => isWeakEquivalence_vertexFunctor S s n.unop)
    (isWeakEquivalence_column _ simplexDiagram (fun _ => 𝟭 _) fun _ _ => rfl)
    (isWeakEquivalence_column θ _ (baseVertex _) fun _ _ => rfl))

end FurtherProofs.MultifusionClassification
