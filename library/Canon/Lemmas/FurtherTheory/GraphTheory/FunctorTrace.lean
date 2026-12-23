/-
Functors on decorated cobordisms take products with the circle to dimensions.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedDuality
import Canon.Lemmas.FurtherTheory.GraphTheory.ZigzagTrace

/-!
# The product with the circle has the dimension as its number

A symmetric monoidal functor from decorated cobordisms to vector spaces, given on representatives,
takes the composite of the two bent cylinders over a decorated surface to the dimension of the
space of the surface.

## Main definitions and results

* `FurtherTheory.GraphTheory.graphFunctor`, `FurtherTheory.GraphTheory.graphFunctorMonoidal`: the
  functor on the category of decorated cobordisms.
* `FurtherTheory.GraphTheory.number_eq_finrank`
-/

open CategoryTheory MonoidalCategory DGGPR DecoratedCobordism SkeinStructure.GraphBasis BordismB
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe w w' v u

namespace FurtherTheory.GraphTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Functor

variable {V : Type w} [Category.{w'} V] [MonoidalCategory V] [BraidedCategory V]
  {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ V ≅ obj DecoratedSurface.empty} (h : IsGraphFunctor obj map μ u)

/-- A functor given on representatives, on the category of decorated cobordisms. -/
def graphFunctor : GraphCob C ⥤ V where
  obj S := obj S.surface
  map {S T} := Quotient.lift (fun M => map M) fun M M' hd => h.map_congr M M' hd
  map_id S := h.map_id S.surface _
    (exists_isMappingCylinder (SurfaceIso.refl S.surface)).choose_spec.2
  map_comp {S T U} f g := by
    obtain ⟨M, rfl⟩ := GraphCob.exists_homMk f
    obtain ⟨N, rfl⟩ := GraphCob.exists_homMk g
    exact h.map_comp M N _ (exists_isGluing M N).choose_spec

/-- The multiplication is natural on classes of cobordisms. -/
theorem graphFunctor_map_tensor {S T S' T' : GraphCob C} (f : S ⟶ T) (g : S' ⟶ T') :
    ((graphFunctor h).map f ⊗ₘ (graphFunctor h).map g) ≫ (μ T.surface T'.surface).hom =
      (μ S.surface S'.surface).hom ≫ (graphFunctor h).map (f ⊗ₘ g) := by
  obtain ⟨M, rfl⟩ := GraphCob.exists_homMk f
  obtain ⟨N, rfl⟩ := GraphCob.exists_homMk g
  obtain ⟨X, -, hX⟩ := exists_isDisjointUnion M N
  rw [GraphCob.homMk_tensor hX]
  exact h.μ_natural M N X hX

/-- The monoidal structure of the functor. -/
def graphFunctorMonoidal : (graphFunctor h).CoreMonoidal where
  εIso := u
  μIso S T := μ S.surface T.surface
  μIso_hom_natural_left {X Y} f Z := by
    have := graphFunctor_map_tensor h f (𝟙 Z)
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at this
  μIso_hom_natural_right {X Y} Z f := by
    have := graphFunctor_map_tensor h (𝟙 Z) f
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at this
  associativity _ _ _ := h.associativity _ _ _ _
    (exists_isMappingCylinder (SurfaceIso.sumAssoc _ _ _)).choose_spec.2
  left_unitality _ := h.left_unitality _ _
    (exists_isMappingCylinder (SurfaceIso.emptySum _)).choose_spec.2
  right_unitality _ := h.right_unitality _ _
    (exists_isMappingCylinder (SurfaceIso.sumEmpty _)).choose_spec.2

/-- The functor respects the symmetries. -/
theorem graphFunctor_braided (S T : GraphCob C) :
    (μ S.surface T.surface).hom ≫ (graphFunctor h).map (β_ S T).hom =
      (β_ (obj S.surface) (obj T.surface)).hom ≫ (μ T.surface S.surface).hom :=
  h.braided _ _ _ (exists_isMappingCylinder (SurfaceIso.sumComm _ _)).choose_spec.2

end Functor

section Linear

variable {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

/-- **The number of the product with the circle is the dimension**: a closed cobordism composed of
the two bent cylinders over a surface has the dimension of the space of the surface as its
number. -/
theorem number_eq_finrank (h : IsGraphFunctor obj map μ u) {S : GraphCob C} {n : ℕ}
    (D : MarkTubes S.surface n) {a b : ℤ} (hab : a + b = 0)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : coev D a ≫ (β_ S ⟨opposite S.surface⟩).hom ≫ ev D b =
      GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) X) :
    u.hom ≫ map X ≫ u.inv =
      (Module.finrank k (obj S.surface) : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) := by
  let F := graphFunctor h
  let _ : F.Monoidal := (graphFunctorMonoidal h).toMonoidal
  have hz := map_zigzag F (coev D a) (ev D b) (coev_ev D hab)
  refine ModuleCat.hom_ext (LinearMap.ext_ring
    (Eq.trans ?_ ((trace_of_zigzag hz).trans (mul_one _).symm)))
  refine congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k) => f.hom (1 : k)) ?_
  have h1 : u.hom ≫ map X ≫ u.inv = ε F ≫ F.map (GraphCob.homMk (S := 𝟙_ (GraphCob C))
      (T := 𝟙_ (GraphCob C)) X) ≫ η F := rfl
  have h2 : δ F S ⟨opposite S.surface⟩ ≫ (β_ (F.obj S) (F.obj ⟨opposite S.surface⟩)).hom ≫
      Functor.LaxMonoidal.μ F ⟨opposite S.surface⟩ S =
      F.map (β_ S ⟨opposite S.surface⟩).hom :=
    (congrArg ((μ S.surface (opposite S.surface)).inv ≫ ·)
      (graphFunctor_braided h S ⟨opposite S.surface⟩)).symm.trans (Iso.inv_hom_id_assoc _ _)
  rw [h1, ← hX, F.map_comp, F.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h2]

end Linear

end FurtherTheory.GraphTheory

end
