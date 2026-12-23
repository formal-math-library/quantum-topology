/-
The space of the sphere with three marked points in the Reshetikhin–Turaev graph field theory.
-/
import Canon.Lemmas.FurtherTheory.GraphTheory.FunctorTrace
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Invariant
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Product

/-!
# The space of the sphere with three marked points

In the Reshetikhin–Turaev graph field theory of a modular category the sphere with three marked
points of the colours `X`, `Y`, `Z` and the signs `+`, `+`, `-` has a space of the dimension of
`Hom(Z, X ⊗ Y)`: this dimension is the invariant of the product of the sphere with the circle.

## Main definitions and results

* `FurtherTheory.GraphTheory.threeMarkedSphere`: the sphere with three marked points.
* `FurtherTheory.GraphTheory.finrank_obj_threeMarkedSphere`
-/

open CategoryTheory MonoidalCategory TensorCat BordismB DGGPR DecoratedCobordism ReshetikhinTuraev
open SkeinStructure.GraphBasis CGP.Keychain RibbonGraphB Set

noncomputable section

universe w v u

namespace FurtherTheory.GraphTheory

open MarkedSphere

/-- The sphere with its only Lagrangian subspace and three marked points on a great circle, with
the colours `A` and the signs `+`, `+`, `-`. -/
def threeMarkedSphere {C : Type u} (A : Fin 3 → C) : DGGPR.DecoratedSurface C :=
  markedSphere (range (mark A)) (finite_range _) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [injective_place h])

section Composite

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The composite of the two bent cylinders over a surface is the class of any gluing of them. -/
theorem coev_braiding_ev_eq {S : GraphCob C} {n : ℕ} (D : MarkTubes S.surface n) {a b : ℤ}
    {X : DGGPR.DecoratedCobordism (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)
      DGGPR.DecoratedSurface.empty}
    (hX : (Bent.inCob D a).IsGluing ((Bent.outCob D b).relabelIn
      (SurfaceIso.sumComm S.surface (opposite S.surface))) X) :
    coev D a ≫ (β_ S ⟨opposite S.surface⟩).hom ≫ ev D b =
      GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) X := by
  refine Eq.trans ?_ (GraphCob.homMk_comp (S := 𝟙_ (GraphCob C))
    (T := S ⊗ ⟨opposite S.surface⟩) (U := 𝟙_ (GraphCob C)) hX)
  exact congrArg (coev D a ≫ ·) (ofIso_comp_homMk (R := S ⊗ ⟨opposite S.surface⟩)
    (S := ⟨opposite S.surface⟩ ⊗ S) (T := 𝟙_ (GraphCob C))
    (SurfaceIso.sumComm S.surface (opposite S.surface)) (Bent.outCob D b))

end Composite

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k} {obj : DGGPR.DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DGGPR.DecoratedSurface C}, DGGPR.DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DGGPR.DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{v} k) ≅ obj DGGPR.DecoratedSurface.empty}

/-- **The space of the sphere with three marked points** of the colours `X`, `Y`, `Z` and the signs
`+`, `+`, `-` has the dimension of `Hom(Z, X ⊗ Y)`. -/
theorem finrank_obj_threeMarkedSphere (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0)
    (hZ : IsGraphTQFT k θ D obj map μ u) (A : Fin 3 → C) :
    Module.finrank k (obj (threeMarkedSphere A)) = Module.finrank k (A 2 ⟶ A 0 ⊗ A 1) := by
  obtain ⟨n, ⟨T⟩⟩ := exists_markTubes (threeMarkedSphere A)
  have hfig : (graph A).figure = (circlesFigure (range (mark A)) univ, ∅) :=
    (figure_graph A).trans (figure_drawing A)
  let X : DGGPR.DecoratedCobordism (DGGPR.DecoratedSurface.empty : DGGPR.DecoratedSurface C)
    DGGPR.DecoratedSurface.empty := ⟨closedBordism, graph A, 0⟩
  have hX : u.hom ≫ map X ≫ u.inv = (Module.finrank k (obj (threeMarkedSphere A)) : k) •
      𝟙 (𝟙_ (ModuleCat.{v} k)) :=
    number_eq_finrank hZ.1 (S := ⟨threeMarkedSphere A⟩) T (add_zero 0)
      (coev_braiding_ev_eq (S := ⟨threeMarkedSphere A⟩) T (isGluing_circles T 0 0 hfig))
  obtain ⟨Q, hQ, -, hall⟩ := hZ.2.2 X (inferInstanceAs (ConnectedSpace CGP.Keychain.Space))
  obtain rfl : Q = (drawing A).graph := InManifold.ext_figure (Eq.trans hQ (figure_graph A))
  have h := congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
    (hX.symm.trans (hall _ (isGraphInvariant_drawing hθ hS hD hD0 A)))
  exact_mod_cast (by simpa using h : (Module.finrank k (obj (threeMarkedSphere A)) : k) =
    (Module.finrank k (A 2 ⟶ A 0 ⊗ A 1) : k))

end FurtherTheory.GraphTheory

end
