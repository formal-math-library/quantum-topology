import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.DiagramValues
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Classes of maps from spheres along simplices of animated algebras

When the classes of maps from the `n`-sphere into the space at one variable of an animated algebra
are determined by their value at the base point, so are those of every source of an invertible
edge to it, and the model in dg algebras of such an algebra has no homology in degree `n`.

## Main results

* `LanglandsSpectral.InjectiveSphereClasses.of_invertibleEdge`.
* `LanglandsSpectral.InjectiveSphereClasses.subsingleton_homologyModule`.
* `LanglandsSpectral.injective_piZeroChain_map`: maps of components.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.animatedAlgebras (sphere basePoint sphereEvaluation sphereClasses piZeroChain)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ}

/-- The map of an invertible edge of the nerve of a category is invertible. -/
theorem isIso_nerve_map_of_isInvertibleEdge {C : Type (u + 1)} [Category.{u} C]
    {x y : (nerve C : SSet.{u + 1}) _⦋0⦌} {e : Edge x y} (he : InfinityCat.IsInvertibleEdge e) :
    IsIso ((show ComposableArrows C 1 from e.edge).map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  refine isIso_of_isInvertibleEdge_edgeMk _ (InfinityCat.isInvertibleEdge_of_edge_eq (f := e) ?_ he)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Classes of maps from the `n`-sphere into the space at one variable at the vertex `i` of a
simplex are determined by their value at the base point. -/
abbrev InjectiveSphereClasses (n : ℕ) (σ : (animatedAlgebras k).obj m)
    (i : Fin (m.unop.len + 1)) : Prop :=
  Function.Injective ((evaluateClasses (basePoint.{u} n)).app
    (kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))))

/-- The spaces along a chain of diagrams are the values of the diagrams. -/
theorem kanObj_diagrams (s : ComposableArrows (ProductDiagram k) m.unop.len)
    (x : Fin (m.unop.len + 1) × (PolynomialAlgebraCat k)ᵒᵖ) :
    kanObj (simplexValues ((ProductDiagram.toAnimated k).app m s)) x =
      (s.obj x.1).obj.obj x.2 :=
  rfl

/-- The spaces along a face or degeneracy are the restricted ones. -/
theorem kanObj_simplexValues_map {n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (σ : (animatedAlgebras k).obj m) (i : Fin (n.unop.len + 1))
    (R : (PolynomialAlgebraCat k)ᵒᵖ) :
    kanObj (simplexValues ((animatedAlgebras k).map θ σ)) (i, R) =
      kanObj (simplexValues σ) (θ.unop.toOrderHom i, R) := by
  rw [simplexValues_map]
  rfl

/-- A map of components injective at one variable gives an injective map of algebras of
components. -/
theorem injective_piZeroChain_map (s : ComposableArrows (ProductDiagram k) m.unop.len)
    {i j : Fin (m.unop.len + 1)} (f : i ⟶ j)
    (h : Function.Injective (mapπ₀ ((s.map f).hom.app (op ⟨1⟩)).hom)) :
    Function.Injective ((piZeroChain ((ProductDiagram.toAnimated k).app m s)).map f).hom := by
  intro a b hab
  have e := valuesFunctor_diagrams_map isProductInvariant_componentsFunctor.constant s
    (x := (i, op (⟨1⟩ : PolynomialAlgebraCat k))) (y := (j, op ⟨1⟩)) (f, 𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact h (((congrArg (fun g => g a) e).symm.trans hab).trans (congrArg (fun g => g b) e))

/-- The property at a vertex of a face or degeneracy. -/
theorem injectiveSphereClasses_map_iff (n : ℕ) {m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (σ : (animatedAlgebras k).obj m) (i : Fin (m'.unop.len + 1)) :
    InjectiveSphereClasses n ((animatedAlgebras k).map θ σ) i ↔
      InjectiveSphereClasses n σ (θ.unop.toOrderHom i) := by
  unfold InjectiveSphereClasses
  rw [kanObj_simplexValues_map]

/-- The property at the end of an invertible edge passes to its start. -/
theorem InjectiveSphereClasses.of_invertibleEdge (n : ℕ) {v w : (animatedAlgebras k) _⦋0⦌}
    (e : Edge v w) (he : InfinityCat.IsInvertibleEdge e)
    (h : InjectiveSphereClasses n w (0 : Fin 1)) : InjectiveSphereClasses n v (0 : Fin 1) := by
  have h₁ : InjectiveSphereClasses n e.edge (1 : Fin 2) :=
    (injectiveSphereClasses_map_iff n (SimplexCategory.δ (0 : Fin 2)).op e.edge (0 : Fin 1)).1
      (by erw [e.tgt_eq]; exact h)
  have h₀ : InjectiveSphereClasses n e.edge (0 : Fin 2) := by
    let f := homOfLE (Fin.zero_le (1 : Fin 2))
    have hiso : IsIso ((sphereClasses n e.edge).map f) := isIso_nerve_map_of_isInvertibleEdge
      (he.map (invariantAlgebra (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))))
    intro a b hab
    have hn : ∀ c : (sphereClasses n e.edge).obj (0 : Fin 2),
        ((sphereEvaluation n e.edge).app (1 : Fin 2)).hom
          (((sphereClasses n e.edge).map f).hom c) =
        ((piZeroChain e.edge).map f).hom (((sphereEvaluation n e.edge).app (0 : Fin 2)).hom c) :=
      fun c => congrArg (fun g => g.hom c) ((sphereEvaluation n e.edge).naturality f)
    exact (CommAlgCat.algEquivOfIso (asIso ((sphereClasses n e.edge).map f))).injective
      (h₁ ((hn a).trans ((congrArg ((piZeroChain e.edge).map f).hom hab).trans (hn b).symm)))
  have := (injectiveSphereClasses_map_iff n (SimplexCategory.δ (1 : Fin 2)).op e.edge
    (0 : Fin 1)).2 h₀
  erw [e.src_eq] at this
  exact this

/-- A dg algebra whose classes of maps from the `n`-sphere are determined by their value at the
base point has no homology in degree `n`. -/
theorem InjectiveSphereClasses.subsingleton_homologyModule [Algebra ℚ k] (n : ℕ)
    {σ : (DGAlgebra k).obj m} {i : Fin (m.unop.len + 1)}
    (h : InjectiveSphereClasses n ((toAnimated k).app m σ) i) :
    Subsingleton ((simplexAlgebra σ i).1.homologyModule (n : ℤ)) := by
  have : Subsingleton (animatedAlgebras.homotopyGroup n ((toAnimated k).app m σ) i) :=
    ⟨fun a b => Subtype.ext (h ((RingHom.mem_ker.1 a.2).trans (RingHom.mem_ker.1 b.2).symm))⟩
  exact (homotopyGroupEquiv σ i n).toEquiv.subsingleton

end LanglandsSpectral

end
