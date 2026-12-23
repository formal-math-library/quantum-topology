import Canon.Lemmas.InfinityCat.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Maps from a simplicial set to the nerve of a category

A map from a simplicial set `A` to the nerve of a category `E` is given by a function from the
vertices of `A` to the objects of `E` and a function from the edges of `A` to the morphisms of
`E` that sends degenerate edges to identities and the commutative triangles of `A`, its
`2`-simplices, to commutative triangles.

## Main definitions and results

* `InfinityCat.edgeOf`, `InfinityCat.edgeOfCompStruct`: the edges of a simplex between its
  vertices, and the commutative triangles they form.
* `InfinityCat.nerveLift`: the map to the nerve given by such functions.
* `InfinityCat.nerveLift_app_zero`, `InfinityCat.nerveLift_app_edge`: its values on vertices
  and on edges.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

section EdgeOf

variable {A : SSet.{w}}

/-- The edge of a simplex between its vertices `i ≤ j`. -/
def edgeOf {n : SimplexCategoryᵒᵖ} (σ : A.obj n) (i j : Fin (n.unop.len + 1)) (h : i ≤ j) :
    Edge (vertexOf σ i) (vertexOf σ j) :=
  Edge.mk (A.map (SimplexCategory.mkOfLe (n := n.unop.len) i j h).op σ)
    (by
      change A.map (SimplexCategory.δ 1).op _ = _
      unfold vertexOf
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 3
      exact congrArg _ (SimplexCategory.Hom.ext_zero_left _ _))
    (by
      change A.map (SimplexCategory.δ 0).op _ = _
      unfold vertexOf
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 3
      exact congrArg _ (SimplexCategory.Hom.ext_zero_left _ _))

/-- The edge of a simplex from a vertex to itself is degenerate. -/
lemma edgeOf_self {n : SimplexCategoryᵒᵖ} (σ : A.obj n) (i : Fin (n.unop.len + 1)) :
    edgeOf σ i i le_rfl = Edge.id (vertexOf σ i) := by
  apply Edge.ext
  change A.map (SimplexCategory.mkOfLe (n := n.unop.len) i i le_rfl).op σ =
    A.map (SimplexCategory.σ 0).op (A.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
  rw [← Functor.map_comp_apply, ← op_comp]
  congr 3
  exact congrArg _ (SimplexCategory.Hom.ext_one_left _ _)

/-- The edges of a simplex between three of its vertices `i ≤ j ≤ k` form a commutative
triangle. -/
def edgeOfCompStruct {n : SimplexCategoryᵒᵖ} (σ : A.obj n) (i j k : Fin (n.unop.len + 1))
    (hij : i ≤ j) (hjk : j ≤ k) :
    Edge.CompStruct (edgeOf σ i j hij) (edgeOf σ j k hjk) (edgeOf σ i k (hij.trans hjk)) :=
  Edge.CompStruct.mk
    (A.map (SimplexCategory.mkOfLeComp (n := n.unop.len) i j k hij hjk).op σ)
    (by
      change A.map (SimplexCategory.δ 2).op _ = A.map _ σ
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 3
      exact congrArg _ (SimplexCategory.Hom.ext_one_left _ _))
    (by
      change A.map (SimplexCategory.δ 0).op _ = A.map _ σ
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 3
      exact congrArg _ (SimplexCategory.Hom.ext_one_left _ _))
    (by
      change A.map (SimplexCategory.δ 1).op _ = A.map _ σ
      rw [← Functor.map_comp_apply, ← op_comp]
      congr 3
      exact congrArg _ (SimplexCategory.Hom.ext_one_left _ _))

/-- The edges of the image of a simplex under a simplicial operator are edges of the
simplex. -/
lemma edgeOf_map_edge {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (σ : A.obj n)
    (i j : Fin (m.unop.len + 1)) (h : i ≤ j) :
    (edgeOf (A.map φ σ) i j h).edge =
      (edgeOf σ (φ.unop.toOrderHom i) (φ.unop.toOrderHom j)
        (φ.unop.toOrderHom.monotone h)).edge := by
  change A.map _ (A.map φ σ) = A.map _ σ
  rw [← Functor.map_comp_apply]
  congr 3
  exact congrArg _ (SimplexCategory.Hom.ext_one_left _ _)

end EdgeOf

section NerveLift

variable {A : SSet.{max u v}} {E : Type u} [Category.{v} E]
  (obj : A _⦋0⦌ → E) (map : ∀ {x y : A _⦋0⦌}, Edge x y → (obj x ⟶ obj y))

/-- A function on edges with values in the morphisms of a category takes the same value, up
to the identification of the endpoints, on two edges with the same underlying simplex. -/
lemma map_eq_of_edge_eq {x y x' y' : A _⦋0⦌} (hx : x = x') (hy : y = y') (e : Edge x y)
    (e' : Edge x' y') (h : e.edge = e'.edge) :
    map e = eqToHom (congrArg obj hx) ≫ map e' ≫ eqToHom (congrArg obj hy).symm := by
  subst hx hy
  obtain rfl : e = e' := Edge.ext h
  simp

variable (map_id : ∀ x : A _⦋0⦌, map (Edge.id x) = 𝟙 (obj x))
  (map_comp : ∀ {x y z : A _⦋0⦌} {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z},
    Edge.CompStruct e₀₁ e₁₂ e₀₂ → map e₀₁ ≫ map e₁₂ = map e₀₂)

/-- The chain of a category given by a simplex of a simplicial set, a function from the
vertices to the objects and a function from the edges to the morphisms that respects
degenerate edges and commutative triangles. -/
def nerveLiftChain {n : SimplexCategoryᵒᵖ} (σ : A.obj n) : ComposableArrows E n.unop.len where
  obj i := obj (vertexOf σ i)
  map {i j} f := map (edgeOf σ i j (leOfHom f))
  map_id i := by
    rw [← map_id]
    exact congrArg map (edgeOf_self σ i)
  map_comp {i j k} f g := (map_comp (edgeOfCompStruct σ i j k (leOfHom f) (leOfHom g))).symm

/-- The map from a simplicial set to the nerve of a category given by a function from the
vertices to the objects and a function from the edges to the morphisms that respects
degenerate edges and commutative triangles. -/
def nerveLift : A ⟶ nerve E where
  app n := ↾fun σ ↦ nerveLiftChain obj map map_id map_comp σ
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
    refine (CategoryTheory.Functor.ext (fun i ↦ congrArg obj (vertexOf_map φ σ i))
      fun i j f ↦ ?_)
    exact map_eq_of_edge_eq obj map (vertexOf_map φ σ i) (vertexOf_map φ σ j) _ _
      (edgeOf_map_edge φ σ i j (leOfHom f))

/-- The vertex `0` of a vertex is the vertex itself. -/
lemma vertexOf_zero_self {X : SSet.{w}} (x : X _⦋0⦌) : vertexOf x 0 = x := by
  unfold vertexOf
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [h]
  exact congrFun (congrArg (fun g : X _⦋0⦌ ⟶ X _⦋0⦌ ↦ (g : X _⦋0⦌ → X _⦋0⦌)) (X.map_id _)) x

/-- The lift to the nerve sends a vertex to the vertex of its object. -/
lemma nerveLift_app_zero (x : A _⦋0⦌) :
    (nerveLift obj map map_id map_comp).app (op ⦋0⦌) x = nerveEquiv.symm (obj x) :=
  ComposableArrows.ext₀ (congrArg obj (vertexOf_zero_self x))

/-- The lift to the nerve sends an edge to the edge of its morphism. -/
lemma nerveLift_app_edge {x y : A _⦋0⦌} (e : Edge x y) :
    (nerveLift obj map map_id map_comp).app (op ⦋1⦌) e.edge = ComposableArrows.mk₁ (map e) := by
  have h₀ : vertexOf e.edge 0 = x :=
    (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ A.map f.op e.edge)
      (SimplexCategory.Hom.ext_zero_left _ _)).trans e.src_eq
  have h₁ : vertexOf e.edge 1 = y :=
    (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ A.map f.op e.edge)
      (SimplexCategory.Hom.ext_zero_left _ _)).trans e.tgt_eq
  have h : (edgeOf e.edge 0 1 (Fin.zero_le _)).edge = e.edge := by
    have h' : SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le _) = 𝟙 _ :=
      SimplexCategory.Hom.ext_one_left _ _
    change A.map (SimplexCategory.mkOfLe (n := 1) 0 1 (Fin.zero_le _)).op e.edge = e.edge
    rw [h']
    exact congrFun (congrArg (fun g : A _⦋1⦌ ⟶ A _⦋1⦌ ↦ (g : A _⦋1⦌ → A _⦋1⦌)) (A.map_id _))
      e.edge
  refine ComposableArrows.ext₁ (congrArg obj h₀) (congrArg obj h₁) ?_
  exact map_eq_of_edge_eq obj map h₀ h₁ _ _ h

end NerveLift

end InfinityCat
