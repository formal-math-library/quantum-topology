import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.Algebra.Group.Int.Units
import Mathlib.CategoryTheory.SingleObj

/-!
# The two signs as a category with a product

The group `{1, -1}` gives a category with one object.  As the group is abelian, multiplication is
a functor of two variables on its nerve.

## Main definitions and results

* `InfinityCat.Signs.mul`: the functor of two variables.
* `InfinityCat.Signs.sign`: the sign of an edge.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.Signs

/-- The category with one object and the morphisms `1` and `-1`. -/
abbrev OneObj : Type := SingleObj ℤˣ

/-- Multiplication of signs, as a functor. -/
def mulFunctor : OneObj × OneObj ⥤ OneObj where
  obj _ := SingleObj.star _
  map f := (show ℤˣ from f.1) * (show ℤˣ from f.2)
  map_id _ := one_mul (1 : ℤˣ)
  map_comp f g := mul_mul_mul_comm (show ℤˣ from g.1) (show ℤˣ from f.1) (show ℤˣ from g.2)
    (show ℤˣ from f.2)

/-- Multiplication of signs, as a functor of two variables on the nerve. -/
def mul : nerve OneObj ⊗ nerve OneObj ⟶ nerve OneObj where
  app _ := ↾fun σ => (σ.1.prod' σ.2) ⋙ mulFunctor
  naturality _ _ _ := rfl

/-- The sign of an edge. -/
def sign (f : (nerve OneObj) _⦋1⦌) : ℤˣ := f.map' 0 1

theorem vertex_ext (x y : (nerve OneObj) _⦋0⦌) : x = y :=
  ComposableArrows.ext₀ (Subsingleton.elim _ _)

/-- Maps into the nerve are equal if they agree on the edges of each chain. -/
theorem hom_ext {K : SSet.{0}} {g h : K ⟶ nerve OneObj}
    (e : ∀ m (k : K.obj m) (i j : Fin (m.unop.len + 1)) (l : i ≤ j),
      ((g.app m k).map (homOfLE l) : ℤˣ) = (h.app m k).map (homOfLE l)) : g = h :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun k =>
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun i j l => by
      rw [show l = homOfLE (leOfHom l) from Subsingleton.elim _ _]
      exact (e m k i j _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem sign_mul (f g : (nerve OneObj) _⦋1⦌) :
    sign (mul.app (op ⦋1⦌) (f, g)) = sign f * sign g :=
  rfl

theorem sign_σ (x : (nerve OneObj) _⦋0⦌) : sign ((nerve OneObj).σ 0 x) = 1 :=
  x.map_id 0

/-- The sign of the long edge of a triangle is the product of the other two. -/
theorem exists_simplex_iff (f g h : (nerve OneObj) _⦋1⦌) :
    (∃ σ : (nerve OneObj) _⦋2⦌, (nerve OneObj).δ 2 σ = f ∧ (nerve OneObj).δ 0 σ = g ∧
      (nerve OneObj).δ 1 σ = h) ↔ sign h = sign g * sign f := by
  constructor
  · rintro ⟨σ, rfl, rfl, rfl⟩
    exact σ.map_comp (homOfLE (show (0 : Fin 3) ≤ 1 by decide))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide))
  · intro he
    let σ : (nerve OneObj) _⦋2⦌ :=
      ComposableArrows.mk₂ (X₀ := SingleObj.star ℤˣ) (X₁ := SingleObj.star ℤˣ)
        (X₂ := SingleObj.star ℤˣ) (sign f) (sign g)
    refine ⟨σ, ?_, ?_, ?_⟩
    · exact ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
        (he.symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- An edge with a given sign. -/
def edge (ε : ℤˣ) (x y : (nerve OneObj) _⦋0⦌) : Edge x y :=
  Edge.mk (ComposableArrows.mk₁ (X₀ := SingleObj.star ℤˣ) (X₁ := SingleObj.star ℤˣ) ε) (vertex_ext _ _)
    (vertex_ext _ _)

theorem sign_edge (ε : ℤˣ) (x y : (nerve OneObj) _⦋0⦌) : sign (edge ε x y).edge = ε :=
  rfl

/-- Every transformation of functors into the signs is invertible. -/
theorem isInvertibleTransformation {K : SSet.{0}} (t : K ⊗ Δ[1] ⟶ nerve OneObj) :
    IsInvertibleTransformation t := fun k => by
  let f : SingleObj.star ℤˣ ⟶ SingleObj.star ℤˣ :=
    sign (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ t))
  have : IsIso f := inferInstance
  refine isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) ?_ (isInvertibleEdge_edgeMk_of_isIso f)
  exact ComposableArrows.ext₁ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat.Signs
