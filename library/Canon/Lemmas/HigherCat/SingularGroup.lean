import Canon.HigherCat.SingularAction
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Lemmas on the simplicial group of a topological group and its actions

The operations of the group object on the extended singular complex of a topological group `G`
and of its action on the extended singular complex of a space `X` are computed pointwise;
continuous homomorphisms induce homomorphisms of simplicial groups and continuous equivariant
maps induce maps of module objects.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace HigherCat

open HigherBord

section Group

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The multiplication of the simplicial group of a topological group, on the simplices of a
given dimension, is the pointwise product. -/
theorem extSing.mul_app (n : SimplexCategoryᵒᵖ) (a b : C(ExtSimplex n.unop.len, G)) :
    (MonObj.mul (X := ContinuousMap.yonedaPresheaf extSimplexTop G)).app n (a, b) =
        extSing.mulSimplex G a b :=
  rfl

variable {G} {H : Type u} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- A continuous homomorphism of topological groups induces a homomorphism of simplicial
groups. -/
instance extSing.isMonHom_map (φ : G →ₜ* H) : IsMonHom (extSing.map (φ : C(G, H))) where
  one_hom := by
    ext n x
    exact ContinuousMap.ext fun s => map_one φ
  mul_hom := by
    ext n p
    exact ContinuousMap.ext fun s => map_mul φ _ _

end Group

section Action

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
variable (X : Type u) [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The action of the simplicial group of a topological group on the extended singular complex
of a space, on the simplices of a given dimension, is the pointwise action. -/
theorem extSing.smul_app (n : SimplexCategoryᵒᵖ) (g : C(ExtSimplex n.unop.len, G))
    (x : C(ExtSimplex n.unop.len, X)) :
    (ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop G)
        (X := ContinuousMap.yonedaPresheaf extSimplexTop X)).app n (g, x) = extSing.smulSimplex G X
        g x :=
  rfl

/-- The action of the simplicial group of a topological group on itself induced by left
multiplication is its multiplication. -/
theorem extSing.smul_eq_mul :
    ModObj.smul (M := ContinuousMap.yonedaPresheaf extSimplexTop G)
        (X := ContinuousMap.yonedaPresheaf extSimplexTop G) = MonObj.mul
        (X := ContinuousMap.yonedaPresheaf extSimplexTop G) :=
  rfl

variable {G X} {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]

/-- A continuous equivariant map induces a map of simplicial sets compatible with the actions
of the simplicial group. -/
theorem extSing.isModHom_map (f : C(X, Y)) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop G) (extSing.map f) where
  smul_hom := by
    ext n p
    exact ContinuousMap.ext fun s => hf _ _

end Action

end HigherCat
