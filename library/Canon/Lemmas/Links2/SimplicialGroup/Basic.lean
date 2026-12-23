import Canon.Lemmas.HigherCat.Equivariant

/-!
# Simplicial monoids and homomorphisms of simplicial groups

Compatibility of the product of simplices with simplicial operators, and of the inverse of a simplex
with homomorphisms.
-/

open CategoryTheory HigherCat

universe u

namespace Published2.SimplicialGroup

/-- Simplicial operators preserve the product of simplices. -/
theorem map_mulApp (G : SSet.{u}) [MonObj G] {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (a b : G.obj n) : G.map θ (mulApp G a b) = mulApp G (G.map θ a) (G.map θ b) :=
  (congrArg (fun f => f (a, b)) ((MonObj.mul (X := G)).naturality θ)).symm

variable {H G : SSet.{u}} [GrpObj H] [GrpObj G]

/-- The inverse of the inverse of a simplex is the simplex. -/
theorem invApp_invApp {n : SimplexCategoryᵒᵖ} (g : G.obj n) : invApp G (invApp G g) = g :=
  mulApp_right_cancel G ((invApp_mulApp G _).trans (mulApp_invApp G g).symm)

/-- Homomorphisms preserve the inverses of simplices. -/
theorem app_invApp (φ : H ⟶ G) [IsMonHom φ] {n : SimplexCategoryᵒᵖ} (h : H.obj n) :
    φ.app n (invApp H h) = invApp G (φ.app n h) := by
  refine mulApp_right_cancel G (c := φ.app n h) ?_
  rw [invApp_mulApp]
  have hm := congrArg (fun f => f.app n (invApp H h, h)) (IsMonHom.mul_hom (f := φ))
  have h1 := congrArg (fun f => f.app n PUnit.unit) (IsMonHom.one_hom (f := φ))
  exact hm.symm.trans ((congrArg (φ.app n) (invApp_mulApp H h)).trans h1)

end Published2.SimplicialGroup
