/-
The inclusions of the factors in a product of group functors.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-!
# The factors of a product of group functors

The product `G₁ ⊗ G₂` of two group functors over `k` sends a `k`-algebra `R` to the group
`G₁(R) × G₂(R)`.

* `Published2.GroupFunctor.inl G₁ G₂`, `Published2.GroupFunctor.inr G₁ G₂`: the inclusions
  `g ↦ (g, 1)` and `h ↦ (1, h)` of the factors.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace Published2.GroupFunctor

variable {k : Type u} [CommRing k] (G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- The inclusion `g ↦ (g, 1)` of the first factor in a product of group functors. -/
def inl : G₁ ⟶ G₁ ⊗ G₂ where
  app R := GrpCat.ofHom (MonoidHom.inl (G₁.obj R) (G₂.obj R))
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ => Prod.ext rfl
    (map_one (G₂.map φ).hom).symm)

/-- The inclusion `h ↦ (1, h)` of the second factor in a product of group functors. -/
def inr : G₂ ⟶ G₁ ⊗ G₂ where
  app R := GrpCat.ofHom (MonoidHom.inr (G₁.obj R) (G₂.obj R))
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ => Prod.ext
    (map_one (G₁.map φ).hom).symm rfl)

theorem inl_fst : inl G₁ G₂ ≫ fst G₁ G₂ = 𝟙 G₁ := rfl

theorem inr_snd : inr G₁ G₂ ≫ snd G₁ G₂ = 𝟙 G₂ := rfl

/-- Every point of a product is the product of a point of each factor. -/
theorem inl_mul_inr (R : CommAlgCat.{u} k) (g : (G₁ ⊗ G₂).obj R) :
    ((inl G₁ G₂).app R).hom g.1 * ((inr G₁ G₂).app R).hom g.2 = g :=
  Prod.ext (mul_one _) (one_mul _)

/-- The points of the two factors commute. -/
theorem commute_inl_inr (R : CommAlgCat.{u} k) (g : G₁.obj R) (h : G₂.obj R) :
    Commute (((inl G₁ G₂).app R).hom g) (((inr G₁ G₂).app R).hom h) :=
  Prod.ext ((mul_one _).trans (one_mul _).symm) ((one_mul _).trans (mul_one _).symm)

end Published2.GroupFunctor
