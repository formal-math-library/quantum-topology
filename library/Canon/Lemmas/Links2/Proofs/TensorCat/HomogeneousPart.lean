/-
The part of degree one of an object of a graded category, in the proofs and in the library.
-/
import Canon.Lemmas.TensorCat.GradingOnePart
import Canon.Published2.Grading.Part

/-!
# The part of degree one with its inclusion and projection

In the proofs the part of degree `1` of an object of a graded monoidal category is a chosen image
of the projection onto this part. It is isomorphic to the official homogeneous part of degree `1`,
and the isomorphism respects the inclusions and the projections.

## Main statements

* `Published2.Links.TensorCat.onePartIso`: the isomorphism.
* `Published2.Links.TensorCat.onePartIso_hom_ι`: the inclusions.
* `Published2.Links.TensorCat.onePartπ_onePartIso_hom`: the projections.
-/

noncomputable section

namespace Published2.Links.TensorCat

open CategoryTheory Limits Published2.Grading

universe w v u

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasKernels C] (γ : TensorCat.Grading G C)

/-- The projection onto a homogeneous part, followed by the inclusion, is the idempotent of the
grading. -/
@[reassoc]
theorem part_π_ι (g : G) (X : C) : part.π γ g X ≫ part.ι γ g X = γ.proj g X :=
  kernel.lift_ι _ _ _

/-- The inclusion of a homogeneous part, followed by the projection, is the identity. -/
theorem part_ι_π (g : G) (X : C) : part.ι γ g X ≫ part.π γ g X = 𝟙 (part γ g X) := by
  have h := kernel.condition (𝟙 X - γ.proj g X)
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
  refine (cancel_mono (kernel.ι (𝟙 X - γ.proj g X))).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg (part.ι γ g X ≫ ·) (part_π_ι γ g X)).trans
    (h.symm.trans (Category.id_comp _).symm))

variable [IsIdempotentComplete C] (X : C)

/-- The part of degree `1` of the proofs is the official homogeneous part of degree `1`. -/
def onePartIso : γ.onePart X ≅ part γ 1 X where
  hom := γ.onePartι X ≫ part.π γ 1 X
  inv := part.ι γ 1 X ≫ γ.onePartπ X
  hom_inv_id := by
    rw [Category.assoc, part_π_ι_assoc, γ.proj_onePartπ, γ.onePartι_π]
  inv_hom_id := by
    rw [Category.assoc, γ.onePartπ_ι_assoc, ← part_π_ι, Category.assoc, part_ι_π,
      Category.comp_id, part_ι_π]

/-- The isomorphism respects the inclusions. -/
theorem onePartIso_hom_ι : (onePartIso γ X).hom ≫ part.ι γ 1 X = γ.onePartι X := by
  rw [onePartIso, Category.assoc, part_π_ι, γ.onePartι_proj]

/-- The isomorphism respects the projections. -/
theorem onePartπ_onePartIso_hom : γ.onePartπ X ≫ (onePartIso γ X).hom = part.π γ 1 X := by
  rw [onePartIso, γ.onePartπ_ι_assoc, ← part_π_ι, Category.assoc, part_ι_π, Category.comp_id]

end Published2.Links.TensorCat
