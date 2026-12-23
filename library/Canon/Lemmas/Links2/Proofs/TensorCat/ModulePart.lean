/-
The homogeneous parts of the modules of a de-equivariantization.
-/
import Canon.Lemmas.Links2.Proofs.TensorCat.HomogeneousPart
import Canon.Lemmas.TensorCat.Gauging.DeEquivImage

/-!
# The homogeneous parts of the modules of a de-equivariantization

In the proofs the idempotents of a splitting of `A ⊗ A` cut every module over the algebra `A` of the
functions on a group into parts of the different degrees.  They are the projections of the official
grading of the category of modules: the idempotent of degree `g` is the projection onto the official
homogeneous part of degree `g`, followed by the inclusion.

## Main results

* `Published2.Links.TensorCat.moduleProj_eq_proj`: the idempotents, for the modules of a central
  functor.
* `Published2.Links.TensorCat.moduleProj_eq_part`: the homogeneous parts in a
  de-equivariantization.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorCat TensorCat.Gauging Published2.Grading

namespace Published2.Links.TensorCat

universe v₁ u₁ u

variable {k : Type u} [Field k] {G : Type u} [Group G] [Fintype G] [DecidableEq G] {D : Type u₁}
  [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] [Preadditive D] [MonoidalPreadditive D]

/-- **The idempotents of the degrees.** Let the modules over the algebra of a central functor be
graded such that a module has degree `g` when it is twisted by the translation by `g⁻¹`. Then the
idempotents of the proofs are the projections of this grading, for every degree and module. -/
theorem moduleProj_eq_proj {T : CentralFunctor (Rep.FinDim k G) D}
    (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X) [IsCommMonObj T.regularAlgebra.X]
    (hA : Pivotal.monodromy T.regularAlgebra.X T.regularAlgebra.X =
      𝟙 (T.regularAlgebra.X ⊗ T.regularAlgebra.X))
    (S : GaloisSplitting (translationEnd T)) [MonoidalCategory (Mod D T.regularAlgebra.X)]
    (γ : TensorCat.Grading G (Mod D T.regularAlgebra.X))
    (hγ : ∀ g M, γ.component g M ↔ IsTwisted (translationEnd T g) (T.regularRightAction M))
    (g : G) (M : Mod D T.regularAlgebra.X) : moduleProj hβ hA S M g = γ.proj g M := by
  have h : ∀ (b : G) (Z : Mod D T.regularAlgebra.X) (f : Z ⟶ M), γ.component b Z →
      f ≫ moduleProj hβ hA S M g = if b = g then f else 0 := fun b Z f hZ => by
    have h1 := (isTwisted_iff_moduleProj hβ hA S Z b).1 ((hγ b Z).1 hZ)
    rw [← moduleProj_naturality, ← Category.id_comp (moduleProj hβ hA S Z g), ← h1,
      moduleProj_comp, h1]
    split_ifs
    · exact Category.id_comp f
    · exact zero_comp
  exact (γ.existsUnique_proj g M).unique
    ⟨fun Z f hZ => (h g Z f hZ).trans (if_pos rfl),
      fun b Z f hb hZ => (h b Z f hZ).trans (if_neg hb)⟩
    (γ.existsUnique_proj g M).choose_spec.1

/-- **Homogeneous parts in a de-equivariantization.** Let the modules over the algebra of functions
on `G`, in the de-equivariantization along a braided functor `ι`, be graded by their degrees: a
module has degree `g` when it is twisted by the translation by `g⁻¹`. The idempotent of degree `g`
of the proofs on a module is the projection onto its official homogeneous part of degree `g`,
followed by the inclusion. -/
theorem moduleProj_eq_part (ι : Rep.FinDim k G ⥤ D) [ι.Braided]
    [IsCommMonObj (centralFunctorOfBraided ι).regularAlgebra.X] (S : GaloisSplitting (translationEnd
      (centralFunctorOfBraided ι)))
    [MonoidalCategory (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)]
    [HasKernels (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)]
    (γ : TensorCat.Grading G (Mod D (centralFunctorOfBraided ι).regularAlgebra.X))
    (hγ : ∀ g M, γ.component g M ↔ IsTwisted (translationEnd (centralFunctorOfBraided ι) g)
      ((centralFunctorOfBraided ι).regularRightAction M)) (g : G)
    (M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X) :
    moduleProj (centralFunctorOfBraided_regularBraiding ι)
      (monodromy_regularAlgebra _ (centralFunctorOfBraided_braided ι)) S M g =
        part.π γ g M ≫ part.ι γ g M :=
  (moduleProj_eq_proj _ _ S γ hγ g M).trans (part_π_ι γ g M).symm

end Published2.Links.TensorCat
