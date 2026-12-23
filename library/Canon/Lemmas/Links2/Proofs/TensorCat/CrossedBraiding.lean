import Canon.Lemmas.TensorCat.Gauging.DeEquivImage

/-!
# The crossed braiding of a de-equivariantization

Let `A` be the algebra of functions on a finite group `G` in a braided category `D`, for a braided
functor `ι` from the representations of `G`. In the proofs the crossed braiding
`M ⊗_A N ≅ T_g N ⊗_A M` of an `A`-module `M` of degree `g` with an `A`-module `N` is chosen. It is
the only map that the braiding of `D` induces in the official sense, and for other tensor products
over `A` it corresponds to this map. A module has degree `g` when it is twisted by the translation
by `g⁻¹`.

## Main results

* `Published2.Links.TensorCat.isInducedBraiding_iff_eq`: the official tensor product over `A`.
* `Published2.Links.TensorCat.exists_isInducedBraiding_iff`: other tensor products over `A`.
-/

open CategoryTheory MonoidalCategory BraidedCategory TensorCat TensorCat.Gauging

namespace Published2.Links.TensorCat

universe v w u

variable {k : Type v} [Field k] {G : Type v} [Group G] [Finite G] {D : Type u} [Category.{w} D]
  [MonoidalCategory D] [BraidedCategory D] [IsIdempotentComplete D] (ι : Rep.FinDim k G ⥤ D)
  [ι.Braided]

/-- The projection from the tensor product of `D` to the official tensor product over `A`. -/
noncomputable def deEquivProjection (M N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X) :
    M.X ⊗ N.X ⟶ ((centralFunctorOfBraided ι).tensorCategory.tensorObj M N).X :=
  letI := (centralFunctorOfBraided ι).tensorCategory
  letI := (centralFunctorOfBraided ι).tensorProjection
  proj (centralFunctorOfBraided ι) M N

/-- A map from `M ⊗_A N` to `T_g N ⊗_A M` is induced by the braiding of `D` when it lies over it
along the projections. -/
def IsInducedBraiding (g : G) (M N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X)
    (c : letI := (centralFunctorOfBraided ι).tensorCategory
      M ⊗ N ⟶ ((centralFunctorOfBraided ι).translationFunctor g).obj N ⊗ M) : Prop :=
  deEquivProjection ι M N ≫ c.hom =
    (β_ M.X N.X).hom ≫ deEquivProjection ι
      (((centralFunctorOfBraided ι).translationFunctor g).obj N) M

/-- A map from `M ⊗_A N` to `T_g N ⊗_A M`, for `M` of degree `g`, is induced by the braiding of `D`
in the official sense exactly when it is the crossed braiding of the proofs. -/
theorem isInducedBraiding_iff_eq {g : G} {M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    (hM : IsTwisted (translationEnd (centralFunctorOfBraided ι) g)
      ((centralFunctorOfBraided ι).regularRightAction M))
    {N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X}
    {c : letI := (centralFunctorOfBraided ι).tensorCategory
      M ⊗ N ⟶ ((centralFunctorOfBraided ι).translationFunctor g).obj N ⊗ M} :
    letI := (centralFunctorOfBraided ι).tensorCategory
    letI := (centralFunctorOfBraided ι).tensorProjection
    IsInducedBraiding ι g M N c ↔
      c = (crossedBraiding (centralFunctorOfBraided_regularBraiding ι)
        (centralFunctorOfBraided ι).tensorCategory_spec.1 hM N).hom := by
  let := (centralFunctorOfBraided ι).tensorCategory
  let := (centralFunctorOfBraided ι).tensorProjection
  have h := proj_crossedBraiding (centralFunctorOfBraided_regularBraiding ι)
    (centralFunctorOfBraided ι).tensorCategory_spec.1 hM N
  refine ⟨fun hc ↦ Mod.hom_ext _ _ ?_, ?_⟩
  · exact proj_hom_ext (centralFunctorOfBraided ι).tensorCategory_spec.1 M N (hc.trans h.symm)
  · rintro rfl
    exact h

/-- Let the `A`-modules carry any tensor product over `A`. It is isomorphic to the official one over
the projections from the tensor product of `D`, and a map is induced by the braiding of `D` in the
official sense exactly when the crossed braiding of the proofs corresponds to it. -/
theorem exists_isInducedBraiding_iff
    [m : MonoidalCategory (Mod D (centralFunctorOfBraided ι).regularAlgebra.X)]
    [L : (Mod.forget (D := D) (centralFunctorOfBraided ι).regularAlgebra.X).LaxMonoidal]
    (h : (centralFunctorOfBraided ι).IsRelativeTensor m L) :
    ∃ e : ∀ M N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X,
        (M ⊗ N).X ≅ ((centralFunctorOfBraided ι).tensorCategory.tensorObj M N).X,
      (∀ M N, proj (centralFunctorOfBraided ι) M N ≫ (e M N).hom = deEquivProjection ι M N) ∧
      ∀ (g : G) (M : Mod D (centralFunctorOfBraided ι).regularAlgebra.X)
        (hM : IsTwisted (translationEnd (centralFunctorOfBraided ι) g)
          ((centralFunctorOfBraided ι).regularRightAction M))
        (N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X)
        (c : letI := (centralFunctorOfBraided ι).tensorCategory
          M ⊗ N ⟶ ((centralFunctorOfBraided ι).translationFunctor g).obj N ⊗ M),
        IsInducedBraiding ι g M N c ↔
          (crossedBraiding (centralFunctorOfBraided_regularBraiding ι) h hM N).hom.hom ≫
              (e _ M).hom =
            (e M N).hom ≫ c.hom := by
  have hβ := centralFunctorOfBraided_regularBraiding ι
  have h₀ := (centralFunctorOfBraided ι).tensorCategory_spec.1
  have he (M N : Mod D (centralFunctorOfBraided ι).regularAlgebra.X) :
      ∃ e : (M ⊗ N).X ≅ ((centralFunctorOfBraided ι).tensorCategory.tensorObj M N).X,
        proj (centralFunctorOfBraided ι) M N ≫ e.hom = deEquivProjection ι M N := by
    obtain ⟨e, he⟩ := exists_proj_desc hβ h M N <| by
      let := (centralFunctorOfBraided ι).tensorCategory
      let := (centralFunctorOfBraided ι).tensorProjection
      exact isBalanced_proj hβ h₀ M N
    obtain ⟨f, hf⟩ : ∃ f, deEquivProjection ι M N ≫ f = proj (centralFunctorOfBraided ι) M N := by
      have hb := isBalanced_proj hβ h M N
      let := (centralFunctorOfBraided ι).tensorCategory
      let := (centralFunctorOfBraided ι).tensorProjection
      exact exists_proj_desc hβ h₀ M N hb
    refine ⟨⟨e, f, ?_, ?_⟩, he⟩
    · exact proj_hom_ext h M N (((reassoc_of% he) f).trans (hf.trans (Category.comp_id _).symm))
    · let := (centralFunctorOfBraided ι).tensorCategory
      let := (centralFunctorOfBraided ι).tensorProjection
      exact proj_hom_ext h₀ M N (((reassoc_of% hf) e).trans (he.trans (Category.comp_id _).symm))
  choose e he using he
  refine ⟨e, he, fun g M hM N c ↦ ?_⟩
  have h₁ : proj (centralFunctorOfBraided ι) M N ≫
      (crossedBraiding hβ h hM N).hom.hom ≫ (e _ M).hom =
        (β_ M.X N.X).hom ≫ deEquivProjection ι
          (((centralFunctorOfBraided ι).translationFunctor g).obj N) M := by
    rw [reassoc_of% proj_crossedBraiding]
    exact congrArg _ (he _ M)
  have h₂ : proj (centralFunctorOfBraided ι) M N ≫ (e M N).hom ≫ c.hom =
      deEquivProjection ι M N ≫ c.hom := (reassoc_of% (he M N)) c.hom
  exact ⟨fun hc ↦ proj_hom_ext h M N (h₁.trans (hc.symm.trans h₂.symm)),
    fun hc ↦ h₂.symm.trans ((congrArg _ hc.symm).trans h₁)⟩

end Published2.Links.TensorCat
