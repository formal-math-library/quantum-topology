import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.SegalInverse
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The tensor product of the underlying monoidal infinity-category

A tensor product of a symmetric monoidal infinity-category, moved to the underlying monoidal
infinity-category by the isomorphism of underlying infinity-categories, is a tensor product of the
latter: the cut functor sends the two cells and the long edge of `[2]` to `ρ¹`, `ρ²` and the fold.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsTensorProduct.isMonoidalProduct`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- **Tensor products of the underlying monoidal infinity-category.** -/
theorem SymmetricMonoidalInfinityCategory.IsTensorProduct.isMonoidalProduct
    {C : SymmetricMonoidalInfinityCategory.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT : C.IsTensorProduct T) :
    haveI := isIso_associativeUnderlying C.proj
    IsMonoidalProduct (associativeMonoidal C.proj)
      ((associativeUnderlying C.proj ⊗ₘ associativeUnderlying C.proj) ≫ T ≫
        inv (associativeUnderlying C.proj)) := by
  obtain ⟨A, G₂, hA, hG, hAG⟩ := hT
  have hq := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have hD := isDeltaMonoidal_associativeMonoidal C.proj
  have := hc.1
  have := hD.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := fun m => quasicategory_fibre C.proj (NFin.pt m)
  have := fun t => quasicategory_fibre (associativeMonoidal C.proj) t
  have := isIso_associativeUnderlying C.proj
  have sq := IsPullback.of_hasPullback C.proj (NDelta.cut.{u} 1)
  obtain ⟨F₀, F₁, D, G, h₀, h₁, hDa, hη, hε⟩ :=
    hD.exists_segal_inverse (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3)))
  have hv₂ : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋2⦌) = NFin.pt 2 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : (NDelta.cut.{u} 1).app _ (NDelta.corolla 1) = NFin.pt 1 := cut_corolla
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hv₂
  let e₁ := asIso (associativeUnderlying C.proj)
  have he₁ : e₁.hom ≫ (underlying C.proj).ι =
      (deltaUnderlying 1 (associativeMonoidal C.proj)).ι ≫ pullback.fst _ _ :=
    Subcomplex.lift_ι _ (range_fst_le_underlying C.proj)
  have k₀ := exists_isAssociatedFunctor_app_of_isPullback sq hc _ (NFin.rho 2 0)
    (by
      refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
      funext i
      fin_cases i <;> rfl)
    e₂ he₂ e₁ he₁ hv₂ hv₁ h₀
  have k₁ := exists_isAssociatedFunctor_app_of_isPullback sq hc _ (NFin.rho 2 1)
    (by
      refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
      funext i
      fin_cases i <;> rfl)
    e₂ he₂ e₁ he₁ hv₂ hv₁ h₁
  have kD := exists_isAssociatedFunctor_app_of_isPullback sq hc _ (NFin.fold 2)
    (by
      refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
      funext i
      fin_cases i <;> rfl)
    e₂ he₂ e₁ he₁ hv₂ hv₁ hDa
  refine ⟨hD, F₀, F₁, D, G, h₀, h₁, hDa, hη, hε, ?_⟩
  -- the three functors are those of the symmetric structure
  have i₀ := ((IsAssociatedFunctor.areNaturallyEquivalent hc rfl (hG 0) k₀).comp_left e₂.hom)
  have i₁ := ((IsAssociatedFunctor.areNaturallyEquivalent hc rfl (hG 1) k₁).comp_left e₂.hom)
  have iD := ((IsAssociatedFunctor.areNaturallyEquivalent hc rfl kD hA).comp_left e₂.hom)
  simp only [Iso.hom_inv_id_assoc] at i₀ i₁ iD
  have hlift : lift (F₀ ≫ e₁.hom) (F₁ ≫ e₁.hom) ≫ T =
      lift F₀ F₁ ≫ (e₁.hom ⊗ₘ e₁.hom) ≫ T := by
    rw [lift_map_assoc]
  have key : AreNaturallyEquivalent (D ≫ e₁.hom)
      (lift F₀ F₁ ≫ (e₁.hom ⊗ₘ e₁.hom) ≫ T) := by
    refine iD.trans ((hAG.comp_left e₂.hom).trans ?_)
    rw [← hlift, ← Category.assoc, comp_lift]
    exact (Operators.areNaturallyEquivalent_lift i₀ i₁).comp_right T
  have key' := (key.comp_left G).trans (by
    have := (hε.comp_right ((e₁.hom ⊗ₘ e₁.hom) ≫ T))
    rwa [Category.id_comp, Category.assoc] at this)
  have := key'.comp_right e₁.inv
  rwa [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at this

end InfinityCat
