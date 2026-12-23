/-
The endofunctors of a product of bimodule categories form the Deligne product of those of the
factors.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DeligneCriterion
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DeligneSemisimple
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.EndCentral
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.HomProduct
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.Indecomposable
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.ProductFunctor
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.UnitScalar
import Canon.Lemmas.TensorCat.KongZheng.EndBimoduleClosed
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Generation

/-!
# The endofunctors of a product

Let `E` present `P` as the product `M ⊠ N` of two semisimple bimodule categories over multifusion
categories.

* `FurtherTheorems.CentreMonoidality.exists_isProductFunctor_end`: two bimodule endofunctors of `M` and
  `N` have a product.
* `FurtherTheorems.CentreMonoidality.exists_homEquiv_endProduct`: the transformations between such
  products are the tensors of transformations.
* `FurtherTheorems.CentreMonoidality.isDeligneProduct_endProduct`: when the multifusion categories are
  indecomposable, the endofunctors of `P` form the Deligne product of those of `M` and of `N`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory MonoidalCategory TensorCat SubThreeCat
  TensorProduct

universe w v

namespace FurtherTheorems.CentreMonoidality

variable {k : Type w} [Field k] [IsAlgClosed k]
  {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, v} k}
  {M : FinBimodCat k A₁ B₁} {N : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B}
  {P : FinBimodCat k A B} (E : FinBimodCat.ExternalProduct M N TA TB P)

/-- A presentation of a product of semisimple tensor categories is a completion by sums. -/
theorem isDeligneProduct_presentation [IsSemisimple A₁.carrier] [IsSemisimple A₂.carrier] :
    IsDeligneProduct k TA.functor :=
  isDeligneProduct_of_isDeligneTensorProduct TA.isDeligneTensorProduct

variable [IsSemisimple M.carrier] [IsSemisimple N.carrier]

/-- A presentation of a product of semisimple bimodule categories is a completion by sums. -/
theorem isDeligneProduct_externalProduct :
    IsDeligneProduct k (Functor.uncurry.obj E.functor) :=
  isDeligneProduct_of_isDeligneTensorProduct (by
    rw [Functor.curry_obj_uncurry_obj]
    exact E.isDeligneTensorProduct)

variable [IsSemisimple A₁.carrier] [IsSemisimple A₂.carrier] [IsSemisimple B₁.carrier]
  [IsSemisimple B₂.carrier]

/-- Two bimodule endofunctors have a product. -/
theorem exists_isProductFunctor_end (F : M ⟶ M) (G : N ⟶ N) :
    ∃ H : P ⟶ P, IsProductFunctor E E F G H := by
  have := IsLocallyFinite.hasFiniteBiproducts k A₁.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k A₂.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k B₁.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k B₂.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k M.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k N.carrier
  exact exists_isProductFunctor (isRexDense_of_isDeligneProduct isDeligneProduct_presentation)
    (isRexDense_of_isDeligneProduct isDeligneProduct_presentation) E
    (isRexDense_of_isDeligneProduct (isDeligneProduct_externalProduct E)) E F G

/-- Reading a transformation of bimodule functors as a morphism of the category of endofunctors. -/
def mopHom {A B : FinTensorCat.{w, v, v} k} (M : FinBimodCat k A B) (X Y : M.endCat) :
    ((FinBimodCat.endCat.toHom M).obj X ⟶ (FinBimodCat.endCat.toHom M).obj Y) ≃ₗ[k] (X ⟶ Y) where
  toFun := Quiver.Hom.mop
  invFun := Quiver.Hom.unmop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [CharZero k]

/-- The morphisms between products of endofunctors are tensors of morphisms. -/
theorem exists_homEquiv_endProduct (X X' : M.endCat) (Y Y' : N.endCat) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
        ((endProduct (exists_isProductFunctor_end E)).obj (X, Y) ⟶
          (endProduct (exists_isProductFunctor_end E)).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'),
        e (f ⊗ₜ[k] g) = (endProduct (exists_isProductFunctor_end E)).map (Prod.mkHom f g) := by
  let F := (FinBimodCat.endCat.toHom M).obj X
  let F' := (FinBimodCat.endCat.toHom M).obj X'
  let G := (FinBimodCat.endCat.toHom N).obj Y
  let G' := (FinBimodCat.endCat.toHom N).obj Y'
  have := M.isMultifusion_endCat
  have : Module.Finite k (X ⟶ X') := IsLocallyFinite.finite_hom (k := k) X X'
  have : Module.Finite k (F ⟶ F') := Module.Finite.equiv (mopHom M X X').symm
  have : ∀ n, Module.Finite k (G.toFunctor.obj n ⟶ G'.toFunctor.obj n) :=
    fun n => IsLocallyFinite.finite_hom _ _
  let e := LinearEquiv.ofBijective _ (bijective_productMapLinear
    (isDeligneProduct_externalProduct E)
    (isProductVia_endProd (exists_isProductFunctor_end E) F G)
    (isProductVia_endProd (exists_isProductFunctor_end E) F' G'))
  exact ⟨(TensorProduct.congr (mopHom M X X').symm (mopHom N Y Y').symm).trans
    (e.trans (mopHom P ((endProduct (exists_isProductFunctor_end E)).obj (X, Y))
      ((endProduct (exists_isProductFunctor_end E)).obj (X', Y')))), fun _ _ => rfl⟩

/-- **The endofunctors of a product.** For semisimple nonzero bimodule categories over
indecomposable multifusion categories, the bimodule endofunctors of `M ⊠ N` form the Deligne product
of those of `M` and of `N`. -/
theorem isDeligneProduct_endProduct (hA₁ : MonoidalCategory.IsIndecomposable A₁.carrier)
    (hA₂ : MonoidalCategory.IsIndecomposable A₂.carrier)
    (hB₁ : MonoidalCategory.IsIndecomposable B₁.carrier)
    (hB₂ : MonoidalCategory.IsIndecomposable B₂.carrier) (hM : ∃ m : M.carrier, ¬ IsZero m)
    (hN : ∃ n : N.carrier, ¬ IsZero n) :
    IsDeligneProduct k (endProduct (exists_isProductFunctor_end E)) := by
  have := A₁.isMultifusion_of_isSemisimple
  have := A₂.isMultifusion_of_isSemisimple
  have := B₁.isMultifusion_of_isSemisimple
  have := B₂.isMultifusion_of_isSemisimple
  have hTA : IsDeligneProduct k TA.functor := isDeligneProduct_presentation
  have hTB : IsDeligneProduct k TB.functor := isDeligneProduct_presentation
  have hE := isDeligneProduct_externalProduct E
  have hP : IsSemisimple P.carrier := (isLocallyFinite_and_isSemisimple hE).2
  have hA : IsSemisimple A.carrier := (isLocallyFinite_and_isSemisimple hTA).2
  have hB : IsSemisimple B.carrier := (isLocallyFinite_and_isSemisimple hTB).2
  have := A.isMultifusion_of_isSemisimple
  have := B.isMultifusion_of_isSemisimple
  have hMe := M.isMultifusion_endCat
  have hNe := N.isMultifusion_endCat
  have hPe := P.isMultifusion_endCat
  have : IsSemisimple M.endCat := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple N.endCat := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple P.endCat := IsMultifusion.toIsSemisimple (k := k)
  have := isFusion_center_of_isIndecomposable k hA₁
  have := isFusion_center_of_isIndecomposable k hA₂
  have := isFusion_center_of_isIndecomposable k hB₁
  have := isFusion_center_of_isIndecomposable k hB₂
  let _ := endProductMonoidal (exists_isProductFunctor_end E)
  refine isDeligneProduct_of_isImageRetract (exists_homEquiv_endProduct E) fun p => ?_
  let _ : RigidCategory M.endCat := IsMultitensor.rigidCategory k M.endCat
  let _ : RigidCategory N.endCat := IsMultitensor.rigidCategory k N.endCat
  let _ : RigidCategory P.endCat := IsMultitensor.rigidCategory k P.endCat
  refine forall_mem_of_forget_of_scalar k
    (S := IsImageRetract (endProduct (exists_isProductFunctor_end E)))
    (fun i r h hY => IsImageRetract.of_retract i r h hY)
    (fun hX hY => IsImageRetract.tensor hX hY) (fun Z => ?_)
    (by intro _ n V hV; exact IsImageRetract.biproduct V hV) IsImageRetract.tensorUnit
    (fun X hX => hX.exists_exactPairing) (fun e he => ?_) p
  · have := isFusion_center hTA hA₁ hA₂
    have := isFusion_center hTB hB₁ hB₂
    obtain ⟨m, hm⟩ := hM
    obtain ⟨n, hn⟩ := hN
    have hPc : IsDeligneProduct k P.endCentreFunctor := P.isDeligneProduct_endCentreFunctor
      (FurtherNotions.isIndecomposable_of_isFusion_drinfeldCenter k A.carrier)
      (FurtherNotions.isIndecomposable_of_isFusion_drinfeldCenter k B.carrier)
      ⟨(E.functor.obj m).obj n, fun h => hE.id_ne_zero (X := m) (Y := n)
        (fun h' => hm ((IsZero.iff_id_eq_zero m).2 h'))
        (fun h' => hn ((IsZero.iff_id_eq_zero n).2 h')) (h.eq_of_src _ _)⟩
    have := DrinfeldCenter.forget_additive (C := P.endCat)
    obtain ⟨l, a, z, π, ι, h⟩ := hPc.exists_sum_comp_eq_id Z
    refine IsImageRetract.of_sum _ (fun j => (DrinfeldCenter.forget _).map (π j))
      (fun j => (DrinfeldCenter.forget _).map (ι j)) ?_ fun j => ?_
    · simp only [← Functor.map_comp, ← Functor.map_sum, h]
      exact CategoryTheory.Functor.map_id _ _
    · obtain ⟨l₁, x₁, x₂, π₁, ι₁, h₁⟩ :=
        (isDeligneProduct_pairFunctor hTA hA₁ hA₂).exists_sum_comp_eq_id (a j)
      obtain ⟨l₂, y₁, y₂, π₂, ι₂, h₂⟩ :=
        (isDeligneProduct_pairFunctor hTB hB₁ hB₂).exists_sum_comp_eq_id (z j)
      refine IsImageRetract.of_sum (J := Fin l₁ × Fin l₂) _
        (fun c => (DrinfeldCenter.forget _).map
          (P.endCentreFunctor.map (Prod.mkHom (π₁ c.1) (π₂ c.2))))
        (fun c => (DrinfeldCenter.forget _).map
          (P.endCentreFunctor.map (Prod.mkHom (ι₁ c.1) (ι₂ c.2)))) ?_
        fun c => IsImageRetract.of_iso (centralPairIso E (exists_isProductFunctor_end E) hTA hTB
          (x₁ c.1) (x₂ c.1) (y₁ c.2) (y₂ c.2)).symm (IsImageRetract.obj _ _)
      have hs := map_sum_sum hPc.exists_homEquiv (fun c => π₁ c ≫ ι₁ c) (fun c => π₂ c ≫ ι₂ c)
      rw [h₁, h₂] at hs
      have hid : P.endCentreFunctor.map (Prod.mkHom (𝟙 (a j)) (𝟙 (z j))) = 𝟙 _ :=
        P.endCentreFunctor.map_id (a j, z j)
      rw [← CategoryTheory.Functor.map_id, ← hid, hs, Functor.map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Functor.map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Functor.map_comp]
      exact congrArg _ (P.endCentreFunctor.map_comp (Prod.mkHom (π₁ c) (π₂ d))
        (Prod.mkHom (ι₁ c) (ι₂ d))).symm
  · have := (M.isDeligneProduct_endCentreFunctor hA₁ hB₁ hM).isFusion
    have := (N.isDeligneProduct_endCentreFunctor hA₂ hB₂ hN).isFusion
    have : Module.Finite k (𝟙_ M.endCat ⟶ 𝟙_ M.endCat) := IsLocallyFinite.finite_hom (k := k) _ _
    have : Module.Finite k (𝟙_ N.endCat ⟶ 𝟙_ N.endCat) := IsLocallyFinite.finite_hom (k := k) _ _
    exact exists_eq_smul_of_commute (exists_homEquiv_endProduct E) (id_unit_ne_zero k M.endCat)
      (fun r hr => exists_eq_smul_of_isCentralUnitEnd hr)
      (fun r hr => exists_eq_smul_of_isCentralUnitEnd hr) e fun x y =>
        he _ (IsImageRetract.obj x y)

end FurtherTheorems.CentreMonoidality
