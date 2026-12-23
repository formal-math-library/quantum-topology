import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.Lemmas.BraidedDualizability.VectHComposite

/-!
# Products of tensor categories in the presentable setting

Let `P` be a Deligne–Kelly product of the underlying categories of two tensor categories `C` and
`D`, by a functor `box` on pairs.  The proofs give `P` a tensor product and `box` a monoidal
structure.  This is an official product `PrTensor.TensCat.Product` of the two tensor categories, and
every official product of them is monoidally equivalent to it, compatibly with the functors on
pairs.

## Main results

* `Published2.Links.TensorCatProduct.productEquiv`: products of the proofs are official products.
* `Published2.Links.TensorCatProduct.product`: the constructed product as an official one.
* `Published2.Links.TensorCatProduct.exists_monoidal_equivalence`: the product of the proofs is the
  official one, up to equivalence.
-/

open CategoryTheory BraidedDualizability Canon.Bridge.PrTensorCells

universe u

namespace Published2.Links.TensorCatProduct

variable {k : Type u} [Field k]

/-- The data that exhibit a tensor category as a product of two others in the proofs are the
official ones, with the same functor on pairs. -/
def productEquiv (C D E : Canon.TensorCat.{u, u, u + 1} k) :
    Canon.TensorCatProduct C D E ≃
      PrTensor.TensCat.Product (tensBack C) (tensBack D) (tensBack E) where
  toFun T := tensProductBack (C := tensBack C) (D := tensBack D) (E := tensBack E) T
  invFun := tensProduct
  left_inv _ := rfl
  right_inv _ := rfl

section Unique

variable {C D E E' : PrTensor.TensCat k}

/-- Two official products of the same tensor categories are monoidally equivalent, compatibly with
the functors on pairs. -/
theorem exists_monoidal_equivalence_of_products (T : PrTensor.TensCat.Product C D E)
    (T' : PrTensor.TensCat.Product C D E') :
    ∃ (e : E.carrier ≌ E'.carrier) (_ : e.functor.Monoidal)
      (i : T.functor ⋙ e.functor ≅ T'.functor),
      PrTensor.IsCocontinuousLinear k e.functor ∧ NatTrans.IsMonoidal i.hom := by
  have := E'.isPrTensor.locallyPresentable
  have hT := T.isDeligneKellyProduct
  have hT' := T'.isDeligneKellyProduct
  have := hT.isEquivalence E'.carrier
  let Φ := PrTensor.postcompBilinear k E'.carrier _ hT.isCocontinuousBilinear
  let G := Φ.objPreimage ⟨_, hT'.isCocontinuousBilinear⟩
  let j := (PrTensor.cocontinuousBilinear k _ _ _).ι.mapIso
    (Φ.objObjPreimageIso ⟨_, hT'.isCocontinuousBilinear⟩)
  have hG : G.obj.IsEquivalence := isEquivalence_of_deligneKellyProduct hT hT'
    (a := 𝟭 _) (PrTensor.isCocontinuousLinear_id k) (b := 𝟭 _) (PrTensor.isCocontinuousLinear_id k)
    G.property j
  let i : T.functor ⋙ G.obj ≅ T'.functor := Functor.fullyFaithfulCurry.preimageIso
    (NatIso.ofComponents (fun _ => NatIso.ofComponents fun _ => Iso.refl _) ≪≫ j)
  obtain ⟨m, hm⟩ := PrTensorLemmas.exists_monoidal_isMonoidal k T.functor T'.functor hT
    E.isPrTensor E'.isPrTensor G.property i
  exact ⟨G.obj.asEquivalence, m, i, G.property, hm⟩

end Unique

variable {C D : PrTensor.TensCat k} {P : Canon.PresentableLinearCategory.{u, u, u + 1} k}
  {box : (tens C).carrier × (tens D).carrier ⥤ P.carrier}
  (h : Canon.IsDeligneKellyProduct k (Functor.curry.obj box))

/-- The tensor category that the proofs construct on a Deligne–Kelly product of the underlying
categories of two tensor categories, as an official tensor category. -/
noncomputable def target : PrTensor.TensCat k :=
  tensBack h.tensorCat

/-- The product of two tensor categories that the proofs construct, as an official product. -/
noncomputable def product : PrTensor.TensCat.Product C D (target h) :=
  productEquiv (tens C) (tens D) h.tensorCat h.tensorCatProduct

/-- The functor on pairs of this product is the given one. -/
theorem functor_product : (product h).functor = box :=
  rfl

/-- **Products of tensor categories.** Every official product of two tensor categories is monoidally
equivalent to the product that the proofs construct, by an equivalence that is compatible with the
functors on pairs and their monoidal structures. -/
theorem exists_monoidal_equivalence {E : PrTensor.TensCat k} (T : PrTensor.TensCat.Product C D E) :
    ∃ (e : (target h).carrier ≌ E.carrier) (_ : e.functor.Monoidal)
      (i : (product h).functor ⋙ e.functor ≅ T.functor),
      PrTensor.IsCocontinuousLinear k e.functor ∧ NatTrans.IsMonoidal i.hom :=
  exists_monoidal_equivalence_of_products (product h) T

end Published2.Links.TensorCatProduct
