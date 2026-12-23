/-
Existence of the Deligne–Kelly product of two tensor categories and of two braided ones.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.FurtherNotions.KellyProduct.Absolute
import Canon.Lemmas.FurtherNotions.KellyProduct.DenseBraiding
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp

/-!
# The product of two tensor categories

Two tensor categories in the presentable setting have a Deligne–Kelly product, with the
componentwise tensor product (`FurtherNotions.KellyProduct.exists_tensProduct`), and so have two braided
ones, with the componentwise braiding (`FurtherNotions.KellyProduct.exists_brProduct`).
-/

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability.TensDual

namespace FurtherNotions.KellyProduct

attribute [local instance] BraidedDualizability.ProductExtension.pairBraiding

variable {k : Type u} [Field k]

/-- A Deligne–Kelly product of two tensor categories carries their componentwise tensor product. -/
theorem nonempty_denseTensor (C D : TensCat k) {P : Type (u + 1)} [Category.{u} P] [Preadditive P]
    [Linear k P] {T : C.carrier ⥤ D.carrier ⥤ P} (hT : IsDeligneKellyProduct k T) :
    Nonempty (DenseTensor k (Functor.uncurry.obj T)) := by
  have := hT.isLocallyPresentable
  have h {F : C.carrier ⥤ C.carrier} {G : D.carrier ⥤ D.carrier} (hF : IsCocontinuousLinear k F)
      (hG : IsCocontinuousLinear k G) :
      IsCocontinuousBilinear k (Functor.curry.obj (F.prod G ⋙ Functor.uncurry.obj T)) := by
    refine IsCocontinuousBilinear.of_iso ?_ (hT.isCocontinuousBilinear.precomp hF hG)
    exact NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => Iso.refl _
  obtain ⟨hC₁, hC₂⟩ := C.isPrTensor.isCocontinuousBilinear_curriedTensor
  obtain ⟨hD₁, hD₂⟩ := D.isPrTensor.isCocontinuousBilinear_curriedTensor
  obtain ⟨R, hR, ⟨e⟩⟩ := exists_bifunctor_iso hT hT
    (curriedTensor _ ⋙ (Functor.whiskeringRight _ _ P).obj (Functor.uncurry.obj T))
    (fun x => h (hC₁ x.1) (hD₁ x.2)) (fun x => h (hC₂ x.1) (hD₂ x.2))
  exact ⟨⟨R, hR, fun X Y => (e.app X).app Y,
    fun f Y => congrArg (fun t => t.app Y) (e.hom.naturality f),
    fun X _ _ g => (e.hom.app X).naturality g⟩⟩

/-- Two tensor categories in the presentable setting have a Deligne–Kelly product. -/
theorem exists_tensProduct (C D : TensCat k) :
    ∃ E : TensCat k, Nonempty (TensCat.Product C D E) := by
  have := C.isPrTensor.locallyPresentable
  have := D.isPrTensor.locallyPresentable
  obtain ⟨P, _, _, _, T, hT⟩ := exists_isDeligneKellyProduct k C.carrier D.carrier
  have := hT.isLocallyPresentable
  obtain ⟨R⟩ := nonempty_denseTensor C D hT
  have hU := isCocontDense_product hT
  exact ⟨{ carrier := P
           monoidal := R.monoidalCategory hU
           isPrTensor := R.isPrTensor hU },
    ⟨{ functor := Functor.uncurry.obj T
       monoidal := R.monoidal hU
       isDeligneKellyProduct := hT.of_iso (Functor.currying.unitIso.app T) }⟩⟩

/-- Two braided tensor categories in the presentable setting have a Deligne–Kelly product. -/
theorem exists_brProduct (A B : BrTensCat k) :
    ∃ P : BrTensCat k, Nonempty (BrTensCat.Product A B P) := by
  have := A.isPrTensor.locallyPresentable
  have := B.isPrTensor.locallyPresentable
  obtain ⟨P, _, _, _, T, hT⟩ := exists_isDeligneKellyProduct k A.carrier B.carrier
  have := hT.isLocallyPresentable
  obtain ⟨R⟩ := nonempty_denseTensor A.toTensCat B.toTensCat hT
  have hU := isCocontDense_product hT
  let _ : BraidedCategory (A.toTensCat.carrier × B.toTensCat.carrier) :=
    inferInstanceAs (BraidedCategory (A.carrier × B.carrier))
  exact ⟨{ carrier := P
           monoidal := R.monoidalCategory hU
           braided := R.braidedCategory hU
           isPrTensor := R.isPrTensor hU },
    ⟨{ functor := Functor.uncurry.obj T
       monoidal := R.monoidal hU
       isProdBraided := fun X X' Y Y' =>
         (R.symmetry_comp_iso _ (R.braiding_app hU) (X, Y) (X', Y')).symm
       isDeligneKellyProduct := hT.of_iso (Functor.currying.unitIso.app T) }⟩⟩

end FurtherNotions.KellyProduct
