import Canon.Bridge.Proofs.FactorizationHomology.Products.Existence
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.PrTensor.DeligneKellyGenerators

/-!
# Universal functors of two variables

The proofs about factorization homology test a functor along chosen functors out of locally
presentable linear categories: it has to be cocontinuous and linear after each of them. They call a
functor universal when composition with it identifies the tested functors on its target with those
on its source. For a product of two locally presentable linear categories, tested along its axes,
these are the functors cocontinuous and linear in each variable. So the universal functors of two
variables are the official Deligne–Kelly products.

## Main statements

* `Published2.Links.FactorizationHomology.isUniversal_uncurry_iff`: universal functors of two
  variables are Deligne–Kelly products.
-/

open CategoryTheory FactorizationHomology.Bridge

universe u

namespace Published2.Links.FactorizationHomology

variable {k : Type u} [Field k] {M N P : Pr.{u, u, u + 1} k} {T : M.carrier ⥤ N.carrier ⥤ P.carrier}

/-- A functor of two variables between locally presentable linear categories is universal, for the
tests along the axes, exactly when it is a Deligne–Kelly product. -/
theorem isUniversal_uncurry_iff :
    IsUniversal (prodTests (idTests M) (idTests N)) (idTests P) (Functor.uncurry.obj T) ↔
      PrTensor.IsDeligneKellyProduct k T := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hT : PrTensor.IsCocontinuousBilinear k T := by
      have := isTested_pair_iff.1 (h.tested (G := 𝟭 P.carrier) (isTested_id_iff.2
        ⟨inferInstance, inferInstance, inferInstance⟩))
      exact (BraidedDualizability.isCocontinuousBilinear_iff.2 this).of_iso
        (Functor.currying.unitIso.app T).symm
    refine ⟨inferInstance, hT, fun L _ _ _ _ => ?_⟩
    let W := ObjectProperty.ι (PrTensor.cocontinuousLinear k P.carrier L) ⋙
      (Functor.whiskeringLeft _ _ L).obj (Functor.uncurry.obj T)
    let e : PrTensor.postcompBilinear k L T hT ⋙ ObjectProperty.ι _ ⋙ Functor.uncurry ≅ W :=
      NatIso.ofComponents (fun G => NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans ((G.obj.map_comp _ _).symm.trans (Category.id_comp _).symm))
        fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    have hG (G : (PrTensor.cocontinuousLinear k P.carrier L).FullSubcategory) :
        IsTested (D := ⟨L⟩) (idTests P) G.obj :=
      isTested_id_iff.2 (BraidedDualizability.isCocontinuousLinear_iff.1 G.property)
    have : W.Faithful :=
      ⟨fun {G G'} _ _ w => ObjectProperty.hom_ext _ ((h.bijective (hG G) (hG G')).1 w)⟩
    have : W.Full := ⟨fun {G G'} θ =>
      ((h.bijective (hG G) (hG G')).2 θ).imp' ObjectProperty.homMk fun _ => id⟩
    have := Functor.Faithful.of_comp_iso e
    have := Functor.Full.of_comp_faithful_iso e
    have : (PrTensor.postcompBilinear k L T hT).EssSurj := ⟨fun K => by
      obtain ⟨G, hG, ⟨f⟩⟩ := h.exists_factor (D := ⟨L⟩) (F := Functor.uncurry.obj K.obj)
        (isTested_pair_iff.2 (BraidedDualizability.isCocontinuousBilinear_iff.1
          (K.property.of_iso (Functor.currying.unitIso.app K.obj))))
      let G' : (PrTensor.cocontinuousLinear k P.carrier L).FullSubcategory :=
        ⟨G, BraidedDualizability.isCocontinuousLinear_iff.2 (isTested_id_iff.1 hG)⟩
      exact ⟨G', ⟨ObjectProperty.isoMk _
        (Functor.fullyFaithfulUncurry.preimageIso (e.app G' ≪≫ f))⟩⟩⟩
    exact { }
  · have h' := BraidedDualizability.isDeligneKellyProduct_iff.1 h
    exact isUniversal_uncurry h'.isCocontinuousBilinear fun D =>
      BraidedDualizability.isEquivalence_postcomp h' D.carrier

end Published2.Links.FactorizationHomology
