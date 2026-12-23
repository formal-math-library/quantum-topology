/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.LanglandsSatake.Fibre.FamilySetting

/-!
# Products with a pointed affine variety, times a factor

The projection from the product of `V` with the spectrum of `K`, times `W`, is the base change of
`Spec K` to `V × W`, and a rational point of `K` gives it a section.  These are the data which the
monomorphism at a slice of a family of pairs asks for.

## Main results

* `LanglandsSatake.exists_pointedProduct_data`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison

namespace LanglandsSatake

variable {k : Type u} [Field k] {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K]

/-- **The data of a pointed product**, times a factor: a section and a cartesian square. -/
theorem exists_pointedProduct_data (ε : K →ₐ[k] k) (V W : SmoothVariety k) :
    ∃ (σ : prodVariety V W ⟶ prodVariety (prodVariety V (parameterVariety k K)) W)
      (q : (prodVariety (prodVariety V (parameterVariety k K)) W).obj.left ⟶
        Spec (CommRingCat.of K)),
      σ ≫ prodVarietyMap (prodVarietyFst V (parameterVariety k K)) W = 𝟙 _ ∧
        IsPullback (prodVarietyMap (prodVarietyFst V (parameterVariety k K)) W).hom.left q
          (prodVariety V W).obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  let S := parameterVariety k K
  let e : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.obj :=
    Over.homMk (Spec.map (CommRingCat.ofHom ε.toRingHom)) (by
      show Spec.map _ ≫ Spec.map _ = 𝟙 _
      rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ε.commutes c)))
  let σ₀ : V ⟶ prodVariety V S :=
    ObjectProperty.homMk (prod.lift (𝟙 _) (Over.mkIdTerminal.from V.obj ≫ e))
  refine ⟨prodVarietyMap σ₀ W, (prodVarietyFst (prodVariety V S) W ≫ prodVarietySnd V S).hom.left,
    ObjectProperty.hom_ext _ ?_, ?_⟩
  · show prod.map _ _ ≫ prod.map _ _ = 𝟙 _
    rw [prod.map_map, Category.comp_id]
    show prod.map (prod.lift (𝟙 _) _ ≫ prod.fst) _ = _
    rw [prod.lift_fst]
    exact prod.map_id_id
  · have h := (isPullback_prodVarietyFst (prodVariety V S) V W (prodVarietyFst V S)).flip.paste_vert
      (isPullback_prodVariety V S)
    have e₁ : toSchemeHom (prodVarietyFst V W) ≫ toSchemeHom (toPoint V) =
        (prodVariety V W).obj.hom := Over.w (prodVarietyFst V W).hom
    rw [e₁] at h
    exact h

end LanglandsSatake

end
