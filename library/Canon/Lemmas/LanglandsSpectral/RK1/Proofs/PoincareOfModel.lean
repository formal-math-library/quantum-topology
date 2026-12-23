import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.DegreeWeightBundle
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.GeneratorMultiplicative
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.MultiplicativeBundle

/-!
# A Poincaré bundle from bundles on the models

Let the local systems of rank one be the product of two models and `pt/𝔾ₘ`, the universal bundle
being the product of those of the factors.  Multiplicative bundles on the products of the models
with `Pic_dR` that restrict to the bundles of the models along the Abel–Jacobi map give, with the
bundle of the degree, a Poincaré bundle.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.exists_hasPoincareLaws_of_product`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsStatement.RankOne

noncomputable section

namespace LanglandsSpectral

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- Homotopic maps have products with a third that pull classes back to the same classes. -/
theorem pullbackClass_prodMap_eq {T U Y : Prestack k} {f g : T ⟶ U}
    (h : AreNaturallyEquivalentOver U.obj.hom f.hom.left g.hom.left) :
    pullbackClass (prod.map f (𝟙 Y)) = pullbackClass (prod.map g (𝟙 Y)) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  refine pullbackClass_eq_of_areNaturallyEquivalentOver
    (InfinityCat.areNaturallyEquivalentOver_pairs U.property Y.property ?_ ?_)
  · refine (congrArg₂ (AreNaturallyEquivalentOver U.obj.hom) ?_ ?_).mp
      (CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points (prod.fst T Y)) h) <;>
    exact (pullback.lift_fst _ _ _).symm
  · refine (congrArg₂ (AreNaturallyEquivalentOver Y.obj.hom) ?_ ?_).mp
      (CatTransfer.areNaturallyEquivalentOver_rfl (Hom.points (prod.snd T Y ≫ 𝟙 Y))) <;>
    exact (pullback.lift_snd _ _ _).symm

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Z J O : Prestack k} {L : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- **A Poincaré bundle from the two models**: multiplicative bundles on their products with
`Pic_dR` restricting along the Abel–Jacobi map to their universal bundles give a Poincaré
bundle. -/
theorem exists_hasPoincareLaws_of_product (hL : IsLineBundle Z L) (ha : HasPointValues a)
    (hm : HasTensorValues m) (uJ : J ⟶ localSystems X Z) (uO : O ⟶ localSystems X Z)
    (Ψ : prod (prod J O) Z ⟶ localSystems X Z)
    (hΨ : IsEquivalenceOver (prod (prod J O) Z).obj.hom (localSystems X Z).obj.hom Ψ.hom.left)
    (hU : pullbackClass (prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) =
      pullbackClass (prod.map (prod.fst (prod J O) Z ≫ prod.fst J O ≫ uJ) (𝟙 (schemeDeRham X)))
          (sheafClass (universalBundle L)) *
        pullbackClass (prod.map (prod.fst (prod J O) Z ≫ prod.snd J O ≫ uO) (𝟙 (schemeDeRham X)))
          (sheafClass (universalBundle L)) *
        pullbackClass (prod.fst (prod (prod J O) Z) (schemeDeRham X) ≫ prod.snd (prod J O) Z)
          (sheafClass L))
    (hJ : ∃ T, IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
      pullbackClass (Y := prod J (schemeDeRham X))
          (prod.map (𝟙 J) (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass T) =
        pullbackClass (prod.map uJ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)))
    (hO : ∃ T, IsLineBundle _ T ∧ IsMultiplicativeBundle m T ∧
      pullbackClass (Y := prod O (schemeDeRham X))
          (prod.map (𝟙 O) (ClassicalPrestack.deRhamMap a : schemeDeRham X ⟶ _)) (sheafClass T) =
        pullbackClass (prod.map uO (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L))) :
    ∃ P, HasPoincareLaws L a m P := by
  let S := prod (prod J O) Z
  let α : schemeDeRham X ⟶ (picardPrestack X).deRham := ClassicalPrestack.deRhamMap a
  obtain ⟨T₁, hT₁, hT₁m, hT₁a⟩ := hJ
  obtain ⟨T₂, hT₂, hT₂m, hT₂a⟩ := hO
  let f₁ : S ⟶ J := prod.fst (prod J O) Z ≫ prod.fst J O
  let f₂ : S ⟶ O := prod.fst (prod J O) Z ≫ prod.snd J O
  obtain ⟨D, hD, hDm, hDa⟩ := exists_degreeWeightBundle (S := S) hm
    (hL.pullback (prod.snd (prod J O) Z))
  let P₁ := (underlyingPullback (prod.map f₁ (𝟙 (picardPrestack X).deRham))).app (op ⦋0⦌) T₁
  let P₂ := (underlyingPullback (prod.map f₂ (𝟙 (picardPrestack X).deRham))).app (op ⦋0⦌) T₂
  obtain ⟨Q, hQ⟩ := exists_sheafClass_eq (sheafClass P₁ * sheafClass P₂)
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 hQ
  have hQl := (hT₁.pullback _).of_iso_tensor _ (hT₂.pullback _) i
  have hQm := (hT₁m.pullback f₁).of_iso_tensor (hT₂m.pullback f₂) _ i
  obtain ⟨R, hR⟩ := exists_sheafClass_eq (sheafClass Q * sheafClass D)
  obtain ⟨j⟩ := sheafClass_eq_mul_iff.1 hR
  have hRl := hQl.of_iso_tensor _ hD j
  have hRm := hQm.of_iso_tensor hDm _ j
  -- restricted along the Abel–Jacobi map it is the universal bundle on the product
  have hres : ∀ {Y : Prestack k} (f : S ⟶ Y) (u : Y ⟶ localSystems X Z)
      (T : (QCoh (prod Y (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌),
      pullbackClass (prod.map (𝟙 Y) α) (sheafClass T) =
        pullbackClass (prod.map u (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) →
      pullbackClass (prod.map (𝟙 S) α) (sheafClass
          ((underlyingPullback (prod.map f (𝟙 (picardPrestack X).deRham))).app (op ⦋0⦌) T)) =
        pullbackClass (prod.map (f ≫ u) (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) :=
    fun {Y} f u T h => by
    rw [← pullbackClass_sheafClass, pullbackClass_pullbackClass, Prestack.prod.map_map,
      show prod.map (𝟙 S ≫ f) (α ≫ 𝟙 (picardPrestack X).deRham) =
        prod.map f (𝟙 (schemeDeRham X)) ≫ prod.map (𝟙 Y) α by simp [Prestack.prod.map_map],
      ← pullbackClass_pullbackClass, h, pullbackClass_pullbackClass, Prestack.prod.map_map,
      Category.id_comp]
  have key : pullbackClass (prod.map (𝟙 S) α) (sheafClass R) =
      pullbackClass (prod.map Ψ (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) := by
    rw [hR, map_mul, hQ, map_mul, hres f₁ uJ T₁ hT₁a, hres f₂ uO T₂ hT₂a, hU, Category.assoc,
      Category.assoc]
    congr 1
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass]
    refine (sheafClass_eq_iff.2 (hDa a ha)).trans ?_
    rw [underlyingPullback_underlyingPullback]
    rfl
  obtain ⟨-, g, hg, -, hg₂⟩ := hΨ
  let G : localSystems X Z ⟶ S := ObjectProperty.homMk (Over.homMk g hg)
  refine exists_hasPoincareLaws_of_model G hRl hRm (sheafClass_eq_iff.1 ?_)
  rw [← pullbackClass_sheafClass]
  change pullbackClass (prod.map G α) (sheafClass R) = _
  rw [show prod.map G α = prod.map G (𝟙 (schemeDeRham X)) ≫
      prod.map (𝟙 S) α by simp [Prestack.prod.map_map], ← pullbackClass_pullbackClass, key,
    pullbackClass_pullbackClass, Prestack.prod.map_map, Category.comp_id,
    pullbackClass_prodMap_eq (g := 𝟙 (localSystems X Z)) hg₂,
    show prod.map (𝟙 (localSystems X Z)) (𝟙 (schemeDeRham X)) = 𝟙 _ from
      prod.hom_ext (by rw [Prestack.prod.map_fst, Category.comp_id, Category.id_comp])
        (by rw [Prestack.prod.map_snd, Category.comp_id, Category.id_comp]),
    pullbackClass_sheafClass, underlyingPullback_id]
  rfl

end LanglandsSpectral

end
