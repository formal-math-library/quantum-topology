import Canon.Lemmas.LanglandsTheory.Tori.KernelComposite
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# The transform of a product kernel as two relative transforms

Let `W₁`, `W₂` be perfect stacks and `D₁`, `D₂` prestacks.  The transform over `W₂` of a kernel on
`W₁ × D₁`, followed by the transform over `D₁` of a kernel on `W₂ × D₂`, is the transform from
`W₁ × W₂` to `D₁ × D₂` of the tensor product of the pullbacks of the two kernels, by base change
along the middle term `D₁ × W₂`.  So it is an equivalence as soon as the two relative transforms
are.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4; Ben-Zvi,
Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_relativeKernel_composite`: the composite.
* `LanglandsTheory.isEquivalence_productKernel`: the equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W₁ W₂ D₁ D₂ : Prestack k}
  {S₁ : underlyingQCat (qcohMonoidal hq (prod W₁ (prod D₁ W₂))) ⟶
    underlyingQCat (qcohMonoidal hq (prod D₁ W₂))}
  {S₂ : underlyingQCat (qcohMonoidal hq (prod W₂ (prod D₁ D₂))) ⟶
    underlyingQCat (qcohMonoidal hq (prod D₁ D₂))}
  {T₁ : (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) ⊗
      (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) ⟶
    (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1})}
  {T₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) ⊗
      (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) ⟶
    (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1})}

variable (W₁ W₂ D₁ D₂) in
/-- The middle term of the two relative transforms: `(w, d₁, d₂) ↦ (d₁, w)`. -/
abbrev middleMap : prod W₂ (prod D₁ D₂) ⟶ prod D₁ W₂ :=
  prod.lift (prod.snd W₂ (prod D₁ D₂) ≫ prod.fst D₁ D₂) (prod.fst W₂ (prod D₁ D₂))

include hq in
/-- **The two relative transforms compose to the transform of the product kernel**, on
`W₁ × (W₂ × (D₁ × D₂))`. -/
theorem areNaturallyEquivalent_relativeKernel_composite (hW₁ : IsPerfectArtinStack W₁)
    (adj₁ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ W₂))
      (D := qcohMonoidal hq (prod W₁ (prod D₁ W₂)))
      (isSymMonFunctor_pullback hq (prod.snd W₁ (prod D₁ W₂)))) S₁)
    (adj₂ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
      (isSymMonFunctor_pullback hq (prod.snd W₂ (prod D₁ D₂)))) S₂)
    {S : underlyingQCat (qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂)))) ⟶
      underlyingQCat (qcohMonoidal hq (prod D₁ D₂))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
      (isSymMonFunctor_pullback hq
        (prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.snd W₂ (prod D₁ D₂)))) S)
    (hT₁ : (qcohMonoidal hq (prod W₁ (prod D₁ W₂))).IsTensorProduct T₁)
    (hT₂ : (qcohMonoidal hq (prod W₂ (prod D₁ D₂))).IsTensorProduct T₂)
    {T : (QCoh (prod W₁ (prod W₂ (prod D₁ D₂))) : SSet.{u + 1}) ⊗
        (QCoh (prod W₁ (prod W₂ (prod D₁ D₂))) : SSet.{u + 1}) ⟶
      (QCoh (prod W₁ (prod W₂ (prod D₁ D₂))) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂)))).IsTensorProduct T)
    (K₁ : (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) _⦋0⦌)
    {K₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌}
    (hK₂ : IsDualisable (qcohProj (prod W₂ (prod D₁ D₂))) K₂) :
    AreNaturallyEquivalent
      ((underlyingPullback (prod.map (𝟙 W₁) (prod.snd D₁ W₂)) ≫
          (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom) ≫
        underlyingPullback (middleMap W₂ D₁ D₂) ≫
          (lift (𝟙 _) (SSet.const K₂) ≫ T₂) ≫ S₂.hom)
      (underlyingPullback (prod.map (𝟙 W₁) (prod.fst W₂ (prod D₁ D₂))) ≫
        (lift (𝟙 _) (SSet.const (T.app _
          ((underlyingPullback (prod.map (𝟙 W₁) (middleMap W₂ D₁ D₂))).app _ K₁,
            (underlyingPullback (prod.snd W₁ (prod W₂ (prod D₁ D₂)))).app _ K₂))) ≫ T) ≫
          S.hom) := by
  obtain ⟨V, adjV, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW₁ (prod W₂ (prod D₁ D₂))
  refine areNaturallyEquivalent_kernel_composite
    (A := qcohMonoidal hq (prod W₁ W₂)) (B := qcohMonoidal hq (prod D₁ W₂))
    (E := qcohMonoidal hq (prod D₁ D₂)) (M₁ := qcohMonoidal hq (prod W₁ (prod D₁ W₂)))
    (M₂ := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
    (N := qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
    (isSymMonFunctor_pullback hq (prod.map (𝟙 W₁) (middleMap W₂ D₁ D₂)))
    (isSymMonFunctor_pullback hq (prod.snd W₁ (prod W₂ (prod D₁ D₂))))
    (q₁ := ObjectProperty.homMk (underlyingPullback (prod.map (𝟙 W₁) (prod.snd D₁ W₂))))
    (q₂ := ObjectProperty.homMk (underlyingPullback (middleMap W₂ D₁ D₂)))
    (q := ObjectProperty.homMk (underlyingPullback (prod.map (𝟙 W₁)
      (prod.fst W₂ (prod D₁ D₂)))))
    adjV ?_ ?_ (areNaturallyEquivalent_pullback_prodSnd hq hW₁ (middleMap W₂ D₁ D₂) adj₁ adjV)
    hT₁ hT₂ hT K₁ hK₂
  · change AreNaturallyEquivalent
      (underlyingPullback (prod.map (𝟙 W₁) (prod.snd D₁ W₂)) ≫
        underlyingPullback (prod.map (𝟙 W₁) (middleMap W₂ D₁ D₂)))
      (underlyingPullback (prod.map (𝟙 W₁) (prod.fst W₂ (prod D₁ D₂))))
    rw [← underlyingPullback_comp, prod.map_id_comp, middleMap, prod.lift_snd]
    exact areNaturallyEquivalent_refl _
  · refine adj₂.areNaturallyEquivalent_right_comp adjV adj ?_
    change AreNaturallyEquivalent
      (underlyingPullback (prod.snd W₂ (prod D₁ D₂)) ≫
        underlyingPullback (prod.snd W₁ (prod W₂ (prod D₁ D₂))))
      (underlyingPullback (prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.snd W₂ (prod D₁ D₂)))
    rw [← underlyingPullback_comp]
    exact areNaturallyEquivalent_refl _

include hq in
/-- **The transform of a product kernel is an equivalence** when the two relative transforms
are. -/
theorem isEquivalence_productKernel (hW₁ : IsPerfectArtinStack W₁)
    (adj₁ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ W₂))
      (D := qcohMonoidal hq (prod W₁ (prod D₁ W₂)))
      (isSymMonFunctor_pullback hq (prod.snd W₁ (prod D₁ W₂)))) S₁)
    (adj₂ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
      (isSymMonFunctor_pullback hq (prod.snd W₂ (prod D₁ D₂)))) S₂)
    {S : underlyingQCat (qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂)))) ⟶
      underlyingQCat (qcohMonoidal hq (prod D₁ D₂))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
      (isSymMonFunctor_pullback hq
        (prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.snd W₂ (prod D₁ D₂)))) S)
    (hT₁ : (qcohMonoidal hq (prod W₁ (prod D₁ W₂))).IsTensorProduct T₁)
    (hT₂ : (qcohMonoidal hq (prod W₂ (prod D₁ D₂))).IsTensorProduct T₂)
    {T : (QCoh (prod W₁ (prod W₂ (prod D₁ D₂))) : SSet.{u + 1}) ⊗
        (QCoh (prod W₁ (prod W₂ (prod D₁ D₂))) : SSet.{u + 1}) ⟶
      (QCoh (prod W₁ (prod W₂ (prod D₁ D₂))) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂)))).IsTensorProduct T)
    (K₁ : (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) _⦋0⦌)
    {K₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌}
    (hK₂ : IsDualisable (qcohProj (prod W₂ (prod D₁ D₂))) K₂)
    (h₁ : InfinityCat.IsEquivalence (X := (QCoh (prod W₁ W₂) : SSet.{u + 1}))
      (Y := (QCoh (prod D₁ W₂) : SSet.{u + 1}))
      (underlyingPullback (prod.map (𝟙 W₁) (prod.snd D₁ W₂)) ≫
        (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom))
    (h₂ : InfinityCat.IsEquivalence (X := (QCoh (prod D₁ W₂) : SSet.{u + 1}))
      (Y := (QCoh (prod D₁ D₂) : SSet.{u + 1}))
      (underlyingPullback (middleMap W₂ D₁ D₂) ≫
        (lift (𝟙 _) (SSet.const K₂) ≫ T₂) ≫ S₂.hom)) :
    InfinityCat.IsEquivalence (X := (QCoh (prod W₁ W₂) : SSet.{u + 1}))
      (Y := (QCoh (prod D₁ D₂) : SSet.{u + 1}))
      (underlyingPullback (prod.map (𝟙 W₁) (prod.fst W₂ (prod D₁ D₂))) ≫
        (lift (𝟙 _) (SSet.const (T.app _
          ((underlyingPullback (prod.map (𝟙 W₁) (middleMap W₂ D₁ D₂))).app _ K₁,
            (underlyingPullback (prod.snd W₁ (prod W₂ (prod D₁ D₂)))).app _ K₂))) ≫ T) ≫
          S.hom) :=
  (h₁.comp h₂).of_areNaturallyEquivalent
    (areNaturallyEquivalent_relativeKernel_composite hq hW₁ adj₁ adj₂ adj hT₁ hT₂ hT K₁ hK₂)

end LanglandsTheory

end
