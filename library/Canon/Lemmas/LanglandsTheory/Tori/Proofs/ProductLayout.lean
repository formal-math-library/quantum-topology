import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Proofs.Correspondence
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelLayout
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ProductKernel

/-!
# Layouts of the transform of a product kernel

The transform of a product kernel from `W₁ × W₂` to `D₁ × D₂`, read on `(W₁ × W₂) × (D₁ × D₂)`, is
an equivalence as soon as the transform of the first kernel over `W₂` and that of the second over
`D₁` are.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsTheory.isEquivalence_relativeKernel_swap`: exchanging the base;
* `LanglandsTheory.isEquivalence_productKernel_layout`: the transform of a product kernel;
* `LanglandsTheory.isEquivalence_productKernel_of_relative`: the same from relative transforms.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack FoundationalLemmas

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- **Exchanging the base**: the relative transform of a kernel on `W × D` over `T`, written from
`T × W` to `T × D`, gives the one from `W × T` to `D × T`. -/
theorem isEquivalence_relativeKernel_swap {W D : Prestack k} (hW : IsPerfectArtinStack W)
    (T : Prestack k) {P : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ {S} (_ : InfinityCat.Adjunction (underlyingFunctor
        (C := qcohMonoidal hq (prod T D)) (D := qcohMonoidal hq (prod W (prod T D)))
        (isSymMonFunctor_pullback hq (prod.snd W (prod T D)))) S)
      {T₁ : (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⊗
          (QCoh (prod W (prod T D)) : SSet.{u + 1}) ⟶
        (QCoh (prod W (prod T D)) : SSet.{u + 1})}
      (_ : (qcohMonoidal hq (prod W (prod T D))).IsTensorProduct T₁)
      (K : (QCoh (prod W (prod T D)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass K = pullbackClass (prod.map (𝟙 W) (prod.snd T D)) (sheafClass P) →
      InfinityCat.IsEquivalence (X := (QCoh (prod T W) : SSet.{u + 1}))
        (Y := (QCoh (prod T D) : SSet.{u + 1}))
        (underlyingPullback (middleMap W T D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T₁) ≫ S.hom))
    {S : underlyingQCat (qcohMonoidal hq (prod W (prod D T))) ⟶
      underlyingQCat (qcohMonoidal hq (prod D T))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D T))
      (D := qcohMonoidal hq (prod W (prod D T)))
      (isSymMonFunctor_pullback hq (prod.snd W (prod D T)))) S)
    {T₁ : (QCoh (prod W (prod D T)) : SSet.{u + 1}) ⊗
        (QCoh (prod W (prod D T)) : SSet.{u + 1}) ⟶
      (QCoh (prod W (prod D T)) : SSet.{u + 1})}
    (hT₁ : (qcohMonoidal hq (prod W (prod D T))).IsTensorProduct T₁)
    (K : (QCoh (prod W (prod D T)) : SSet.{u + 1}) _⦋0⦌)
    (hK : sheafClass K = pullbackClass (prod.map (𝟙 W) (prod.fst D T)) (sheafClass P)) :
    InfinityCat.IsEquivalence (X := (QCoh (prod W T) : SSet.{u + 1}))
      (Y := (QCoh (prod D T) : SSet.{u + 1}))
      (underlyingPullback (prod.map (𝟙 W) (prod.snd D T)) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T₁) ≫ S.hom) := by
  obtain ⟨S', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod T D)
  obtain ⟨T₁', hT₁'⟩ := exists_isTensorProduct (qcohMonoidal hq (prod W (prod T D)))
  let a : prod W T ⟶ prod T W := prod.lift (prod.snd W T) (prod.fst W T)
  let b : prod D T ⟶ prod T D := prod.lift (prod.snd D T) (prod.fst D T)
  let b' : prod T D ⟶ prod D T := prod.lift (prod.snd T D) (prod.fst T D)
  have : IsIso a := isIso_prodSwap W T
  have : IsIso b := isIso_prodSwap D T
  have : IsIso (prod.map (𝟙 W) b) := by
    refine ⟨prod.map (𝟙 W) b', ?_, ?_⟩ <;>
    · rw [prod.map_id_comp, ← prod.map_id_id]
      congr 1
      refine prod.hom_ext ?_ ?_ <;>
        simp only [b, b', Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp]
  let K' := (underlyingPullback (prod.map (𝟙 W) (prod.snd T D))).app (op ⦋0⦌) P
  refine (isEquivalence_pullbackKernel_iff_of_isIso hq (middleMap W T D)
    (prod.snd W (prod T D)) (prod.map (𝟙 W) (prod.snd D T)) (prod.snd W (prod D T)) a b
    (prod.map (𝟙 W) b) ?_ (prod.map_snd _ _) adj' adj hT₁' hT₁ ?_).1
    (h adj' hT₁' K' (pullbackClass_sheafClass _ _).symm)
  · refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, middleMap, prod.lift_fst, prod.lift_fst,
        ← Category.assoc, prod.map_snd, Category.assoc, prod.lift_fst, prod.map_snd]
    · rw [Category.assoc, Category.assoc, middleMap, prod.lift_snd, prod.lift_snd, prod.map_fst,
        prod.map_fst]
  · rw [hK, ← pullbackClass_sheafClass, pullbackClass_pullbackClass, prod.map_id_comp,
      prod.lift_snd]

section Product

variable {W₁ W₂ D₁ D₂ : Prestack k}

include hq in
/-- **The transform of a product kernel**, on `(W₁ × W₂) × (D₁ × D₂)`, is an equivalence as soon
as those of the first kernel over `W₂` and of the second over `D₁` are. -/
theorem isEquivalence_productKernel_layout (hW₁ : IsPerfectArtinStack W₁)
    (hW₂ : IsPerfectArtinStack W₂)
    {P₁ : (QCoh (prod W₁ D₁) : SSet.{u + 1}) _⦋0⦌} {P₂ : (QCoh (prod W₂ D₂) : SSet.{u + 1}) _⦋0⦌}
    (hP₂ : IsLineBundle (prod W₂ D₂) P₂)
    (h₁ : ∀ {S₁} (_ : InfinityCat.Adjunction (underlyingFunctor
        (C := qcohMonoidal hq (prod D₁ W₂)) (D := qcohMonoidal hq (prod W₁ (prod D₁ W₂)))
        (isSymMonFunctor_pullback hq (prod.snd W₁ (prod D₁ W₂)))) S₁)
      {T₁ : (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) ⊗
          (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) ⟶
        (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1})}
      (_ : (qcohMonoidal hq (prod W₁ (prod D₁ W₂))).IsTensorProduct T₁)
      (K₁ : (QCoh (prod W₁ (prod D₁ W₂)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass K₁ = pullbackClass (prod.map (𝟙 W₁) (prod.fst D₁ W₂)) (sheafClass P₁) →
      InfinityCat.IsEquivalence (X := (QCoh (prod W₁ W₂) : SSet.{u + 1}))
        (Y := (QCoh (prod D₁ W₂) : SSet.{u + 1}))
        (underlyingPullback (prod.map (𝟙 W₁) (prod.snd D₁ W₂)) ≫
          (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom))
    (h₂ : ∀ {S₂} (_ : InfinityCat.Adjunction (underlyingFunctor
        (C := qcohMonoidal hq (prod D₁ D₂)) (D := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
        (isSymMonFunctor_pullback hq (prod.snd W₂ (prod D₁ D₂)))) S₂)
      {T₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) ⊗
          (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) ⟶
        (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1})}
      (_ : (qcohMonoidal hq (prod W₂ (prod D₁ D₂))).IsTensorProduct T₂)
      (K₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass K₂ = pullbackClass (prod.map (𝟙 W₂) (prod.snd D₁ D₂)) (sheafClass P₂) →
      InfinityCat.IsEquivalence (X := (QCoh (prod D₁ W₂) : SSet.{u + 1}))
        (Y := (QCoh (prod D₁ D₂) : SSet.{u + 1}))
        (underlyingPullback (middleMap W₂ D₁ D₂) ≫
          (lift (𝟙 _) (SSet.const K₂) ≫ T₂) ≫ S₂.hom))
    {S : underlyingQCat (qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂))) ⟶
      underlyingQCat (qcohMonoidal hq (prod D₁ D₂))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂)))
      (isSymMonFunctor_pullback hq (prod.snd (prod W₁ W₂) (prod D₁ D₂)))) S)
    {T : (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) ⊗
        (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) ⟶
      (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂))).IsTensorProduct T)
    {K : (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K =
      pullbackClass (prod.map (prod.fst W₁ W₂) (prod.fst D₁ D₂)) (sheafClass P₁) *
        pullbackClass (prod.map (prod.snd W₁ W₂) (prod.snd D₁ D₂)) (sheafClass P₂)) :
    InfinityCat.IsEquivalence (X := (QCoh (prod W₁ W₂) : SSet.{u + 1}))
      (Y := (QCoh (prod D₁ D₂) : SSet.{u + 1}))
      (underlyingPullback (prod.fst (prod W₁ W₂) (prod D₁ D₂)) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  obtain ⟨S₁, adj₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW₁ (prod D₁ W₂)
  obtain ⟨S₂, adj₂, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW₂ (prod D₁ D₂)
  obtain ⟨V, adjV, -⟩ :=
    exists_cocontinuous_pushforward_prodSnd hq hW₁ (prod W₂ (prod D₁ D₂))
  obtain ⟨c'⟩ := InfinityCat.Adjunction.nonempty_comp adj₂ adjV
  obtain ⟨T₁, hT₁⟩ := exists_isTensorProduct (qcohMonoidal hq (prod W₁ (prod D₁ W₂)))
  obtain ⟨T₂, hT₂⟩ := exists_isTensorProduct (qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
  obtain ⟨T', hT'⟩ :=
    exists_isTensorProduct (qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
  let K₁ := (underlyingPullback (prod.map (𝟙 W₁) (prod.fst D₁ W₂))).app (op ⦋0⦌) P₁
  let K₂ := (underlyingPullback (prod.map (𝟙 W₂) (prod.snd D₁ D₂))).app (op ⦋0⦌) P₂
  have e₁ : sheafClass K₁ = pullbackClass (prod.map (𝟙 W₁) (prod.fst D₁ W₂)) (sheafClass P₁) :=
    (pullbackClass_sheafClass _ _).symm
  have e₂ : sheafClass K₂ = pullbackClass (prod.map (𝟙 W₂) (prod.snd D₁ D₂)) (sheafClass P₂) :=
    (pullbackClass_sheafClass _ _).symm
  let S' := V ≫ S₂
  have adj' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
      (isSymMonFunctor_pullback hq
        (prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.snd W₂ (prod D₁ D₂)))) S' := by
    have hF : underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
        (D := qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
        (isSymMonFunctor_pullback hq
          (prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.snd W₂ (prod D₁ D₂))) =
        underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
            (D := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
            (isSymMonFunctor_pullback hq (prod.snd W₂ (prod D₁ D₂))) ≫
          underlyingFunctor (C := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
            (D := qcohMonoidal hq (prod W₁ (prod W₂ (prod D₁ D₂))))
            (isSymMonFunctor_pullback hq (prod.snd W₁ (prod W₂ (prod D₁ D₂)))) :=
      ObjectProperty.hom_ext _ (underlyingPullback_comp _ _)
    rw [hF]
    exact c'
  have h := isEquivalence_productKernel hq hW₁ adj₁ adj₂ adj' hT₁ hT₂ hT' K₁
    ((hP₂.pullback _).isDualisable (qcohMonoidal hq _).isSymmetricMonoidal) (h₁ adj₁ hT₁ K₁ e₁) (h₂ adj₂ hT₂ K₂ e₂)
  let c : prod (prod W₁ W₂) (prod D₁ D₂) ⟶ prod W₁ (prod W₂ (prod D₁ D₂)) :=
    prod.lift (prod.fst _ _ ≫ prod.fst W₁ W₂)
      (prod.lift (prod.fst _ _ ≫ prod.snd W₁ W₂) (prod.snd _ _))
  have : IsIso c := by
    refine ⟨prod.lift (prod.lift (prod.fst _ _) (prod.snd _ _ ≫ prod.fst W₂ _))
      (prod.snd _ _ ≫ prod.snd W₂ _), ?_, ?_⟩
    · refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
        simp only [c, Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp,
          ← Category.assoc (prod.lift _ _)]
    · refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;>
        simp only [c, Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp,
          ← Category.assoc (prod.lift _ _)]
  refine (isEquivalence_pullbackKernel_iff_of_isIso hq
    (prod.map (𝟙 W₁) (prod.fst W₂ (prod D₁ D₂)))
    (prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.snd W₂ (prod D₁ D₂))
    (prod.fst (prod W₁ W₂) (prod D₁ D₂)) (prod.snd (prod W₁ W₂) (prod D₁ D₂))
    (𝟙 _) (𝟙 _) c ?_ ?_ adj' adj hT' hT ?_).1 h
  · rw [Category.comp_id]
    refine prod.hom_ext ?_ ?_
    · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst]
    · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.lift_fst]
  · rw [Category.comp_id, ← Category.assoc, prod.lift_snd, prod.lift_snd]
  · rw [hK, sheafClass_tensorProduct hq hT', map_mul]
    simp only [K₁, ← pullbackClass_sheafClass, pullbackClass_pullbackClass]
    rw [show c ≫ prod.map (𝟙 W₁) (middleMap W₂ D₁ D₂) ≫ prod.map (𝟙 W₁) (prod.fst D₁ W₂) =
        prod.map (prod.fst W₁ W₂) (prod.fst D₁ D₂) from ?_,
      show c ≫ prod.snd W₁ (prod W₂ (prod D₁ D₂)) ≫ prod.map (𝟙 W₂) (prod.snd D₁ D₂) =
        prod.map (prod.snd W₁ W₂) (prod.snd D₁ D₂) from ?_]
    · rw [← Category.assoc, prod.lift_snd]
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, prod.map_fst]
      · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.map_snd]
    · rw [prod.map_id_comp, middleMap, prod.lift_fst]
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, prod.map_fst, Category.comp_id, prod.lift_fst, prod.map_fst]
      · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, ← Category.assoc,
          prod.lift_snd, prod.map_snd]

include hq in
/-- **The transform of a product kernel from relative transforms**: when each kernel gives an
equivalence over the other's base, so does their product. -/
theorem isEquivalence_productKernel_of_relative (hW₁ : IsPerfectArtinStack W₁)
    (hW₂ : IsPerfectArtinStack W₂)
    {P₁ : (QCoh (prod W₁ D₁) : SSet.{u + 1}) _⦋0⦌} {P₂ : (QCoh (prod W₂ D₂) : SSet.{u + 1}) _⦋0⦌}
    (hP₂ : IsLineBundle (prod W₂ D₂) P₂)
    (h₁ : ∀ {S₁} (_ : InfinityCat.Adjunction (underlyingFunctor
        (C := qcohMonoidal hq (prod W₂ D₁)) (D := qcohMonoidal hq (prod W₁ (prod W₂ D₁)))
        (isSymMonFunctor_pullback hq (prod.snd W₁ (prod W₂ D₁)))) S₁)
      {T₁ : (QCoh (prod W₁ (prod W₂ D₁)) : SSet.{u + 1}) ⊗
          (QCoh (prod W₁ (prod W₂ D₁)) : SSet.{u + 1}) ⟶
        (QCoh (prod W₁ (prod W₂ D₁)) : SSet.{u + 1})}
      (_ : (qcohMonoidal hq (prod W₁ (prod W₂ D₁))).IsTensorProduct T₁)
      (K₁ : (QCoh (prod W₁ (prod W₂ D₁)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass K₁ = pullbackClass (prod.map (𝟙 W₁) (prod.snd W₂ D₁)) (sheafClass P₁) →
      InfinityCat.IsEquivalence (X := (QCoh (prod W₂ W₁) : SSet.{u + 1}))
        (Y := (QCoh (prod W₂ D₁) : SSet.{u + 1}))
        (underlyingPullback (middleMap W₁ W₂ D₁) ≫
          (lift (𝟙 _) (SSet.const K₁) ≫ T₁) ≫ S₁.hom))
    (h₂ : ∀ {S₂} (_ : InfinityCat.Adjunction (underlyingFunctor
        (C := qcohMonoidal hq (prod D₁ D₂)) (D := qcohMonoidal hq (prod W₂ (prod D₁ D₂)))
        (isSymMonFunctor_pullback hq (prod.snd W₂ (prod D₁ D₂)))) S₂)
      {T₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) ⊗
          (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) ⟶
        (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1})}
      (_ : (qcohMonoidal hq (prod W₂ (prod D₁ D₂))).IsTensorProduct T₂)
      (K₂ : (QCoh (prod W₂ (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌),
      sheafClass K₂ = pullbackClass (prod.map (𝟙 W₂) (prod.snd D₁ D₂)) (sheafClass P₂) →
      InfinityCat.IsEquivalence (X := (QCoh (prod D₁ W₂) : SSet.{u + 1}))
        (Y := (QCoh (prod D₁ D₂) : SSet.{u + 1}))
        (underlyingPullback (middleMap W₂ D₁ D₂) ≫
          (lift (𝟙 _) (SSet.const K₂) ≫ T₂) ≫ S₂.hom))
    {S : underlyingQCat (qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂))) ⟶
      underlyingQCat (qcohMonoidal hq (prod D₁ D₂))}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq (prod D₁ D₂))
      (D := qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂)))
      (isSymMonFunctor_pullback hq (prod.snd (prod W₁ W₂) (prod D₁ D₂)))) S)
    {T : (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) ⊗
        (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) ⟶
      (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1})}
    (hT : (qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂))).IsTensorProduct T)
    {K : (QCoh (prod (prod W₁ W₂) (prod D₁ D₂)) : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K =
      pullbackClass (prod.map (prod.fst W₁ W₂) (prod.fst D₁ D₂)) (sheafClass P₁) *
        pullbackClass (prod.map (prod.snd W₁ W₂) (prod.snd D₁ D₂)) (sheafClass P₂)) :
    InfinityCat.IsEquivalence (X := (QCoh (prod W₁ W₂) : SSet.{u + 1}))
      (Y := (QCoh (prod D₁ D₂) : SSet.{u + 1}))
      (underlyingPullback (prod.fst (prod W₁ W₂) (prod D₁ D₂)) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) :=
  isEquivalence_productKernel_layout hq hW₁ hW₂ hP₂
    (fun adj₁ _ hT₁ K₁ e₁ => isEquivalence_relativeKernel_swap hq hW₁ W₂ h₁ adj₁ hT₁ K₁ e₁)
    h₂ adj hT hK

end Product

end LanglandsTheory

end
