import Canon.Lemmas.DerivedGeometry.SchemeStacks.Proofs.Product
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.MukaiTransport

/-!
# Mukai's equivalence on the product of the stacks

If pullback of sheaves along a map `c` to a product `V × A` of prestacks is an equivalence, the
functor of a kernel on the source of `c` is that of the corresponding kernel on `V × A`.  The
stack of a product of schemes being the product of the stacks, the functor of the Poincaré bundle
on the product of the stacks of an abelian variety and its dual is an equivalence.

Original citation: Mukai, Duality between D(X) and D(X̂) with its application to Picard sheaves.
See more: Laumon, Transformation de Fourier généralisée, arXiv:alg-geom/9603004, Théorème (1.2.4)
(after Mukai, 1981); Ben-Zvi, Francis and Nadler, Integral transforms and Drinfeld centers, Section
4; Bhatt, Abelian varieties (lecture notes, 2017).

## Main results

* `DerivedGeometry.Prestack.isEquivalence_kernel_prod_of_comparison`: change of the product.
* `LanglandsStatement.exists_isEquivalence_mukai_prod`: Mukai's equivalence.
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry DerivedGeometry MonObj GrpObj
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hM : IsCoCartesianFamily (moduleFamilyProj k)) {Z V A : Prestack k}

include hM in
/-- A kernel functor on a product may be computed on any prestack with the same sheaves. -/
theorem isEquivalence_kernel_prod_of_comparison (c : Z ⟶ prod V A)
    (hc : InfinityCat.IsEquivalence (underlyingPullback c)) {f : Z ⟶ V} {g : Z ⟶ A}
    (hf : c ≫ prod.fst V A = f) (hg : c ≫ prod.snd V A = g)
    {T : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hT : (qcohMonoidal hM Z).IsTensorProduct T) {K : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hK : ∀ R : underlyingQCat (qcohMonoidal hM Z) ⟶ underlyingQCat (qcohMonoidal hM A),
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback g)) R) →
      InfinityCat.IsEquivalence
        (underlyingPullback f ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ R.hom))
    {K₀ : (QCoh (prod V A) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge ((underlyingPullback c).app _ K₀) K) (he : IsInvertibleEdge e)
    {T₀ : (QCoh (prod V A) : SSet.{u + 1}) ⊗ (QCoh (prod V A) : SSet.{u + 1}) ⟶
      (QCoh (prod V A) : SSet.{u + 1})} (hT₀ : (qcohMonoidal hM (prod V A)).IsTensorProduct T₀)
    {S₀ : underlyingQCat (qcohMonoidal hM (prod V A)) ⟶ underlyingQCat (qcohMonoidal hM A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hM A)
      (D := qcohMonoidal hM (prod V A)) (isSymMonFunctor_pullback hM (prod.snd V A))) S₀) :
    InfinityCat.IsEquivalence (X := (QCoh V : SSet.{u + 1})) (Y := (QCoh A : SSet.{u + 1}))
      (underlyingPullback (prod.fst V A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hM Z)).property
  let cc : underlyingQCat (qcohMonoidal hM (prod V A)) ⟶ underlyingQCat (qcohMonoidal hM Z) :=
    underlyingFunctor (C := qcohMonoidal hM (prod V A)) (D := qcohMonoidal hM Z)
      (isSymMonFunctor_pullback hM c)
  obtain ⟨Ψ, ⟨a⟩, -, ⟨i⟩, -⟩ := exists_adjoints_of_isEquivalence (Φ := cc) hc
  obtain ⟨aS⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjS₀⟩
  have hgc : ObjectProperty.homMk (underlyingPullback g) =
      underlyingFunctor (C := qcohMonoidal hM A) (D := qcohMonoidal hM (prod V A))
        (isSymMonFunctor_pullback hM (prod.snd V A)) ≫ cc := by
    refine ObjectProperty.hom_ext _ ?_
    change underlyingPullback g = underlyingPullback (prod.snd V A) ≫ underlyingPullback c
    rw [← hg, underlyingPullback_comp]
  have hR : Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback g)) (Ψ ≫ S₀)) := by
    rw [hgc]
    exact (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨aS.comp a⟩
  refine (hK _ hR).of_areNaturallyEquivalent ?_
  have hi : AreNaturallyEquivalent (𝟙 (QCoh (prod V A) : SSet.{u + 1}))
      (underlyingPullback c ≫ Ψ.hom) := by
    obtain ⟨h, h₀, h₁, hh⟩ := TwoCells.exists_twoCell_eq i.hom
    have : IsIso (TwoCells.twoCell h h₀ h₁) := hh ▸ i.isIso_hom
    exact ⟨h, h₀, h₁, TwoCells.isInvertibleTransformation_of_isIso_twoCell h h₀ h₁⟩
  have ht := Operators.areNaturallyEquivalent_lift_comp_tensor
    (C := qcohMonoidal hM (prod V A)) (D := qcohMonoidal hM Z) (f := Prestack.pullback c)
    (isSymMonFunctor_pullback hM c) hT₀ hT
    (𝟙 (QCoh (prod V A) : SSet.{u + 1})) (SSet.const K₀)
  have hk : AreNaturallyEquivalent (underlyingPullback c ≫ lift (𝟙 _) (SSet.const K) ≫ T)
      ((lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ underlyingPullback c) := by
    refine AreNaturallyEquivalent.trans ?_ ht
    refine AreNaturallyEquivalent.trans ?_ ((Operators.areNaturallyEquivalent_lift
      (areNaturallyEquivalent_refl (underlyingPullback c))
      (areNaturallyEquivalent_const_of_edge (P := (QCoh (prod V A) : SSet.{u + 1})) e he).symm
      ).comp_right T)
    rw [← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
    exact areNaturallyEquivalent_refl _
  have h₁ := (hk.comp_left (underlyingPullback (prod.fst V A))).comp_right (Ψ.hom ≫ S₀.hom)
  have h₂ := (hi.comp_left
    (underlyingPullback (prod.fst V A) ≫ lift (𝟙 _) (SSet.const K₀) ≫ T₀)).comp_right S₀.hom
  rw [← hf, underlyingPullback_comp]
  simp only [Category.assoc, Category.comp_id] at h₁ h₂ ⊢
  exact h₁.trans h₂.symm

end DerivedGeometry.Prestack

namespace LanglandsStatement

attribute [local instance] Scheme.quasicompactSeparatedGrpObj

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory}
  [GrpObj A.obj] [IsAbelianVariety A.obj] [GrpObj B.obj] [IsAbelianVariety B.obj]
  {E : SSet.{u + 1}}
  {L : nerve (Scheme.KFlatTuple (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E}
  {q : E ⟶ Scheme.operatorBase (Scheme.quasicompactSeparated (Spec (CommRingCat.of k)))}

/-- **Mukai's equivalence on the product of the stacks.** -/
theorem exists_isEquivalence_mukai_prod [Quasicategory (DGAlgebra k)]
    [InnerFibration (moduleFamilyProj k)] [Quasicategory (moduleFamily k)]
    (hM : IsCoCartesianFamily (moduleFamilyProj k))
    (F : Over (Spec (CommRingCat.of k)) ⥤ Prestack k)
    (θ : schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hθ : ∀ X, IsUniversalMapTo IsDerivedStack (θ.app X))
    (h : Scheme.IsDerivedQCohFamily (Scheme.quasicompactSeparated (Spec (CommRingCat.of k))) L q)
    (Φ : ∀ X, (Scheme.schemeFibre q X : SSet.{u + 1}) ⟶
      (Prestack.QCohTensor (F.obj X.obj) : SSet.{u + 1}))
    (hΦ : ∀ X, IsSymmetricMonoidal (Scheme.schemeFibreProj q X) ∧
      IsSymMonFunctor (Scheme.schemeFibreProj q X) (Prestack.qcohProj (F.obj X.obj)) (Φ X) ∧
      InfinityCat.IsEquivalence (Φ X))
    (hn : ∀ X Y (f : Y ⟶ X), (∃ G, Scheme.IsSymMonPullback q f G) ∧
      ∀ G, Scheme.IsSymMonPullback q f G →
        AreNaturallyEquivalentOver (Prestack.qcohProj (F.obj Y.obj)) (G ≫ Φ Y)
          (Φ X ≫ Prestack.pullback (F.map f.hom)))
    {P : RigidifiedLineBundle η[A.obj] B.obj} (hP : IsDualAbelianVariety A.obj B.obj P)
    (hT : P.IsTensorLaw) {g : ℕ} (hg : topologicalKrullDim A.obj.left = g) :
    ∃ (c : (Scheme.familyValue q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌)
      (v : (Scheme.schemeFibre q (A ⊗ B) : SSet.{u + 1}) _⦋0⦌)
      (K : (Prestack.QCoh (F.obj (A ⊗ B).obj) : SSet.{u + 1}) _⦋0⦌)
      (K₀ : (Prestack.QCoh (Prestack.prod (F.obj B.obj) (F.obj A.obj)) : SSet.{u + 1}) _⦋0⦌),
      Scheme.IsPlacedSheaf q L P.bundle.1 0 c ∧ v.1 = c.1 ∧ K.1 = (Φ (A ⊗ B)).app _ v ∧
      (∃ e : Edge ((Prestack.underlyingPullback
          (Prestack.prod.lift (F.map (snd A B).hom) (F.map (fst A B).hom))).app _ K₀) K,
        IsInvertibleEdge e) ∧
      ∀ T₀ (S₀ : (Prestack.qcohMonoidal hM
          (Prestack.prod (F.obj B.obj) (F.obj A.obj))).underlyingQCat ⟶
            (Prestack.qcohMonoidal hM (F.obj A.obj)).underlyingQCat),
        (Prestack.qcohMonoidal hM (Prestack.prod (F.obj B.obj) (F.obj A.obj))).IsTensorProduct
          T₀ →
        InfinityCat.Adjunction (underlyingFunctor (C := Prestack.qcohMonoidal hM (F.obj A.obj))
          (D := Prestack.qcohMonoidal hM (Prestack.prod (F.obj B.obj) (F.obj A.obj)))
          (Prestack.isSymMonFunctor_pullback hM (Prestack.prod.snd (F.obj B.obj) (F.obj A.obj))))
          S₀ →
        InfinityCat.IsEquivalence (X := (Prestack.QCoh (F.obj B.obj) : SSet.{u + 1}))
          (Y := (Prestack.QCoh (F.obj A.obj) : SSet.{u + 1}))
          (Prestack.underlyingPullback (Prestack.prod.fst (F.obj B.obj) (F.obj A.obj)) ≫
            (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  obtain ⟨c, v, K, hc, hv, hK, hΨ⟩ :=
    exists_isEquivalence_mukai_stacks hM F h Φ hΦ hn hP hT hg
  have hsq : IsPullback (snd A B).hom (fst A B).hom (toUnit B.obj) (toUnit A.obj) :=
    IsPullback.of_isLimit' ⟨toUnit_unique _ _⟩ (PullbackCone.IsLimit.mk _
      (fun s => CartesianMonoidalCategory.lift s.snd s.fst)
      (fun s => lift_snd _ _) (fun s => lift_fst _ _)
      fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
        (h₂.trans (lift_fst _ _).symm) (h₁.trans (lift_snd _ _).symm))
  have hcmp := isEquivalence_underlyingPullback_schemeStackProduct F θ hθ _ _ hsq
  obtain ⟨K₀, j, hj⟩ := hcmp.exists_edge_to_app K
  have : Quasicategory (Prestack.QCoh (F.obj (A ⊗ B).obj) : SSet.{u + 1}) :=
    (Prestack.qcohMonoidal hM (F.obj (A ⊗ B).obj)).underlyingQCat.property
  obtain ⟨j', hj'⟩ := exists_isInvertibleEdge_symm hj
  obtain ⟨T, hT'⟩ := Operators.exists_tensorProduct
    (Prestack.qcohMonoidal hM (F.obj (A ⊗ B).obj))
  refine ⟨c, v, K, K₀, hc, hv, hK, ⟨j', hj'⟩, fun T₀ S₀ hT₀ adjS₀ => ?_⟩
  exact Prestack.isEquivalence_kernel_prod_of_comparison hM _ hcmp
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _)))
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))) hT'
    (fun R hR => hΨ T R hT' hR) j' hj' hT₀ adjS₀

end LanglandsStatement

end
