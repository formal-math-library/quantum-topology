import Canon.Lemmas.InfinityCat.PrLLimits.ColimitClause
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.PerfectArtinInvariance
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelLayout
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelProductLine
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.ProductLayout
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.TensorInverse
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# The steps of the transform of a split torus

The transform of a split torus is built by induction on the rank.  In rank zero the sources and
targets are the point and the kernel is trivial.  In the step the kernel of one more copy of the
multiplicative group is multiplied in: the new kernel is a line bundle, trivial at the pair of the
points where the factors are, and its transform is an equivalence as soon as the two relative
transforms are.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.exists_kernel_of_isIso_toPoint`: the transform between two points;
* `LanglandsTheory.exists_kernel_productStep`: the step.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- The functor of a line bundle on a correspondence of two isomorphisms is an equivalence. -/
theorem isEquivalence_kernel_of_isIso {A B N : Prestack k} (q : N ⟶ A) (p : N ⟶ B) [IsIso q]
    [IsIso p] {S : underlyingQCat (qcohMonoidal hq N) ⟶ underlyingQCat (qcohMonoidal hq B)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B)
      (D := qcohMonoidal hq N) (isSymMonFunctor_pullback hq p)) S)
    {T : (QCoh N : SSet.{u + 1}) ⊗ (QCoh N : SSet.{u + 1}) ⟶ (QCoh N : SSet.{u + 1})}
    (hT : (qcohMonoidal hq N).IsTensorProduct T) {K : (QCoh N : SSet.{u + 1}) _⦋0⦌}
    (hK : IsLineBundle N K) :
    InfinityCat.IsEquivalence (X := (QCoh A : SSet.{u + 1})) (Y := (QCoh B : SSet.{u + 1}))
      (underlyingPullback q ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  obtain ⟨-, K', -, h⟩ := isLineBundle_iff_sheafClass.1 hK
  obtain ⟨e⟩ := sheafClass_mul_eq_one_iff.1 h
  obtain ⟨S', ⟨adj'⟩, hS'⟩ := exists_rightAdjoint_isEquivalence
    (F := underlyingFunctor (C := qcohMonoidal hq B) (D := qcohMonoidal hq N)
      (isSymMonFunctor_pullback hq p)) (isEquivalence_underlyingPullback_of_isIso hq p)
  exact (isEquivalence_underlyingPullback_of_isIso hq q).comp
    ((LanglandsSpectral.RankOne.isEquivalence_tensor_const (C := qcohMonoidal hq N) hT e).comp
      (hS'.of_areNaturallyEquivalent
        (adj'.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _))))

include hq in
/-- **The transform between two points**: for `W` and `D` isomorphic to the point, a trivial
kernel gives an equivalence and is trivial at the point of `D`. -/
theorem exists_kernel_of_isIso_toPoint (W D : Prestack k) [IsIso (toPoint W)]
    [IsIso (toPoint D)] :
    ∃ P : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌, IsLineBundle (prod W D) P ∧
      pullbackClass (prod.lift (𝟙 W) (toPoint W ≫ inv (toPoint D))) (sheafClass P) = 1 ∧
      ∀ {G : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
          (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) G)
        {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
          (QCoh (prod W D) : SSet.{u + 1})}
        (_ : (qcohMonoidal hq (prod W D)).IsTensorProduct T),
        InfinityCat.IsEquivalence (X := (QCoh W : SSet.{u + 1})) (Y := (QCoh D : SSet.{u + 1}))
          (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const P) ≫ T) ≫ G.hom) := by
  refine ⟨structureSheaf _, isLineBundle_structureSheaf _, ?_, fun {G} adj {T} hT => ?_⟩
  · rw [sheafClass_structureSheaf, map_one]
  · have : IsIso (prod.fst W D) := ⟨prod.lift (𝟙 W) (toPoint W ≫ inv (toPoint D)),
      prod.hom_ext (by rw [Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp])
        (by
          rw [Category.assoc, prod.lift_snd, Category.id_comp, ← Category.assoc,
            IsIso.comp_inv_eq]
          exact toPoint_ext _ _),
      prod.lift_fst _ _⟩
    have : IsIso (prod.snd W D) := ⟨prod.lift (toPoint D ≫ inv (toPoint W)) (𝟙 D),
      prod.hom_ext (by
          rw [Category.assoc, prod.lift_fst, Category.id_comp, ← Category.assoc,
            IsIso.comp_inv_eq]
          exact toPoint_ext _ _)
        (by rw [Category.assoc, prod.lift_snd, Category.comp_id, Category.id_comp]),
      prod.lift_snd _ _⟩
    exact isEquivalence_kernel_of_isIso hq _ _ adj hT (isLineBundle_structureSheaf _)

variable {W₁ W₂ D₁ D₂ : Prestack k}

include hq in
/-- **The step of the induction**: on `W' ≅ W₁ × W₂` and `D' ≅ D₁ × D₂` there is a line bundle
with the class of the product kernel; it is trivial at the pair of the points and its transform is
an equivalence when the two relative transforms are. -/
theorem exists_kernel_productStep (hW₁ : IsPerfectArtinStack W₁) (hW₂ : IsPerfectArtinStack W₂)
    {P₁ : (QCoh (prod W₁ D₁) : SSet.{u + 1}) _⦋0⦌} {P₂ : (QCoh (prod W₂ D₂) : SSet.{u + 1}) _⦋0⦌}
    (hP₁ : IsLineBundle (prod W₁ D₁) P₁) (hP₂ : IsLineBundle (prod W₂ D₂) P₂)
    {q₁ : point k ⟶ D₁} {q₂ : point k ⟶ D₂}
    (hq₁ : pullbackClass (prod.lift (𝟙 W₁) (toPoint W₁ ≫ q₁)) (sheafClass P₁) = 1)
    (hq₂ : pullbackClass (prod.lift (𝟙 W₂) (toPoint W₂ ≫ q₂)) (sheafClass P₂) = 1)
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
    {W' D' : Prestack k} (a : W' ⟶ prod W₁ W₂) [IsIso a] (b : D' ⟶ prod D₁ D₂) [IsIso b]
    {q' : point k ⟶ D'} (hb : q' ≫ b = prod.lift q₁ q₂) :
    ∃ P : (QCoh (prod W' D') : SSet.{u + 1}) _⦋0⦌, IsLineBundle (prod W' D') P ∧
      sheafClass P = pullbackClass (prod.map a b)
        (ProductKernel.kernelClass (sheafClass P₁) (sheafClass P₂)) ∧
      pullbackClass (prod.lift (𝟙 W') (toPoint W' ≫ q')) (sheafClass P) = 1 ∧
      ∀ {G : underlyingQCat (qcohMonoidal hq (prod W' D')) ⟶ underlyingQCat (qcohMonoidal hq D')}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D')
          (D := qcohMonoidal hq (prod W' D')) (isSymMonFunctor_pullback hq (prod.snd W' D'))) G)
        {T : (QCoh (prod W' D') : SSet.{u + 1}) ⊗ (QCoh (prod W' D') : SSet.{u + 1}) ⟶
          (QCoh (prod W' D') : SSet.{u + 1})}
        (_ : (qcohMonoidal hq (prod W' D')).IsTensorProduct T),
        InfinityCat.IsEquivalence (X := (QCoh W' : SSet.{u + 1})) (Y := (QCoh D' : SSet.{u + 1}))
          (underlyingPullback (prod.fst W' D') ≫ (lift (𝟙 _) (SSet.const P) ≫ T) ≫ G.hom) := by
  obtain ⟨K, hK, hKc⟩ := ProductKernel.exists_isLineBundle_sheafClass hP₁ hP₂
  let P := (underlyingPullback (prod.map a b)).app (op ⦋0⦌) K
  have hP : sheafClass P = pullbackClass (prod.map a b) (sheafClass K) :=
    (pullbackClass_sheafClass _ _).symm
  refine ⟨P, hK.pullback _, hP.trans (congrArg _ hKc), ?_, fun {G} adj {T} hT => ?_⟩
  · rw [hP, hKc, pullbackClass_pullbackClass, prod.lift_map, Category.id_comp, Category.assoc,
      hb, ← toPoint_ext (a ≫ toPoint (prod W₁ W₂)) (toPoint W'),
      show prod.lift a ((a ≫ toPoint (prod W₁ W₂)) ≫ prod.lift q₁ q₂) =
          a ≫ prod.lift (𝟙 _) (toPoint (prod W₁ W₂) ≫ prod.lift q₁ q₂) from
        prod.hom_ext (by simp only [Category.assoc, prod.lift_fst, Category.comp_id])
          (by simp only [Category.assoc, prod.lift_snd]),
      ← pullbackClass_pullbackClass, ProductKernel.pullbackClass_lift_toPoint hq₁ hq₂, map_one]
  · have hW : IsPerfectArtinStack (prod W₁ W₂) := isPerfectArtinStack_prod hW₁ hW₂
    obtain ⟨S, adjS, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW (prod D₁ D₂)
    obtain ⟨T₀, hT₀⟩ := exists_tensorProduct
      (qcohMonoidal hq (prod (prod W₁ W₂) (prod D₁ D₂)))
    have : IsIso (prod.map a b) := ⟨prod.map (inv a) (inv b),
      prod.hom_ext
        (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id, Category.id_comp]),
      prod.hom_ext
        (by rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.map_fst, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, Category.id_comp])
        (by rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, Category.id_comp])⟩
    exact (isEquivalence_pullbackKernel_iff_of_isIso hq (prod.fst (prod W₁ W₂) (prod D₁ D₂))
      (prod.snd (prod W₁ W₂) (prod D₁ D₂)) (prod.fst W' D') (prod.snd W' D') a b (prod.map a b)
      (prod.map_fst a b) (prod.map_snd a b) adjS adj hT₀ hT hP).1
      (isEquivalence_productKernel_of_relative hq hW₁ hW₂ hP₂ h₁ h₂ adjS hT₀ hKc)

end LanglandsTheory

end
