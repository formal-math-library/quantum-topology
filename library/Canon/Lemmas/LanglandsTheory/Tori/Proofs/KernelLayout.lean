import Canon.Lemmas.LanglandsTheory.Tori.Proofs.KernelTransport

/-!
# Layouts of the products in kernel functors

The functor of a kernel does not see how the product carrying the kernel is bracketed or ordered:
isomorphisms of correspondences carry kernel functors to kernel functors.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsTheory.isEquivalence_pullbackKernel_iff_of_isIso`: isomorphic correspondences.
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
/-- Pullback of sheaves along an isomorphism of prestacks is an equivalence. -/
theorem isEquivalence_underlyingPullback_of_isIso {X Y : Prestack k} (f : X ⟶ Y) [IsIso f] :
    InfinityCat.IsEquivalence (underlyingPullback f) := by
  have : Quasicategory (QCoh Y : SSet.{u + 1}) := (underlyingQCat (qcohMonoidal hq Y)).property
  have : IsIso (underlyingPullback f) := ⟨underlyingPullback (inv f),
    by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
    by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
  exact isEquivalence_of_isIso _

include hq in
/-- **Isomorphic correspondences have kernel functors that are equivalences together.** -/
theorem isEquivalence_pullbackKernel_iff_of_isIso {A B N A' B' N' : Prestack k} (q : N ⟶ A)
    (p : N ⟶ B) (q' : N' ⟶ A') (p' : N' ⟶ B') (a : A' ⟶ A) (b : B' ⟶ B) (c : N' ⟶ N)
    [IsIso a] [IsIso b] [IsIso c] (hqc : c ≫ q = q' ≫ a) (hpc : c ≫ p = p' ≫ b)
    {S : underlyingQCat (qcohMonoidal hq N) ⟶ underlyingQCat (qcohMonoidal hq B)}
    (adj : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B)
      (D := qcohMonoidal hq N) (isSymMonFunctor_pullback hq p)) S)
    {S' : underlyingQCat (qcohMonoidal hq N') ⟶ underlyingQCat (qcohMonoidal hq B')}
    (adj' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq B')
      (D := qcohMonoidal hq N') (isSymMonFunctor_pullback hq p')) S')
    {T : (QCoh N : SSet.{u + 1}) ⊗ (QCoh N : SSet.{u + 1}) ⟶ (QCoh N : SSet.{u + 1})}
    (hT : (qcohMonoidal hq N).IsTensorProduct T)
    {T' : (QCoh N' : SSet.{u + 1}) ⊗ (QCoh N' : SSet.{u + 1}) ⟶ (QCoh N' : SSet.{u + 1})}
    (hT' : (qcohMonoidal hq N').IsTensorProduct T')
    {K : (QCoh N : SSet.{u + 1}) _⦋0⦌} {K' : (QCoh N' : SSet.{u + 1}) _⦋0⦌}
    (hK : sheafClass K' = pullbackClass c (sheafClass K)) :
    InfinityCat.IsEquivalence (X := (QCoh A : SSet.{u + 1})) (Y := (QCoh B : SSet.{u + 1}))
        (underlyingPullback q ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ↔
      InfinityCat.IsEquivalence (X := (QCoh A' : SSet.{u + 1})) (Y := (QCoh B' : SSet.{u + 1}))
        (underlyingPullback q' ≫ (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) :=
  isEquivalence_pullbackKernel_iff hq q p q' p' a b c hqc hpc
    (isEquivalence_underlyingPullback_of_isIso hq a)
    (isEquivalence_underlyingPullback_of_isIso hq b)
    (isEquivalence_underlyingPullback_of_isIso hq c) adj adj' hT hT' hK

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The exchange of the factors of a product of prestacks is an isomorphism. -/
theorem isIso_prodSwap (X Y : Prestack k) : IsIso (prod.lift (prod.snd X Y) (prod.fst X Y)) := by
  refine ⟨prod.lift (prod.snd Y X) (prod.fst Y X), ?_, ?_⟩ <;> refine prod.hom_ext ?_ ?_ <;>
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp]

end LanglandsTheory

end
