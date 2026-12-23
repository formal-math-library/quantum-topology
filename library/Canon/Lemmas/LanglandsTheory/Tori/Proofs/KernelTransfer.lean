/-
Kernel functors carried along equivalences of the source and of the target.
-/
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TwistedKernel

/-!
# Transfer of kernel functors

If maps `π : W ⟶ V` and `u : A ⟶ D` are equivalences on sheaves, the functor of a line bundle on
`V × D` is an equivalence exactly when that of its pullback to `W × A` is: the second functor
corresponds to the first under the two pullbacks.  This is how the transform of a torus is moved
between the local systems of the torus and the products of those of its factors, and between the
moduli of torsors and the powers of the Picard stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `LanglandsTheory.Tori.isEquivalence_kernel_pullback_iff`: the transfer of a kernel functor.
* `LanglandsTheory.Tori.exists_isEquivalence_kernel_pullback`: an equivalence given by a kernel
  gives one by the pulled back kernel.
* `LanglandsTheory.Tori.isEquivalence_underlyingPullback_deRhamMap_of_inverse`: equivalent
  prestacks in groupoids have equivalent crystals, the maps fit for the transfer.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RK1
open LanglandsStatement LanglandsStatement.RankOne

noncomputable section

namespace LanglandsTheory.Tori

/-- A morphism of prestacks in groupoids with an inverse up to transformations gives an
equivalence of crystals. -/
theorem isEquivalence_underlyingPullback_deRhamMap_of_inverse {k : Type u} [CommRing k]
    [Algebra ℚ k] {Y Y' : ClassicalPrestack k} {F : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    {G : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (α : F.comp G ⟶ BasedFunctor.id Y.toBasedCategory)
    (β : G.comp F ⟶ BasedFunctor.id Y'.toBasedCategory) :
    InfinityCat.IsEquivalence (underlyingPullback (ClassicalPrestack.deRhamMap F)) := by
  have := quasicategory_qcoh (k := k) Y.deRham
  have := quasicategory_qcoh (k := k) Y'.deRham
  have hα := areNaturallyEquivalent_underlyingPullback_deRhamMap α
  have hβ := areNaturallyEquivalent_underlyingPullback_deRhamMap β
  rw [show ClassicalPrestack.deRhamMap (F.comp G) = ClassicalPrestack.deRhamMap F ≫
      ClassicalPrestack.deRhamMap G from rfl,
    show ClassicalPrestack.deRhamMap (BasedFunctor.id Y.toBasedCategory) = 𝟙 _ from rfl,
    underlyingPullback_comp, underlyingPullback_id] at hα
  rw [show ClassicalPrestack.deRhamMap (G.comp F) = ClassicalPrestack.deRhamMap G ≫
      ClassicalPrestack.deRhamMap F from rfl,
    show ClassicalPrestack.deRhamMap (BasedFunctor.id Y'.toBasedCategory) = 𝟙 _ from rfl,
    underlyingPullback_comp, underlyingPullback_id] at hβ
  exact ⟨quasicategory_qcoh _, quasicategory_qcoh _, _, hβ.symm, hα⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W V A D : Prestack k}
  (π : W ⟶ V) (hπ : InfinityCat.IsEquivalence (underlyingPullback π))
  (u : A ⟶ D) (hu : InfinityCat.IsEquivalence (underlyingPullback u))
  {S : underlyingQCat (qcohMonoidal hq (prod V D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
  (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq (prod V D)) (isSymMonFunctor_pullback hq (prod.snd V D))) S)
  {T : (QCoh (prod V D) : SSet.{u + 1}) ⊗ (QCoh (prod V D) : SSet.{u + 1}) ⟶
    (QCoh (prod V D) : SSet.{u + 1})} (hT : (qcohMonoidal hq (prod V D)).IsTensorProduct T)
  {K : (QCoh (prod V D) : SSet.{u + 1}) _⦋0⦌} (hK : IsLineBundle (prod V D) K)

include hq hπ hu adjS hT hK

/-- **Transfer of a kernel functor**: along maps of the source and of the target that are
equivalences on sheaves, the functor of the pulled back kernel is an equivalence if and only if
the functor of the kernel is. -/
theorem isEquivalence_kernel_pullback_iff (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V)
    {S' : underlyingQCat (qcohMonoidal hq (prod W A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS' : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (prod W A)) (isSymMonFunctor_pullback hq (prod.snd W A))) S')
    {T' : (QCoh (prod W A) : SSet.{u + 1}) ⊗ (QCoh (prod W A) : SSet.{u + 1}) ⟶
      (QCoh (prod W A) : SSet.{u + 1})} (hT' : (qcohMonoidal hq (prod W A)).IsTensorProduct T')
    (K' : (QCoh (prod W A) : SSet.{u + 1}) _⦋0⦌)
    (hK' : sheafClass K' = pullbackClass (prod.map π u) (sheafClass K)) :
    InfinityCat.IsEquivalence
        (underlyingPullback (prod.fst W A) ≫ (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) ↔
      InfinityCat.IsEquivalence
        (underlyingPullback (prod.fst V D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ V
  have := hQ A
  have h := areNaturallyEquivalent_kernel_restrict hq hW hV u π hπ adjS adjS' hT hT' hK K' hK'
  exact ⟨fun h' => hu.of_comp_right ((hπ.comp h').of_areNaturallyEquivalent h.symm),
    fun h' => hπ.of_comp_left ((h'.comp hu).of_areNaturallyEquivalent h)⟩

/-- An equivalence by a kernel on `V × D` gives one by the pulled back kernel on `W × A`. -/
theorem exists_isEquivalence_kernel_pullback (hW : IsPerfectArtinStack W)
    (hV : IsPerfectArtinStack V)
    (h : InfinityCat.IsEquivalence
      (underlyingPullback (prod.fst V D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)) :
    ∃ (K' : (QCoh (prod W A) : SSet.{u + 1}) _⦋0⦌), IsLineBundle (prod W A) K' ∧
      sheafClass K' = pullbackClass (prod.map π u) (sheafClass K) ∧
      ∃ (S' : underlyingQCat (qcohMonoidal hq (prod W A)) ⟶ underlyingQCat (qcohMonoidal hq A))
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
          (D := qcohMonoidal hq (prod W A)) (isSymMonFunctor_pullback hq (prod.snd W A))) S')
        (T' : (QCoh (prod W A) : SSet.{u + 1}) ⊗ (QCoh (prod W A) : SSet.{u + 1}) ⟶
          (QCoh (prod W A) : SSet.{u + 1})),
        (qcohMonoidal hq (prod W A)).IsTensorProduct T' ∧ InfinityCat.IsEquivalence
          (underlyingPullback (prod.fst W A) ≫ (lift (𝟙 _) (SSet.const K') ≫ T') ≫ S'.hom) := by
  obtain ⟨S', adjS', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW A
  obtain ⟨T', hT'⟩ := exists_tensorProduct (qcohMonoidal hq (prod W A))
  have hK' : sheafClass ((underlyingPullback (prod.map π u)).app (op ⦋0⦌) K) =
      pullbackClass (prod.map π u) (sheafClass K) := (pullbackClass_sheafClass _ _).symm
  exact ⟨_, hK.pullback _, hK', S', adjS', T', hT',
    (isEquivalence_kernel_pullback_iff hq π hπ u hu adjS hT hK hW hV adjS' hT' _ hK').2 h⟩

end LanglandsTheory.Tori

end
