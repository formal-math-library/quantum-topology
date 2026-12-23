import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.Operators.KernelSquare
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange

/-!
# The kernel functors commute with forgetting the connection

Let `u : A ⟶ D` be any map and `π : W ⟶ V` a map of perfect Artin stacks, and let a kernel on
`W × D` restrict on `W × A` to the pullback of a dualisable kernel on `V × A`.  Then the functor
of the kernel from `QCoh(W)` to `QCoh(D)`, followed by pullback along `u`, is pushforward along
`π` followed by the functor of the kernel on `V × A`.

For `A` an abelian variety, `D` its de Rham prestack, `V` the dual variety and `W` the moduli of
line bundles with connection this says that the transform of D-modules and that of sheaves commute
with the two forgetful functors.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.

## Main results

* `DerivedGeometry.Prestack.areNaturallyEquivalent_kernel_forgetful`: the square.
* `DerivedGeometry.Prestack.exists_iso_kernel_forgetful`: the invertible cell, when the functor of
  the kernel on `V × A` is an equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W V A D : Prestack k}

include hq in
/-- **The forgetful square**: the functor of `K` followed by pullback along `u` is pushforward
along `π` followed by the functor of `K₀`, when the two kernels agree on `W × A`. -/
theorem areNaturallyEquivalent_kernel_forgetful (hW : IsPerfectArtinStack W)
    (hV : IsPerfectArtinStack V) (u : A ⟶ D) (π : W ⟶ V)
    {S : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S)
    {S₀ : underlyingQCat (qcohMonoidal hq (prod V A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (prod V A)) (isSymMonFunctor_pullback hq (prod.snd V A))) S₀)
    {P : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adjP : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P)
    {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
      (QCoh (prod W D) : SSet.{u + 1})} (hT : (qcohMonoidal hq (prod W D)).IsTensorProduct T)
    {T₀ : (QCoh (prod V A) : SSet.{u + 1}) ⊗ (QCoh (prod V A) : SSet.{u + 1}) ⟶
      (QCoh (prod V A) : SSet.{u + 1})} (hT₀ : (qcohMonoidal hq (prod V A)).IsTensorProduct T₀)
    (K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌) {K₀ : (QCoh (prod V A) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : IsDualisable (qcohProj (prod V A)) K₀)
    (e : Edge ((underlyingPullback (prod.map (𝟙 W) u)).app _ K)
      ((underlyingPullback (prod.map π (𝟙 A))).app _ K₀))
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalent
      ((underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom) ≫
        underlyingPullback u)
      (P.hom ≫ underlyingPullback (prod.fst V A) ≫
        (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom) := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  obtain ⟨S₁, adjS₁, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW A
  obtain ⟨P', ⟨adjP'⟩, hp⟩ := exists_pushforward_prodMap hq hW hV π A adjP
  obtain ⟨T₁, hT₁⟩ := (qcohMonoidal hq (prod W A)).exists_isTensorProduct_of_isPresentable
  have := hQ (prod W A)
  refine Operators.areNaturallyEquivalent_kernel_square
    (A := qcohMonoidal hq W) (V := qcohMonoidal hq V) (W := qcohMonoidal hq (prod W D))
    (W₁ := qcohMonoidal hq (prod W A)) (W₀ := qcohMonoidal hq (prod V A))
    (E := qcohMonoidal hq D) (E' := qcohMonoidal hq A)
    (isSymMonFunctor_pullback hq (prod.map (𝟙 W) u))
    (isSymMonFunctor_pullback hq (prod.map π (𝟙 A)))
    (isSymMonFunctor_pullback hq (prod.snd V A)) (isSymMonFunctor_pullback hq (prod.snd W A))
    (q := ObjectProperty.homMk (underlyingPullback (prod.fst W D)))
    (q₁ := ObjectProperty.homMk (underlyingPullback (prod.fst W A)))
    (q₀ := ObjectProperty.homMk (underlyingPullback (prod.fst V A)))
    (r := ObjectProperty.homMk (underlyingPullback u))
    adjS₁ adjS₀ adjP' ?_ ?_ (areNaturallyEquivalent_pullback_prodSnd hq hW u adjS adjS₁)
    hp.symm hT hT₁ hT₀ K hK₀ e he
  · change AreNaturallyEquivalent
      (underlyingPullback (prod.fst W D) ≫ underlyingPullback (prod.map (𝟙 W) u))
      (underlyingPullback (prod.fst W A))
    rw [← underlyingPullback_comp, prod.map_fst, Category.comp_id]
    exact areNaturallyEquivalent_refl _
  · change AreNaturallyEquivalent
      (underlyingPullback (prod.snd V A) ≫ underlyingPullback (prod.map π (𝟙 A)))
      (underlyingPullback (prod.snd W A))
    rw [← underlyingPullback_comp, prod.map_snd, Category.comp_id]
    exact areNaturallyEquivalent_refl _

include hq in
/-- When the functor of `K₀` is an equivalence, pushforward along `π` is the functor of `K`
followed by pullback along `u` and an equivalence from `QCoh(A)` to `QCoh(V)`. -/
theorem exists_iso_kernel_forgetful (hW : IsPerfectArtinStack W) (hV : IsPerfectArtinStack V)
    (u : A ⟶ D) (π : W ⟶ V)
    {S : underlyingQCat (qcohMonoidal hq (prod W D)) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq (prod W D)) (isSymMonFunctor_pullback hq (prod.snd W D))) S)
    {S₀ : underlyingQCat (qcohMonoidal hq (prod V A)) ⟶ underlyingQCat (qcohMonoidal hq A)}
    (adjS₀ : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq A)
      (D := qcohMonoidal hq (prod V A)) (isSymMonFunctor_pullback hq (prod.snd V A))) S₀)
    {P : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq V)}
    (adjP : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
      (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P)
    {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
      (QCoh (prod W D) : SSet.{u + 1})} (hT : (qcohMonoidal hq (prod W D)).IsTensorProduct T)
    {T₀ : (QCoh (prod V A) : SSet.{u + 1}) ⊗ (QCoh (prod V A) : SSet.{u + 1}) ⟶
      (QCoh (prod V A) : SSet.{u + 1})} (hT₀ : (qcohMonoidal hq (prod V A)).IsTensorProduct T₀)
    (K : (QCoh (prod W D) : SSet.{u + 1}) _⦋0⦌) {K₀ : (QCoh (prod V A) : SSet.{u + 1}) _⦋0⦌}
    (hK₀ : IsDualisable (qcohProj (prod V A)) K₀)
    (e : Edge ((underlyingPullback (prod.map (𝟙 W) u)).app _ K)
      ((underlyingPullback (prod.map π (𝟙 A))).app _ K₀))
    (he : IsInvertibleEdge e)
    {l : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (hl : AreNaturallyEquivalent l.hom
      (underlyingPullback (prod.fst W D) ≫ (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom))
    (hF : InfinityCat.IsEquivalence (X := (QCoh V : SSet.{u + 1})) (Y := (QCoh A : SSet.{u + 1}))
      (underlyingPullback (prod.fst V A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom)) :
    ∃ G : underlyingQCat (qcohMonoidal hq A) ⟶ underlyingQCat (qcohMonoidal hq V),
      InfinityCat.IsEquivalence G.hom ∧
        Nonempty (P ≫ 𝟙 _ ≅ l ≫ (underlyingFunctor (C := qcohMonoidal hq D)
          (D := qcohMonoidal hq A) (isSymMonFunctor_pullback hq u)) ≫ G) := by
  obtain ⟨hV₀, hA₀, G, h₁, h₂⟩ := id hF
  have := hV₀
  have := hA₀
  refine ⟨ObjectProperty.homMk G, ⟨hA₀, hV₀, _, h₂.symm, h₁.symm⟩,
    nonempty_iso_of_areNaturallyEquivalent (f := P ≫ 𝟙 _) ?_⟩
  have hsq := (((hl.comp_right (underlyingPullback u)).trans
    (areNaturallyEquivalent_kernel_forgetful hq hW hV u π adjS adjS₀ adjP hT hT₀ K hK₀ e he))
      ).comp_right G
  have h₃ := h₁.comp_left P.hom
  change AreNaturallyEquivalent (P.hom ≫ 𝟙 _) (l.hom ≫ underlyingPullback u ≫ G)
  refine h₃.trans (AreNaturallyEquivalent.symm ?_)
  simpa only [Category.assoc] using hsq

end DerivedGeometry.Prestack

end
