import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.IntegralTransform.BaseChange.Descent
import Canon.Lemmas.IntegralTransform.FreeComparison
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ForgetfulSquare
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductPresentable

/-!
# The transform of an abelian variety with connections is an equivalence

Let `u : A ⟶ D` be a map and `π : W ⟶ V` a map of perfect Artin stacks, for instance an abelian
variety with the map to its de Rham prestack, and the universal extension over the dual variety.
If the functor of the kernel on `V × A` is an equivalence, pullback along `u` and pushforward
along `π` are conservative right adjoints, and the mate of the forgetful square is invertible at
a detecting family of sheaves on `V`, then the functor of the kernel on `W × D` is an
equivalence.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1; Rothstein, *Sheaves
with connection on abelian varieties*, Theorem 4.5.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_kernel_of_forgetful`: the transform is an equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace DerivedGeometry.Prestack

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {W V A D : Prestack k}

include hq in
/-- **The transform is an equivalence.**  The functor of `K` from the sheaves on `W` to those on
`D` is an equivalence when the functor of `K₀` is one, both forgetful functors are conservative
right adjoints, and the mate of the forgetful square is invertible at a detecting family of
sheaves on `V`; by `TwoCells.isIso_whiskerLeft_pointMap_mate_of_bijective` this is one universal
morphism for each member of the family. -/
theorem isEquivalence_kernel_of_forgetful (hW : IsPerfectArtinStack W)
    (hV : IsPerfectArtinStack V) (u : A ⟶ D) (π : W ⟶ V)
    {hW₀ : Quasicategory (QCoh W : SSet.{u + 1})}
    (hWp : InfinityCat.IsPresentable.{u} (QCoh W : SSet.{u + 1}))
    {hD₀ : Quasicategory (QCoh D : SSet.{u + 1})}
    (hDp : InfinityCat.IsPresentable.{u} (QCoh D : SSet.{u + 1}))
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
      (underlyingPullback (prod.fst V A) ≫ (lift (𝟙 _) (SSet.const K₀) ≫ T₀) ≫ S₀.hom))
    (hu : IsConservative (underlyingPullback u))
    {uL : underlyingQCat (qcohMonoidal hq A) ⟶ underlyingQCat (qcohMonoidal hq D)}
    (adju : InfinityCat.Adjunction uL (underlyingFunctor (C := qcohMonoidal hq D)
      (D := qcohMonoidal hq A) (isSymMonFunctor_pullback hq u)))
    (hπ : IsConservative P.hom) {gen : Set ((underlyingQCat (qcohMonoidal hq V)).obj _⦋0⦌)}
    (hgen : ∀ ⦃a b : ((truncation 2).obj (underlyingQCat (qcohMonoidal hq V)).obj).HomotopyCategory⦄
      (e : a ⟶ b), (∀ x ∈ gen, Function.Bijective
        fun s : SSet.Truncated.HomotopyCategory.mk x ⟶ a => s ≫ e) → IsIso e)
    (hmate : ∀ (a : Bicategory.Adjunction (underlyingFunctor (C := qcohMonoidal hq V)
        (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq π)) P)
      (G : underlyingQCat (qcohMonoidal hq A) ⟶ underlyingQCat (qcohMonoidal hq V))
      (f' : underlyingQCat (qcohMonoidal hq V) ⟶ underlyingQCat (qcohMonoidal hq D))
      (a' : Bicategory.Adjunction f' (underlyingFunctor (C := qcohMonoidal hq D)
        (D := qcohMonoidal hq A) (isSymMonFunctor_pullback hq u) ≫ G))
      (γ : P ≫ 𝟙 _ ⟶ l ≫ (underlyingFunctor (C := qcohMonoidal hq D)
        (D := qcohMonoidal hq A) (isSymMonFunctor_pullback hq u)) ≫ G),
      InfinityCat.IsEquivalence G.hom → IsIso γ → ∀ x ∈ gen, IsIso (Bicategory.whiskerLeft
        (TwoCells.pointMap x) ((Bicategory.mateEquiv a a').symm γ))) :
    InfinityCat.IsEquivalence l.hom := by
  have hQ : ∀ Z : Prestack k, Quasicategory (QCoh Z : SSet.{u + 1}) :=
    fun Z => (underlyingQCat (qcohMonoidal hq Z)).property
  have := hQ V; have := hQ A; have := hQ (prod W D)
  have hcol : ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
      HasColimitsOfShape K (QCoh D : SSet.{u + 1}) := fun K hK => hDp.hasColimitsOfShape hK
  have hpb : ∀ {X Y : Prestack k} (f : X ⟶ Y),
      SSet.PreservesSmallColimits.{u} (underlyingPullback f) := fun f =>
    preservesSmallColimits_underlyingPullback_field f
  -- the comparison has a right adjoint
  have hlc : SSet.PreservesSmallColimits.{u} l.hom := by
    obtain ⟨S', adjS', hS'⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
    refine preservesSmallColimits_of_areNaturallyEquivalent hcol ?_
      ((hl.trans ((adjS.areNaturallyEquivalent_right adjS'
          (areNaturallyEquivalent_refl _)).comp_left
        (underlyingPullback (prod.fst W D) ≫ lift (𝟙 _) (SSet.const K) ≫ T))).symm)
    refine (preservesSmallColimits_iff _).2 fun J hJ c x hc => ?_
    have h₁ := (preservesSmallColimits_iff _).1 (hpb (prod.fst W D)) J hJ c x hc
    have h₂ := (preservesSmallColimits_iff _).1
      ((preservesColimitsInEachVariable_qcoh_of_field hq (prod W D) hT).1 K) J hJ _ _ h₁
    have h₃ := (preservesSmallColimits_iff _).1 hS' J hJ _ _ h₂
    simp only [Category.assoc] at h₃ ⊢
    exact h₃
  obtain ⟨r, ⟨adjr⟩⟩ := exists_adjunction_of_overObjects l fun d =>
    exists_isStronglyFinal_overObjects hWp (hasSmallFillers_of_locallySmall hDp.2.1) l.hom
      ((preservesSmallColimits_iff _).1 hlc) d
  obtain ⟨adjr⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjr⟩
  obtain ⟨a⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjP⟩
  obtain ⟨au⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adju⟩
  obtain ⟨G, hG, ⟨γ⟩⟩ := exists_iso_kernel_forgetful hq hW hV u π adjS adjS₀ adjP hT hT₀ K hK₀ e he
    hl hF
  obtain ⟨F, -, ⟨aG⟩, -⟩ := exists_adjoints_of_isEquivalence hG
  let a' := aG.comp au
  exact TwoCells.isEquivalence_of_forgetful adjr a a' γ.hom gen hgen (fun _ _ s hs => hπ s hs)
    (fun _ _ s hs => hu s ((isInvertibleEdge_iff_edge _).2
      (hG.isInvertibleEdge_of_app ((isInvertibleEdge_iff_edge _).1 hs))))
    (hmate a G _ a' γ.hom hG inferInstance)

end DerivedGeometry.Prestack

end
