/-
Separable monads on objects of a linear Gray category split in its completion.
-/
import Canon.Lemmas.HigherFusion.Suspension.CompletionEssSurj
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Dense

/-!
# Separable monads in the completion

* `FurtherProofs.GrayCategories.exists_monadSplitting_completion`: the separable monads of the
  completion on the objects of the linear Gray category split.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

/-- If the images of the separable monads on an object split, and a pseudofunctor is an equivalence
on the endomorphisms of this object, then the separable monads on the value split. -/
theorem exists_splitsThrough_of_map {M D : Type*} [Bicategory M] [Bicategory D] (G : M ⥤ᵖ D)
    {x : M} [(G.mapFunctor x x).IsEquivalence]
    (h : ∀ (q : x ⟶ x) [MonObj q], IsSeparableMonad q →
      ∃ c, SplitsThrough (G.map q) (mapMul G (monadMul q)) c)
    (p : G.obj x ⟶ G.obj x) [MonObj p] (hp : IsSeparableMonad p) :
    ∃ c, SplitsThrough p (monadMul p) c := by
  let q := (G.mapFunctor x x).objPreimage p
  let e : G.map q ≅ p := (G.mapFunctor x x).objObjPreimageIso _
  let _ : MonObj (G.map q) := MonObj.ofIso (C := EndMonoidal (G.obj x)) e.symm
  have hμ : monadMul p ≫ e.inv = e.inv ▷ p ≫ G.map q ◁ e.inv ≫ monadMul (G.map q) := by
    change _ = _ ≫ _ ≫ (MonoidalCategoryStruct.tensorHom (C := EndMonoidal (G.obj x)) e.hom e.hom ≫
      monadMul p ≫ e.inv)
    rw [show MonoidalCategoryStruct.tensorHom (C := EndMonoidal (G.obj x)) e.hom e.hom =
      e.hom ▷ G.map q ≫ p ◁ e.hom from MonoidalCategory.tensorHom_def _ _]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  obtain ⟨c, h₁, h₂, h₃⟩ := hp
  obtain ⟨_, hq, hmul⟩ := Reduction.exists_monad_preimage G q
    (isSeparableMonad_of_iso e.symm (monadMul p) c hμ h₁ h₂ h₃)
  obtain ⟨c, hc⟩ := h q hq
  refine ⟨c, hc.of_iso e ?_⟩
  rw [hmul, ← Iso.eq_comp_inv, Category.assoc, Category.assoc, hμ]
  simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, whisker_exchange_assoc]

variable {k : Type w} [Field k] {ι : Type}

/-- The separable monads of the completion on the objects of the linear Gray category split. -/
theorem exists_monadSplitting_completion (D : LinearGrayCat.{w, u} k ι) {i j : ι} (x : D.hom i j)
    (p : (completionInclusion.app D).obj i j x ⟶ (completionInclusion.app D).obj i j x)
    [M : MonObj p] (hp : IsSeparableMonad p) :
    ∃ (y : (completion.obj D).hom i j) (l : (completionInclusion.app D).obj i j x ⟶ y)
      (r : y ⟶ (completionInclusion.app D).obj i j x) (S : MonadSplitting p l r),
        IsSplitEpi S.adj.counit := by
  let B := (Summand.functor.obj D).hom i j
  let G₁ := ShortProofs.WeakEquivalence.toPseudofunctor (Splitting.wholeFun B)
  let G₂ := ShortProofs.WeakEquivalence.toPseudofunctor
    (Summand.wholeFun (Splitting.core B).toTwoCat)
  let x' : B := Summand.whole x
  have : ((G₁.comp G₂).mapFunctor x' x').IsEquivalence :=
    (((Splitting.isDenseEmbedding_inclusion (Summand.functor.obj D)).comp
      (Summand.isDenseEmbedding_inclusion _)).isWeakEquivalence fun _ _ x y =>
        Summand.isIdempotentComplete x y).isEquivalence i j x' x'
  have h := exists_splitsThrough_of_map (G₁.comp G₂) (x := x') fun q _ hq =>
    ⟨_, (mapMul_comp G₁ G₂ (monadMul q)).symm ▸ (Splitting.splitsThrough_ofMonad q hq).map G₂⟩
  obtain ⟨y, hy⟩ := @h p M hp
  exact ⟨y, exists_monadSplitting_of_splitsThrough p hy⟩

end FurtherProofs.GrayCategories
