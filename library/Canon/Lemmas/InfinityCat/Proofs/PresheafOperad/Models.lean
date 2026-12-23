import Canon.Lemmas.InfinityCat.BarContraction.Composite
import Canon.Lemmas.InfinityCat.PrLTensor.Proofs.Members
import Canon.Lemmas.InfinityCat.Proofs.PresheafOperad.Presheaves

/-!
# Presheaves with values in any model

The presentable infinity-categories have models one universe below, and these are unique up to
equivalence.  So presheaves, constructed with values in one model, have values in each of them.

## Main results

* `InfinityCat.exists_map_of_prLTensor`: models are unique.
* `InfinityCat.nonempty_presheafFunctor`: presheaves are a symmetric monoidal functor to any model.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {V V' : SSet.{w + 1}} {q : V ⟶ NFin.{w + 1}} {q' : V' ⟶ NFin.{w + 1}}
  {φ : SSet.uliftFunctor.{w + 2}.obj V ⟶ PrLTensor.{w, w + 1}}
  {φ' : SSet.uliftFunctor.{w + 2}.obj V' ⟶ PrLTensor.{w, w + 1}}

/-- **Models of the presentable infinity-categories are unique.** -/
theorem exists_map_of_prLTensor (hq : IsCoCartesianFibration q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift)
    (hq' : IsCoCartesianFibration q') (hφ' : IsEquivalence φ')
    (h' : φ' ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q' ≫ NFin.ofULift) :
    ∃ F : V ⟶ V', F ≫ q' = q ∧ (∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e)) ∧
      AreNaturallyEquivalentOver PrLTensor.proj φ (SSet.uliftFunctor.{w + 2}.map F ≫ φ') := by
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor hq hφ h
  obtain ⟨hs', hE'⟩ := isSymmetricMonoidal_ulift_of_prLTensor hq' hφ' h'
  have hr := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{w}
  obtain ⟨-, hc, -⟩ := CatTransfer.exists_inverse_preserving hs.isCoCartesianFibration
    hr.isCoCartesianFibration hE
  obtain ⟨-, -, g, hg, hgc, -, hgφ⟩ := CatTransfer.exists_inverse_preserving
    hs'.isCoCartesianFibration hr.isCoCartesianFibration hE'
  obtain ⟨F, hF⟩ := Ulift.fullyFaithful.{w + 2}.map_surjective (φ ≫ g)
  refine ⟨F, ?_, fun e he => ?_, ?_⟩
  · refine Ulift.fullyFaithful.{w + 2}.map_injective ?_
    have : Mono NFin.ofULift.{w + 1} := inferInstanceAs (Mono NFin.uliftIso.{w + 2, w + 1}.hom)
    rw [← cancel_mono NFin.ofULift.{w + 1}, CategoryTheory.Functor.map_comp, hF, Category.assoc,
      Category.assoc, hg, h]
  · refine (isCoCartesianEdge_ulift_comp_iff q' NFin.uliftIso.{w + 2, w + 1} _).1 ?_
    have := hgc _ (hc _ ((isCoCartesianEdge_ulift_comp_iff q NFin.uliftIso.{w + 2, w + 1} e).2 he))
    exact (congrArg (IsCoCartesianEdge _)
      (congrArg (fun f => f.app (op ⦋1⦌) (ULift.up e)) hF)).mpr this
  · rw [hF, Category.assoc]
    have := CatTransfer.areNaturallyEquivalentOver_comp_left φ hgφ
    rw [Category.comp_id] at this
    exact CatTransfer.areNaturallyEquivalentOver_symm hr.isCoCartesianFibration this

/-- **Presheaves with values in one model give presheaves with values in another.** -/
theorem PresheafFunctor.nonempty_of_map (P : PresheafFunctor q φ) (F : V ⟶ V') (hF : F ≫ q' = q)
    (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (F.app _ e))
    (h : AreNaturallyEquivalentOver PrLTensor.proj φ (SSet.uliftFunctor.{w + 2}.map F ≫ φ')) :
    Nonempty (PresheafFunctor q' φ') := by
  have := CatInftyTimes.isCoCartesianFibration_proj.{w + 1}.1
  obtain ⟨-, c, hc₀, hc₁, hcp, hcf⟩ := CatTransfer.areNaturallyEquivalentOver_comp_right
    (r := CatInftyTimes.proj.{w + 1}) PrLTensor.inclusion.{w, w + 1} rfl
    (CatTransfer.areNaturallyEquivalentOver_comp_left (SSet.uliftFunctor.{w + 2}.map P.functor) h)
  obtain ⟨b, hb₀, hb₁, hbp, hb⟩ := exists_composite_triangles (q := CatInftyTimes.proj.{w + 1})
    P.yoneda c (P.ι₁_yoneda.trans hc₀.symm) (hcp.trans (by
      rw [← Category.assoc ι₁, P.ι₁_yoneda,
        Category.assoc (SSet.uliftFunctor.{w + 2}.map P.functor)]))
  refine ⟨{
    functor := P.functor ≫ F
    functor_proj := by rw [Category.assoc, hF, P.functor_proj]
    isCoCartesianEdge e he := hc _ (P.isCoCartesianEdge e he)
    yoneda := b
    ι₀_yoneda := hb₀.trans P.ι₀_yoneda
    ι₁_yoneda := hb₁.trans (hc₁.trans ?_)
    yoneda_proj := hbp.trans P.yoneda_proj
    isFreeCocompletion X := ?_ }⟩
  · rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
  · obtain ⟨Y, j, hj, hf⟩ := P.isFreeCocompletion X
    obtain ⟨t, ht₂, ht₀, ht₁, htq⟩ := hb (ULift.up (CoherentNerve.vertexOf X))
    obtain ⟨e, he, hi⟩ := hcf (ULift.up (CoherentNerve.vertexOf X))
    have hs : (((SSet.uliftFunctor.{w + 2}.map P.functor ≫ φ) ≫ PrLTensor.inclusion.{w, w + 1}) ≫
        CatInftyTimes.proj.{w + 1}).app (op ⦋0⦌) (ULift.up (CoherentNerve.vertexOf X)) =
          NFin.pt.{w + 2} X.card := by
      refine (congrArg (fun f => (f ≫ CatInftyTimes.proj.{w + 1}).app (op ⦋0⦌)
        (ULift.up (CoherentNerve.vertexOf X))) P.ι₁_yoneda.symm).trans ?_
      refine (congrArg (fun f => (ι₁ ≫ f).app (op ⦋0⦌)
        (ULift.up (CoherentNerve.vertexOf X))) P.yoneda_proj).trans ?_
      exact ComposableArrows.ext₀ rfl
    have ht : t ∈ (fibre CatInftyTimes.proj.{w + 1} (NFin.pt.{w + 2} X.card)).obj (op ⦋2⦌) := by
      have h : CatInftyTimes.proj.{w + 1}.app _ (SSet.yonedaEquiv (lift (SSet.const
          (ULift.up (CoherentNerve.vertexOf X))) (𝟙 Δ[1]) ≫ P.yoneda)) =
            NFin.{w + 2}.σ 0 (NFin.pt.{w + 2} X.card) := by
        refine (yonedaEquiv_comp _ _).symm.trans ?_
        rw [Category.assoc, P.yoneda_proj]
        exact (component_fst_comp _ _).trans
          (congrArg (NFin.{w + 2}.σ 0) (ComposableArrows.ext₀ rfl))
      exact (congrArg (· ∈ (SSet.Subcomplex.ofSimplex (NFin.pt.{w + 2} X.card)).obj (op ⦋2⦌))
        (htq.trans (congrArg (NFin.{w + 2}.σ 1) h))).mpr
          ((SSet.Subcomplex.ofSimplex _).map (SimplexCategory.σ 1).op
            ((SSet.Subcomplex.ofSimplex _).map (SimplexCategory.σ 0).op
              (SSet.Subcomplex.mem_ofSimplex_obj _)))
    revert e
    rw [hs]
    intro e he hi
    obtain ⟨Z, k, g, hg, hk, hδ⟩ := CatInftyTimes.exists_homOfMembers_of_triangle
      (X := (CatFamily.uliftObj.{w + 1} X).2) j ht (ht₂.trans hj) (he.trans ht₀.symm) hi
    exact ⟨Z, k, ht₁.symm.trans hδ, fun i => ((hf i).comp_right (hg i)).congr (hk i)⟩

/-- **Presheaves are a symmetric monoidal functor** from small infinity-categories, with their
products, to any model of the presentable infinity-categories. -/
theorem nonempty_presheafFunctor (hq : IsCoCartesianFibration q) (hφ : IsEquivalence φ)
    (h : φ ≫ PrLTensor.proj = SSet.uliftFunctor.{w + 2}.map q ≫ NFin.ofULift) :
    Nonempty (PresheafFunctor q φ) := by
  obtain ⟨J, o, hi, ho⟩ := exists_presentable_representatives.{w}
  obtain ⟨hs, hE⟩ := PrLTensorOf.isSymmetricMonoidal_and_isEquivalence hi ho
  obtain ⟨P⟩ := PrLTensorOf.nonempty_presheafFunctor (o := o) fun C _ => by
    obtain ⟨X, y, hy⟩ := exists_isFreeCocompletion C
    obtain ⟨j, f, hf⟩ := ho X
    obtain ⟨_, _, g, h₁, h₂⟩ := id hf
    exact ⟨j, y ≫ g, hy.comp_right ⟨‹_›, ‹_›, f, h₂.symm, h₁.symm⟩⟩
  obtain ⟨F, hF, hc, hFφ⟩ := exists_map_of_prLTensor hs.isCoCartesianFibration hE
    (PrLTensorOf.inclusion_proj o) hq hφ h
  exact P.nonempty_of_map F hF hc hFφ

end InfinityCat
