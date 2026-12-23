import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence

/-!
# Left adjoints onto a full subcategory

If the values of a functor `G` on a full subcategory `T` of its source exhaust the target up to
equivalence and `G` does not change the mapping spaces out of objects of `T`, then `G` has a fully
faithful left adjoint, with essential image `T`.

## Main results

* `InfinityCat.exists_isLeftAdjoint_of_essSurj_of_forall_mem`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- **Left adjoints onto a full subcategory.**  A functor that is essentially surjective on a full
subcategory closed under equivalence, and a homotopy equivalence on the mapping spaces out of it,
has a fully faithful left adjoint with that essential image. -/
theorem exists_isLeftAdjoint_of_essSurj_of_forall_mem {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] (G : C ⟶ D) (T : Set (C _⦋0⦌))
    (hT : ∀ {a b : C _⦋0⦌} (e : Edge a b), IsInvertibleEdge e → a ∈ T → b ∈ T)
    (hsurj : ∀ d : D _⦋0⦌, ∃ t ∈ T, ∃ e : Edge (G.app _ t) d, IsInvertibleEdge e)
    (hff : ∀ t ∈ T, ∀ M : C _⦋0⦌,
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap G t M)) :
    ∃ L : D ⟶ C, IsLeftAdjoint L G ∧ IsFullyFaithful L ∧
      essentialImage L = fullSubcomplex C T := by
  let i := (fullSubcomplex C T).ι
  have hmem : ∀ x, i.app _ x ∈ T := fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hi := isFullyFaithful_fullSubcomplex_ι T
  have hE : IsEquivalence (i ≫ G) := by
    refine isEquivalence_of_isFullyFaithful_of_essSurj (isFullyFaithful_iff.2 fun x y => ?_)
      fun d => ?_
    · rw [mapSpaceMap_comp]
      exact MapSpace.isHomotopyEquivalence_comp (isFullyFaithful_iff.1 hi x y) (hff _ (hmem x) _)
    · obtain ⟨t, ht, e, he⟩ := hsurj d
      exact ⟨⟨t, (vertex_mem_fullSubcomplex_iff _).2 ht⟩, e, he⟩
  obtain ⟨-, -, Ψ, hη, hε⟩ := id hE
  obtain ⟨h, h₀, h₁, hh⟩ := hε.symm
  have hΨ : IsEquivalence Ψ := IsEquivalence.of_comp_right hE
    ((isEquivalence_of_isIso (𝟙 D)).of_areNaturallyEquivalent hε.symm)
  refine ⟨Ψ ≫ i, ⟨h, h₀, by rw [h₁, Category.assoc], fun x => ?_⟩,
    isFullyFaithful_comp_of_quasicategory hΨ.isFullyFaithful_mapSpace hi, ?_⟩
  · let e : Edge x (G.app _ ((Ψ ≫ i).app _ x)) := Edge.mk
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))
      ((δ_one_component _ _).trans (congrArg (fun f : D ⟶ D => f.app _ x) h₀))
      ((δ_zero_component _ _).trans (congrArg (fun f : D ⟶ D => f.app _ x) h₁))
    refine ⟨e, rfl, IsUniversalArrow.comp_left (f := e) ?_
      (isUniversalArrow_id_of_isHomotopyEquivalence G (hff _ (hmem _))) ?_⟩
    · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hh x)
    · exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D)
        (G.app _ ((Ψ ≫ i).app _ x)))).trans (Category.comp_id _)
  · refine congrArg (fullSubcomplex C) (Set.ext fun x => ⟨fun ⟨d, f, hf⟩ => ?_, fun hx => ?_⟩)
    · exact hT f hf (hmem _)
    · obtain ⟨k, k₀, k₁, hk⟩ := hη.symm
      let t : (fullSubcomplex C T : SSet.{u}) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
      let f : Edge (Ψ.app _ (G.app _ x)) t := Edge.mk
        (yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ k))
        ((δ_one_component _ _).trans
          (congrArg (fun m : (fullSubcomplex C T : SSet.{u}) ⟶ _ => m.app _ t) k₀))
        ((δ_zero_component _ _).trans
          (congrArg (fun m : (fullSubcomplex C T : SSet.{u}) ⟶ _ => m.app _ t) k₁))
      have hf : IsInvertibleEdge f :=
        isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hk t)
      exact ⟨G.app _ x, f.map i, hf.map i⟩

end InfinityCat
