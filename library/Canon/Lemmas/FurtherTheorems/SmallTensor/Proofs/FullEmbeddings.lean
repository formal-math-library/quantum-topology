import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Lemmas.FoundationalLemmas.CatInftyStar.Quasicategory
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.Balanced

/-!
# Exact functors and full embeddings

A full embedding that is exact reflects exactness: a functor of one variable, or a balanced functor
out of a family of infinity-categories, is exact exactly when its composite with the embedding is.

## Main results

* `FurtherTheorems.SmallTensor.isEquivalenceBetween_of_isFullEmbedding`: full embeddings on parts.
* `FurtherTheorems.SmallTensor.isRightExact_comp_isFullEmbedding_iff`: functors of one variable.
* `FurtherTheorems.SmallTensor.mem_balancedWithin_comp_iff`: balanced functors.
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre)

noncomputable section

namespace FurtherTheorems.SmallTensor

/-- Naturally equivalent functors restrict to equivalences between the same parts. -/
theorem isEquivalenceBetween_of_areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) {S : Set (X _⦋0⦌)}
    {T : Set (Y _⦋0⦌)} (hT : ∀ a b, Y.VertexIso a b → a ∈ T → b ∈ T)
    (hF : IsEquivalenceBetween F S T) : IsEquivalenceBetween G S T := by
  obtain ⟨F', hF', e⟩ := hF
  have hG : ∀ x ∈ S, G.app _ x ∈ T := fun x hx =>
    hT _ _ (vertexIso_app_of_areNaturallyEquivalent h x)
      (SatakeTheory.app_mem_of_isEquivalenceBetween ⟨F', hF', e⟩ hx)
  let G' : (InfinityCat.fullSubcomplex X S : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y T : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex X S).ι ≫ G) (range_le_fullSubcomplex _ fun x =>
      hG _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hG' : G' ≫ (InfinityCat.fullSubcomplex Y T).ι = (InfinityCat.fullSubcomplex X S).ι ≫ G :=
    Subcomplex.lift_ι _ _
  refine ⟨G', hG', e.of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_)⟩
  rw [hF', hG']
  exact h.comp_left _

/-- A full embedding restricts to an equivalence between a part and its essential image. -/
theorem isEquivalenceBetween_of_isFullEmbedding {Y Z : SSet.{w + 1}} {F : Y ⟶ Z}
    (hF : IsFullEmbedding F) {A : Set (Y _⦋0⦌)} {B : Set (Z _⦋0⦌)}
    (hAB : ∀ x, x ∈ A ↔ F.app _ x ∈ B) (hB : ∀ a b, Z.VertexIso a b → a ∈ B → b ∈ B) :
    IsEquivalenceBetween F A {z | z ∈ B ∧ z ∈ imageClosure F} := by
  obtain ⟨G, hG, e⟩ := exists_isEquivalence_restrict_of_iff hF (P := A)
    (Q := {y | y.1 ∈ {z | z ∈ B ∧ z ∈ imageClosure F}})
    (fun x => (hAB x).trans ⟨fun h => ⟨h, app_mem_imageClosure F x⟩, fun h => h.1⟩)
    fun a b hab ha => ⟨hB _ _ (nonempty_hoIso_map (InfinityCat.fullSubcomplex Z _).ι hab) ha.1,
      (vertex_mem_fullSubcomplex_iff _).1 b.2⟩
  obtain ⟨Ψ, hΨ⟩ := exists_iso_fullSubcomplex_subtype
    (show ∀ z ∈ {z | z ∈ B ∧ z ∈ imageClosure F}, z ∈ imageClosure F from fun z hz => hz.2)
  refine ⟨G ≫ Ψ.inv, ?_, ?_⟩
  · rw [← hΨ, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hG, toImageClosure_ι]
  · have := e.2.1
    have := quasicategory_of_iso Ψ.symm
    exact e.comp (isEquivalence_of_isIso Ψ.inv)

section

variable {D E X : SSet.{u}} [Quasicategory D] [Quasicategory E] [Quasicategory X] {f : E ⟶ X}

/-- A functor is right exact if its composite with a full embedding is. -/
theorem isRightExact_of_comp_isFullEmbedding (hf : IsFullEmbedding f) {G : D ⟶ E}
    (h : SSet.IsRightExact (G ≫ f)) : SSet.IsRightExact G := by
  rw [isRightExact_iff_isColimitCocone] at h ⊢
  intro K _ c x hc
  have h' := h K c x hc
  refine (IsEquivalence.isColimitCocone_comp_iff hf (h := c ≫ G)
    (by rw [← Category.assoc, hc.1, SSet.const_comp])).1
    (isColimitCocone_of_comp_fullSubcomplex_ι _ _ ?_)
  rwa [Category.assoc, Category.assoc, toImageClosure_ι]

/-- A functor is right exact exactly when its composite with a right exact full embedding is. -/
theorem isRightExact_comp_isFullEmbedding_iff (hf : IsFullEmbedding f) (hfx : SSet.IsRightExact f)
    {G : D ⟶ E} : SSet.IsRightExact (G ≫ f) ↔ SSet.IsRightExact G :=
  ⟨isRightExact_of_comp_isFullEmbedding hf, fun h => isRightExact_comp h hfx⟩

/-- Maps whose composites with a full embedding are equivalent are equivalent. -/
theorem areNaturallyEquivalent_of_comp_isFullEmbedding (hf : IsFullEmbedding f) {K : SSet.{u}}
    {F G : K ⟶ E} (h : AreNaturallyEquivalent (F ≫ f) (G ≫ f)) : AreNaturallyEquivalent F G := by
  rw [areNaturallyEquivalent_iff_natEquiv] at h ⊢
  refine (hf.ihom_map K).vertexIso_of_app (a := diagramVertex F) (b := diagramVertex G) ?_
  rwa [ihom_map_app_diagramVertex, ihom_map_app_diagramVertex]

end

section

variable {S Y U V E X : SSet.{u}} [Quasicategory U] [Quasicategory V] [Quasicategory E]
  [Quasicategory X] {f : E ⟶ X} {q : Y ⟶ S} {s₀ : S _⦋0⦌}
  {e : (fibre q s₀ : SSet.{u}) ⟶ U ⊗ V}

/-- A balanced functor that is exact in each variable, followed by an exact functor. -/
theorem mem_balancedWithin_map (hfx : SSet.IsRightExact f)
    {G : ((ihom Y).obj E) _⦋0⦌} (h : G ∈ balancedWithin q e fun H => IsRightExactInEachVariable H) :
    ((ihom Y).map f).app _ G ∈ balancedWithin q e fun H => IsRightExactInEachVariable H := by
  obtain ⟨h₁, H, hH, e₁⟩ := h
  refine ⟨?_, H ≫ f, ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
  · rw [mem_invertingFunctors_iff_homOfVertex] at h₁ ⊢
    rw [InfinityCat.homOfVertex_map]
    exact fun a ha => isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' ((homOfVertex G).app _ a)).map f) rfl ((h₁ a ha).map f)
  · rw [← Category.assoc]
    exact isRightExact_comp (hH.1 y) hfx
  · rw [← Category.assoc]
    exact isRightExact_comp (hH.2 x) hfx
  · rw [InfinityCat.homOfVertex_map]
    simpa only [Category.assoc] using e₁.comp_right f

/-- **Balanced exact functors and full embeddings.**  A functor is balanced and exact in each
variable exactly when its composite with an exact full embedding is. -/
theorem mem_balancedWithin_comp_iff (hf : IsFullEmbedding f) (hfx : SSet.IsRightExact f)
    (he : IsEquivalence e) (G : ((ihom Y).obj E) _⦋0⦌) :
    G ∈ balancedWithin q e (fun H => IsRightExactInEachVariable H) ↔
      ((ihom Y).map f).app _ G ∈ balancedWithin q e fun H => IsRightExactInEachVariable H := by
  refine ⟨mem_balancedWithin_map hfx, fun ⟨h₁, H, hH, e₁⟩ => ?_⟩
  have := he.1
  rw [InfinityCat.homOfVertex_map] at e₁
  obtain ⟨H', hH'⟩ := hf.exists_lift (g := H) fun z => by
    obtain ⟨y, hy⟩ := he.exists_vertexIso_app z
    exact mem_imageClosure_of_vertexIso (nonempty_hoIso_map H hy)
      (mem_imageClosure_of_vertexIso (vertexIso_app_of_areNaturallyEquivalent e₁ y)
        (app_mem_imageClosure f _))
  have h' := areNaturallyEquivalent_iff_natEquiv.2 hH'
  refine ⟨?_, H', ⟨fun y => ?_, fun x => ?_⟩, areNaturallyEquivalent_of_comp_isFullEmbedding hf ?_⟩
  · rw [mem_invertingFunctors_iff_homOfVertex] at h₁ ⊢
    rw [InfinityCat.homOfVertex_map] at h₁
    intro a ha
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (h₁ a ha)
    exact isInvertibleEdge_mk'_of_isInvertibleEdge (hf.isInvertibleEdge_of_app ⟨I.ofEq rfl⟩)
  · refine isRightExact_of_comp_isFullEmbedding hf ?_
    rw [Category.assoc]
    exact FoundationalLemmas.isRightExact_of_areNaturallyEquivalent (h'.comp_left _) (hH.1 y)
  · refine isRightExact_of_comp_isFullEmbedding hf ?_
    rw [Category.assoc]
    exact FoundationalLemmas.isRightExact_of_areNaturallyEquivalent (h'.comp_left _) (hH.2 x)
  · simpa only [Category.assoc] using e₁.trans (h'.comp_left e).symm

end

end FurtherTheorems.SmallTensor
