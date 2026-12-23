import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.InfinityCat.FamilyColimit
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.BarFunctors
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Subcategory
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.InfinityTwo.TrivialFibrationCores
import Canon.Lemmas.SatakeTheory.Existence.Proofs.LevelParts

/-!
# Families classified by diagrams of presentable infinity-categories

A coCartesian fibration has presentable fibres and cocontinuous transport exactly when a diagram
that classifies it consists of presentable infinity-categories and cocontinuous functors.  The
cocones under it are the functors out of the elements of the diagram that invert the transport edges
and are cocontinuous on every value.

## Main results

* `InfinityCat.IsClassifyingEquivalence.range_le_iff`
* `InfinityCat.IsClassifyingEquivalence.isFamilyCocone_iff`
* `InfinityCat.IsClassifyingEquivalence.isEquivalenceBetween_familyCocones`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)
open InfinityCat.BarRealization
open AdditionalLemmas.InfinityTwo (isInvertibleEdge_of_areNaturallyEquivalent)
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)
open InfinityCat.CatTransfer (areNaturallyEquivalent_of_areNaturallyEquivalentOver)

namespace InfinityCat

variable {R S E : SSet.{u}} {p : R ⟶ S} {q : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}}
  {e : catElements q ⟶ R}

/-- The functors out of the elements that invert the transport edges and are cocontinuous on every
value are closed under equivalence. -/
theorem mem_cocontinuousOnValues_of_vertexIso [Quasicategory E]
    {a b : ((ihom (catElements q)).obj E) _⦋0⦌} (h : VertexIso _ a b)
    (ha : a ∈ cocontinuousOnValues.{w} q E) : b ∈ cocontinuousOnValues.{w} q E := by
  have k := areNaturallyEquivalent_homOfVertex h
  rw [homVertexEquiv_symm_eq_homOfVertex, homVertexEquiv_symm_eq_homOfVertex] at k
  refine ⟨(CatTransfer.invertsEdges_homOfVertex_iff _).1 fun c hc => ?_, fun s => ?_⟩
  · exact isInvertibleEdge_of_areNaturallyEquivalent k
      ((CatTransfer.invertsEdges_homOfVertex_iff _).2 ha.1 c hc)
  · exact (preservesSmallColimits_iff_of_areNaturallyEquivalent (k.comp_left _)).1 (ha.2 s)

namespace IsClassifyingEquivalence

variable (he : IsClassifyingEquivalence q p e)

include he

/-- **Families of presentable infinity-categories**: a classified family has presentable fibres and
cocontinuous transport exactly when its diagram consists of presentable infinity-categories and
cocontinuous functors. -/
theorem range_le_iff :
    Subcomplex.range q ≤ presentableSubcategory.{w, u} ↔
      (∀ s : S _⦋0⦌, IsPresentableCategory.{w} (fibre p s : SSet.{u})) ∧
        ∀ (s t : S _⦋0⦌) (f : Edge s t) (G : (fibre p s : SSet.{u}) ⟶ fibre p t),
          IsAssociatedFunctor p f G → SSet.PreservesSmallColimits.{w} G := by
  have hp := isCoCartesianFibration_catElementsProj q
  obtain ⟨heq, hec, -⟩ := CatTransfer.exists_inverse_preserving hp he.1 he.2
  have := hp.1
  have := he.1.1
  let ε : ∀ s, (vertexValue q s).carrier ⟶ (fibre p s : SSet.{u}) := fun s =>
    elements.fibreInclusion CatObj.forget q s ≫ fibreMap e heq s
  have hε : ∀ s, IsEquivalence (ε s) := fun s =>
    (isEquivalence_fibreInclusion q s).comp (he.2.isEquivalence_fibreMap s)
  have : ∀ s, Quasicategory (fibre p s : SSet.{u}) := fun s => (hε s).2.1
  have hval : ∀ s, IsPresentableCategory.{w} (vertexValue q s).carrier ↔
      IsPresentableCategory.{w} (fibre p s : SSet.{u}) := fun s =>
    ⟨fun ⟨_, h⟩ => ⟨inferInstance, (hε s).isPresentable_iff.1 h⟩,
      fun ⟨_, h⟩ => ⟨inferInstance, (hε s).isPresentable_iff.2 h⟩⟩
  let a : ∀ {s t : S _⦋0⦌}, Edge s t → Edge (q.app _ ⟨s⟩) (q.app _ ⟨t⟩) := fun f =>
    (Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up f.edge)
      (congrArg ULift.up f.src_eq) (congrArg ULift.up f.tgt_eq)).map q
  let φ : ∀ {s t : S _⦋0⦌}, Edge s t → ((vertexValue q s).carrier ⟶ (vertexValue q t).carrier) :=
    fun f => (CatInfty.functor (a f)).hom
  have hφ : ∀ {s t : S _⦋0⦌} (f : Edge s t) (G : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f G →
        (SSet.PreservesSmallColimits.{w} (φ f) ↔ SSet.PreservesSmallColimits.{w} G) := by
    intro s t f G hG
    obtain ⟨F, hF⟩ := hp.exists_isAssociatedFunctor f
    have h₁ : AreNaturallyEquivalent _ (φ f ≫ ε t) :=
      (areNaturallyEquivalent_fibreInclusion_comp_associated q f F hF).comp_right (fibreMap e heq t)
    have h₂ : AreNaturallyEquivalent _ (ε s ≫ G) :=
      (IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap he.1 e heq hec hF hG).comp_left
        (elements.fibreInclusion CatObj.forget q s)
    refine Iff.trans ⟨fun h => PresentableObj.preservesSmallColimits_comp h
      (hε t).preservesSmallColimits, preservesSmallColimits_of_comp_isEquivalence (hε t)⟩ ?_
    exact (preservesSmallColimits_iff_of_areNaturallyEquivalent (h₁.symm.trans h₂)).trans
      (preservesSmallColimits_isEquivalence_comp_iff (hε s) _)
  have hedge : ∀ {s t : S _⦋0⦌} (f : Edge s t),
      q.app _ (ULift.up f.edge) ∈ cocontinuousEdges.{w} IsPresentableCategory.{w} ↔
        IsPresentableCategory.{w} (vertexValue q s).carrier ∧
          IsPresentableCategory.{w} (vertexValue q t).carrier ∧
            SSet.PreservesSmallColimits.{w} (φ f) := fun f => edge_mem_cocontinuousEdges (a f)
  refine ⟨fun h => ⟨fun s => ?_, fun s t f G hG => ?_⟩, fun h => ?_⟩
  · exact (hval s).1 (mem_edgeSubcomplex_cocontinuousEdges_iff.1 (h _ ⟨⟨s⟩, rfl⟩))
  · exact (hφ f G hG).1 ((hedge f).1 (edge_mem_of_mem_edgeSubcomplex (h _ ⟨_, rfl⟩))).2.2
  · refine range_le_edgeSubcomplex _ _ fun z => ?_
    obtain ⟨G, hG⟩ := he.1.exists_isAssociatedFunctor (Edge.mk' z.down)
    exact (hedge (Edge.mk' z.down)).2
      ⟨(hval _).2 (h.1 _), (hval _).2 (h.1 _), (hφ _ G hG).2 (h.2 _ _ _ G hG)⟩

/-- Cocones under a classified family are the functors out of the elements of the diagram that
invert the transport edges and are cocontinuous on every value. -/
theorem isFamilyCocone_iff [Quasicategory E] (F : R ⟶ E) :
    IsFamilyCocone.{w} p F ↔ InvertsTransport q (e ≫ F) ∧
      ∀ s : S _⦋0⦌, SSet.PreservesSmallColimits.{w} (catElements.inclusion q s ≫ e ≫ F) := by
  have hp := isCoCartesianFibration_catElementsProj q
  obtain ⟨heq, hec, g, -, hgc, -, hY⟩ := CatTransfer.exists_inverse_preserving hp he.1 he.2
  have := hp.1
  have := he.1.1
  refine and_comm.trans (and_congr ⟨fun h c hc => ?_, fun h a ha => ?_⟩ (forall_congr' fun s => ?_))
  · exact (isInvertibleEdge_iff_edge _).1
      (h _ (hec c ((isCoCartesianEdge_iff_isTransportEdge q).2 hc)))
  · exact (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_areNaturallyEquivalent
      ((areNaturallyEquivalent_of_areNaturallyEquivalentOver hY).comp_right F)
      (h _ ((isCoCartesianEdge_iff_isTransportEdge q).1 (hgc a ha))))
  · have h : fibreMap e heq s ≫ (fibre p s).ι = (fibre (catElements.proj q) s).ι ≫ e :=
      Subcomplex.lift_ι _ _
    have h : (elements.fibreInclusion CatObj.forget q s ≫ fibreMap e heq s) ≫ (fibre p s).ι ≫ F =
        catElements.inclusion q s ≫ e ≫ F :=
      congrArg (elements.fibreInclusion CatObj.forget q s ≫ · ≫ F) h
    exact h ▸ (preservesSmallColimits_isEquivalence_comp_iff
      ((isEquivalence_fibreInclusion q s).comp (he.2.isEquivalence_fibreMap s)) _).symm

/-- Restriction to the elements of the diagram is an equivalence from the cocones under a classified
family to the functors that invert the transport edges and are cocontinuous on every value. -/
theorem isEquivalenceBetween_familyCocones (E : SSet.{u}) [Quasicategory E] :
    IsEquivalenceBetween ((pre e).app E) {x | IsFamilyCocone.{w} p ((homVertexEquiv R E).symm x)}
      (cocontinuousOnValues.{w} q E) := by
  obtain ⟨-, g, -, hX, hY⟩ := he.2
  have h₁ := (areNaturallyEquivalent_of_areNaturallyEquivalentOver hX).pre (E := E)
  have h₂ := ((areNaturallyEquivalent_of_areNaturallyEquivalentOver hY).pre (E := E)).symm
  rw [MonoidalClosed.pre_id, NatTrans.id_app, MonoidalClosed.pre_map, NatTrans.comp_app] at h₁ h₂
  have h : ∀ x, homOfVertex (((pre e).app E).app _ x) = e ≫ (homVertexEquiv R E).symm x := fun x =>
    (homOfVertex_pre e x).trans (congrArg (e ≫ ·) (homVertexEquiv_symm_eq_homOfVertex x).symm)
  refine SatakeTheory.isEquivalenceBetween_preimage
    ⟨inferInstance, inferInstance, (pre g).app E, h₂, h₁.symm⟩ (fun x => ?_) fun a ha hy => ?_
  · refine (he.isFamilyCocone_iff _).trans (and_congr ?_ (forall_congr' fun s => ?_))
    · exact (iff_of_eq (congrArg (InvertsTransport q) (h x).symm)).trans
        (CatTransfer.invertsEdges_homOfVertex_iff _)
    · exact iff_of_eq (congrArg (fun φ : catElements q ⟶ E =>
        SSet.PreservesSmallColimits.{w} (catElements.inclusion q s ≫ φ)) (h x).symm)
  · have := (CoreKan.isInvertibleEdge_iff_isIso a).1 ha
    exact mem_cocontinuousOnValues_of_vertexIso
      ⟨(asIso (Truncated.HomotopyCategory.homMk a.toTruncated)).symm⟩ hy

end IsClassifyingEquivalence

end InfinityCat
