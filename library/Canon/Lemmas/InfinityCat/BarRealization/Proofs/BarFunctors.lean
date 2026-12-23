import Canon.Lemmas.InfinityCat.BarRealization.Proofs.FibrewiseCriterion
import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.Balanced

/-!
# Functors out of the elements of a diagram, fibre by fibre

Let `θ` be a functor over the shape to the elements of a diagram of infinity-categories and
cocontinuous functors. If it preserves coCartesian edges, restriction along `θ` is an
equivalence between classes of functors that invert these edges as soon as restriction along its
fibres is one.

## Main definitions and results

* `InfinityCat.BarRealization.extendedFunctors`: the functors on a fibre that come from cocontinuous
  functors on the value of the diagram.
* `InfinityCat.BarRealization.isEquivalenceBetween_pre_of_fibres`: the criterion.
-/

universe w u

open CategoryTheory Simplicial SSet
open MonoidalClosed (pre)
open FurtherTheorems.FunctorFamilies FurtherTheorems.SmallTensor

namespace InfinityCat.BarRealization

variable {S : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}} {X E : SSet.{u}}
  [Quasicategory E]

/-- The cocontinuous functors on the values of a diagram of cocontinuous functors are kept by the
transport functors of the elements. -/
theorem isTransportClosed_cocontinuousMaps
    (hp : ∀ {s t : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌} (e : Edge s t),
      SSet.PreservesSmallColimits.{w} (CatInfty.functor (e.map p)).hom) :
    IsTransportClosed (catElements.proj p)
      fun s => cocontinuousMaps.{w} (fibre (catElements.proj p) s : SSet.{u}) E := by
  intro a b f F hF G hG G' e
  obtain ⟨ha, ha', γ, h₁, h₂⟩ := isEquivalence_fibreInclusion p a
  let β : elements.value CatObj.forget p b ⟶ (fibre (catElements.proj p) b : SSet.{u}) :=
    elements.fibreInclusion CatObj.forget p b
  have hb : IsEquivalence β := isEquivalence_fibreInclusion p b
  have := hb.1
  have : Quasicategory (fibre (catElements.proj p) a : SSet.{u}) := ha'
  have : Quasicategory (fibre (catElements.proj p) b : SSet.{u}) := hb.2.1
  have hγ : IsEquivalence γ := ⟨ha', ha, _, h₂.symm, h₁.symm⟩
  have hF' : AreNaturallyEquivalent F (γ ≫ elements.fibreInclusion CatObj.forget p a ≫ F) :=
    (h₂.comp_right F).symm
  change SSet.PreservesSmallColimits.{w} (homOfVertex G')
  rw [FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent e]
  refine PresentableObj.preservesSmallColimits_comp ?_ hG
  rw [FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (hF'.trans ((areNaturallyEquivalent_fibreInclusion_comp_associated p f F hF).comp_left γ))]
  exact PresentableObj.preservesSmallColimits_comp hγ.preservesSmallColimits
    (PresentableObj.preservesSmallColimits_comp (hp _) hb.preservesSmallColimits)

/-- Preservation of small colimits is not changed by an equivalence before the functor. -/
theorem preservesSmallColimits_isEquivalence_comp_iff {A B : SSet.{u}} {β : A ⟶ B}
    (hβ : IsEquivalence β) (F : B ⟶ E) :
    SSet.PreservesSmallColimits.{w} (β ≫ F) ↔ SSet.PreservesSmallColimits.{w} F := by
  obtain ⟨_, _, γ, h₁, h₂⟩ := id hβ
  have hγ : IsEquivalence γ := ⟨‹_›, ‹_›, β, h₂.symm, h₁.symm⟩
  refine ⟨fun h => ?_, fun h => PresentableObj.preservesSmallColimits_comp
    hβ.preservesSmallColimits h⟩
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (h₂.comp_right F)).1 ?_
  rw [Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp hγ.preservesSmallColimits h

/-- The functors out of the elements that are cocontinuous on every value, fibre by fibre. -/
theorem cocontinuousOnValues_eq (p : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}) :
    cocontinuousOnValues.{w} p E =
      functorsWithin (catElements.proj p) {c | IsCoCartesianEdge (catElements.proj p) c}
        fun s => cocontinuousMaps.{w} (fibre (catElements.proj p) s : SSet.{u}) E := by
  ext G
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rw [mem_invertingFunctors_iff_homOfVertex]
    refine (CatTransfer.invertsEdges_homOfVertex_iff G).symm.trans (forall_congr' fun c => ?_)
    exact imp_congr (isCoCartesianEdge_iff_isTransportEdge p).symm
      (isInvertibleEdge_iff_edge (Edge.mk' ((homOfVertex G).app _ c))).symm
  · let β : elements.value CatObj.forget p k ⟶ (fibre (catElements.proj p) k : SSet.{u}) :=
      elements.fibreInclusion CatObj.forget p k
    have hβ : IsEquivalence β := isEquivalence_fibreInclusion p k
    refine ((iff_of_eq (congrArg SSet.PreservesSmallColimits.{w} (Category.assoc β _ _))).trans
      (preservesSmallColimits_isEquivalence_comp_iff hβ _)).trans ?_
    exact iff_of_eq (congrArg SSet.PreservesSmallColimits.{w} (homOfVertex_pre _ G).symm)

section Fibres

variable {x : X ⟶ S} {θ : X ⟶ catElements p} (hθ : θ ≫ catElements.proj p = x)

variable (E) in
/-- The functors on a fibre that come from cocontinuous functors on the value of the diagram. -/
def extendedFunctors (s : S _⦋0⦌) : Set (((ihom (fibre x s : SSet.{u})).obj E) _⦋0⦌) :=
  {G | ∃ g : (fibre (catElements.proj p) s : SSet.{u}) ⟶ E, SSet.PreservesSmallColimits.{w} g ∧
    AreNaturallyEquivalent (homOfVertex G) (fibreMap θ hθ s ≫ g)}

/-- These functors are kept by the transport functors. -/
theorem isTransportClosed_extendedFunctors
    (hp : ∀ {s t : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌} (e : Edge s t),
      SSet.PreservesSmallColimits.{w} (CatInfty.functor (e.map p)).hom)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge x e →
      IsCoCartesianEdge (catElements.proj p) (θ.app _ e)) :
    IsTransportClosed x (extendedFunctors.{w} E hθ) := by
  rintro a b f F hF G ⟨g, hg, hG⟩ G' e
  have hq := isCoCartesianFibration_catElementsProj p
  have := hq.1
  have := quasicategory_fibre (catElements.proj p) b
  obtain ⟨F', hF'⟩ := hq.exists_isAssociatedFunctor f
  have h := isTransportClosed_cocontinuousMaps (E := E) hp f F' hF' (diagramVertex g)
    (by rwa [← homOfVertex_diagramVertex_eq g] at hg) (diagramVertex (F' ≫ g)) (by
      rw [homOfVertex_diagramVertex_eq, homOfVertex_diagramVertex_eq]
      exact areNaturallyEquivalent_refl _)
  refine ⟨F' ≫ g, by rwa [← homOfVertex_diagramVertex_eq (F' ≫ g)], ?_⟩
  have e' : AreNaturallyEquivalent (fibreMap θ hθ a ≫ F' ≫ g) (F ≫ fibreMap θ hθ b ≫ g) :=
    (hF.areNaturallyEquivalent_comp_fibreMap hq θ hθ hc hF').symm.comp_right g
  exact (e.trans (hG.comp_left F)).trans e'.symm

variable {hθ} in
/-- If restriction along a fibre of `θ` is an equivalence to a class of functors closed under
natural equivalence, then this class consists of the functors that come from cocontinuous ones. -/
theorem eq_extendedFunctors {s : S _⦋0⦌}
    {T : Set (((ihom (fibre x s : SSet.{u})).obj E) _⦋0⦌)}
    (hT : ∀ G G', AreNaturallyEquivalent (homOfVertex G) (homOfVertex G') → G ∈ T → G' ∈ T)
    (h : IsEquivalenceBetween ((pre (fibreMap θ hθ s)).app E)
      (cocontinuousMaps.{w} (fibre (catElements.proj p) s : SSet.{u}) E) T) :
    T = extendedFunctors.{w} E hθ s := by
  let R := (pre (fibreMap θ hθ s)).app E
  have hR : ∀ g, homOfVertex (R.app _ g) = fibreMap θ hθ s ≫ homOfVertex g := homOfVertex_pre _
  have key : ∀ G G' : ((ihom (fibre x s : SSet.{u})).obj E) _⦋0⦌,
      SSet.VertexIso _ G G' ↔ AreNaturallyEquivalent (homOfVertex G) (homOfVertex G') :=
    fun G G' => by
      rw [areNaturallyEquivalent_iff_natEquiv,
        CobordismGeneral.Localisation.natEquiv_iff_vertexIso, diagramVertex_homOfVertex_eq,
        diagramVertex_homOfVertex_eq]
  obtain ⟨K, hK, e⟩ := h
  rw [← (isFullEmbedding_of_lift (fun a b hab => hT a b ((key a b).1 hab)) hK e).2]
  ext G
  constructor
  · rintro ⟨g, hg⟩
    have h := (key (R.app _ g.1) G).1 hg
    rw [hR] at h
    exact ⟨homOfVertex g.1, (vertex_mem_fullSubcomplex_iff _).1 g.2, h.symm⟩
  · rintro ⟨g, hg, hG⟩
    rw [← homOfVertex_diagramVertex_eq g, ← hR] at hG
    refine ⟨⟨diagramVertex g, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, (key _ G).2 hG.symm⟩
    change SSet.PreservesSmallColimits.{w} _
    rwa [homOfVertex_diagramVertex_eq]

/-- **Functors out of the elements, fibre by fibre.** Let `θ` be a functor over the shape to the
elements of a diagram of cocontinuous functors that preserves coCartesian edges. If, on every fibre,
the functors that come from cocontinuous ones are equivalent to these, then restriction along `θ` is
an equivalence from the functors that are cocontinuous on every value to those that come from such
functors on every fibre, all inverting the coCartesian edges. -/
theorem isEquivalenceBetween_pre_of_fibres [Quasicategory S] (hx : IsCoCartesianFibration x)
    (hp : ∀ {s t : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌} (e : Edge s t),
      SSet.PreservesSmallColimits.{w} (CatInfty.functor (e.map p)).hom)
    (hc : ∀ e : X _⦋1⦌, IsCoCartesianEdge x e → IsCoCartesianEdge (catElements.proj p) (θ.app _ e))
    (h : ∀ s, IsEquivalenceBetween ((pre (fibreMap θ hθ s)).app E)
      (cocontinuousMaps.{w} (fibre (catElements.proj p) s : SSet.{u}) E)
      (extendedFunctors.{w} E hθ s)) :
    IsEquivalenceBetween ((pre θ).app E) (cocontinuousOnValues.{w} p E)
      (functorsWithin x {e | IsCoCartesianEdge x e} (extendedFunctors.{w} E hθ)) := by
  have hq := isCoCartesianFibration_catElementsProj p
  have := hq.1
  have := hx.1
  have := quasicategory_of_innerFibration x
  have := quasicategory_of_innerFibration (catElements.proj p)
  rw [cocontinuousOnValues_eq]
  exact isEquivalenceBetween_pre_of_coCartesian hθ hq hx hc (isTransportClosed_cocontinuousMaps hp)
    (isTransportClosed_extendedFunctors hθ hp hc) h

end Fibres

end InfinityCat.BarRealization
