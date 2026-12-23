import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.InfinityCat.FamilyColimitPrL.Proofs.Comparison
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.TransportCocone
import Canon.Lemmas.InfinityCat.PartlyMarked.PairReading
import Canon.Lemmas.InfinityCat.TraceFunctor.Unique
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.Transport.UliftColimit

/-!
# Transport to the vertex of a colimit cocone of presentable infinity-categories

Let `Q` be an infinity-category equivalent to `Pr^L`, with its family `q`, and let `c` be a colimit
cocone in `Q` with vertex `x`.  Transport along `c`, from the family over the diagram to the fibre
over `x`, is a colimit of that family.

## Main results

* `InfinityCat.IsColimitCocone.exists_isFamilyColimit_transport`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open FurtherNotions (IsTransportToFibre exists_isTransportToFibre)
open FurtherTheory (partOf)

noncomputable section

namespace InfinityCat

open BarRealization
open AdditionalLemmas.InfinityTwo (isInvertibleEdge_of_areNaturallyEquivalent)
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

variable {J R X Q : SSet.{u}} [Quasicategory Q]
  {E : SSet.uliftFunctor.{u + 1, u}.obj Q ⟶ PrL.{w, u}} {q : X ⟶ Q}
  {e : catElements (E ≫ PrL.inclusion) ⟶ X}

/-- **Transport along a colimit cocone is a colimit of the family**, up to an equivalence. -/
theorem IsColimitCocone.exists_isFamilyColimit_transport (hE : IsEquivalence E)
    (he : IsClassifyingEquivalence (E ≫ PrL.inclusion) q e) {c : J ⊗ Δ[1] ⟶ Q} {x : Q _⦋0⦌}
    (h : IsColimitCocone c x) {p : R ⟶ J} {t : R ⟶ X} (sq : IsPullback t p q (ι₀ ≫ c))
    {τ : R ⟶ (fibre q x : SSet.{u})} (hτ : IsTransportToFibre q (p ▷ Δ[1] ≫ c) t τ) :
    ∃ (C : SSet.{u}) (j : R ⟶ C) (γ : C ⟶ (fibre q x : SSet.{u})),
      IsFamilyColimit.{w} p j ∧ IsEquivalence γ ∧ AreNaturallyEquivalent τ (j ≫ γ) := by
  have hx := h.1
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  let P := E ≫ PrL.inclusion
  obtain ⟨T, hT⟩ := CoherentNerve.exists_eq_vertexOf (C := PresentableObj.{w, u})
    (E.app (op ⦋0⦌) ⟨x⟩)
  let L : CatObj.{u} := EnrichedFunctor.obj PresentableObj.forget T
  -- the diagram under the cocone and its elements
  let ψ := SSet.uliftFunctor.{u + 1, u}.map (ι₀ ≫ c) ≫ P
  let hψ : ψ = SSet.uliftFunctor.{u + 1, u}.map (ι₀ ≫ c) ≫ P := rfl
  have hq : Subcomplex.range ψ ≤ presentableSubcategory.{w, u} := by
    have := range_comp_inclusion_le (χ := SSet.uliftFunctor.{u + 1, u}.map (ι₀ ≫ c) ≫ E)
    rwa [Category.assoc] at this
  obtain ⟨m, hm, hmt⟩ := IsClassifyingEquivalence.exists_partOf hψ sq he
  -- the cocone in `PrL`
  let c₀ : SSet.uliftFunctor.{u + 1, u}.obj J ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PrL.{w, u} :=
    uliftCylinder.{u + 1} c ≫ E
  have hc₀ : IsColimitCocone c₀ (CoherentNerve.vertexOf T) := by
    have h' := (isColimitCocone_ulift_iff.{u + 1} c x).2 h
    rw [← hT]
    exact (hE.isColimitCocone_comp_iff h'.1).2 h'
  obtain ⟨hTm, hD⟩ := exists_isColimitCocone_prL_iff.{w, u} T
  obtain ⟨c₁, hc₁, h₁⟩ := (hD _).1 ⟨c₀, rfl, hc₀⟩
  have hv : P.app (op ⦋0⦌) ⟨x⟩ = CoherentNerve.vertexOf (C := CatObj.{u}) L :=
    (congrArg (PrL.inclusion.{w, u}.app (op ⦋0⦌)) hT).trans (coneSlice.vertex_ext rfl)
  have hk₀ : ι₀ ≫ liftedTime J ≫ SSet.uliftFunctor.{u + 1, u}.map c ≫ P = ψ :=
    congrArg (· ≫ P) (Functor.map_comp SSet.uliftFunctor.{u + 1, u} ι₀ c).symm
  have hk₁ : ι₁ ≫ liftedTime J ≫ SSet.uliftFunctor.{u + 1, u}.map c ≫ P =
      SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) L) := by
    refine (congrArg (· ≫ P) ((Functor.map_comp SSet.uliftFunctor.{u + 1, u} ι₁ c).symm.trans
      (congrArg SSet.uliftFunctor.{u + 1, u}.map hx))).trans ?_
    exact (const_comp (⟨x⟩ : (SSet.uliftFunctor.{u + 1, u}.obj Q) _⦋0⦌) P).trans
      (congrArg SSet.const hv)
  have hc₁' : c₁ ≫ presentableSubcategory.ι =
      liftedTime J ≫ SSet.uliftFunctor.{u + 1, u}.map c ≫ P := hc₁
  obtain ⟨i₀, hi₀⟩ := exists_isFunctorOfCocone _ hk₀ hk₁
  obtain ⟨i, hi⟩ := exists_isTransportToFibre (isCoCartesianFibration_catElementsProj P)
    (H := catElements.proj ψ ▷ Δ[1] ≫ c) (s := x) (partOf hψ) (by
      rw [ι₀_comp_assoc]; exact (FurtherTheory.isPullback_partOf hψ).w.symm) (by
      rw [ι₁_comp_assoc, hx, comp_const])
  obtain ⟨β, hβ, hβi⟩ := hi₀.exists_isEquivalence_of_isTransportToFibre hx hψ hv hi
  -- comparison of the transports
  have heq := he.2.1
  have := (isCoCartesianFibration_catElementsProj P).1
  have := he.1.1
  have hτm : AreNaturallyEquivalent (m ≫ τ) (i ≫ fibreMap e heq x) := by
    have h₁ := hτ.comp_left m
    rw [← comp_whiskerRight_assoc, hm.2.1, hmt] at h₁
    exact h₁.areNaturallyEquivalent he.1 (hi.comp_right e heq fun _ =>
      he.2.isCoCartesianEdge_app (isCoCartesianFibration_catElementsProj P))
      (AreNaturallyEquivalentOver.refl q _)
  -- the functor of the cocone is a colimit
  obtain ⟨hi₁, h₀, h₁', E₀, hE₀⟩ := id hi₀
  have key : ∀ (m : SSet.uliftFunctor.{u + 1, u}.obj J ⊗ Δ[1] ⟶ CatInfty.{u}),
      c₁ ≫ presentableSubcategory.ι = m → ∀ (h₀ : ι₀ ≫ m = ψ) (h₁ : ι₁ ≫ m =
        SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) L))
      (E₀ : Edge (altSlice.coconeVertexOf m _ h₀ h₁) (altSlice.coconeVertexOf (mapCocone ψ i₀ hi₁) _
        (ι₀_mapCocone ψ i₀ hi₁) (ι₁_mapCocone ψ i₀ hi₁))),
      (altSlice.forget ψ).app _ E₀.edge =
        CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) L) →
      ∃ c : SSet.uliftFunctor.{u + 1, u}.obj J ⊗ Δ[1] ⟶
        (presentableSubcategory.{w, u} : SSet.{u + 1}),
        c ≫ presentableSubcategory.ι = mapCocone ψ i₀ hi₁ ∧ IsColimitCocone c ⟨_, hTm⟩ := by
    rintro _ rfl h₀ h₁' E₀ hE₀
    exact exists_isColimitCocone_of_edge cocontinuousEdges_comp cocontinuousEdges_of_constant h₁
      h₀ h₁' (ι₀_mapCocone ψ i₀ hi₁) (ι₁_mapCocone ψ i₀ hi₁) E₀ hE₀
  obtain ⟨hk, hE'⟩ := (exists_isColimitCocone_mapCocone_iff hq hTm i₀ hi₁).1
    (key _ hc₁' h₀ h₁' E₀ hE₀)
  obtain ⟨-, g, -, hX, hY⟩ := hm.2
  have k : AreNaturallyEquivalent i₀ (m ≫ g ≫ i₀) :=
    (CatTransfer.areNaturallyEquivalent_of_areNaturallyEquivalentOver hX).comp_right i₀
  have k' := CatTransfer.areNaturallyEquivalent_of_areNaturallyEquivalentOver hY
  refine ⟨_, g ≫ i₀, β ≫ fibreMap e heq x, (isFamilyColimit_iff_isEquivalenceBetween (L := L) hm hq
    T.2 _).2 ⟨fun a ha => isInvertibleEdge_of_areNaturallyEquivalent k (hi₁ a ha), fun s =>
      (preservesSmallColimits_iff_of_areNaturallyEquivalent (k.comp_left _)).1 (hk s),
      fun E hE => ?_⟩, hβ.comp (he.2.isEquivalence_fibreMap x), ?_⟩
  · obtain ⟨_, -⟩ := id hE
    exact FurtherTheorems.SmallTensor.isEquivalenceBetween_of_areNaturallyEquivalent k.pre
      (fun _ _ => mem_cocontinuousOnValues_of_vertexIso) (hE' E hE)
  · have h₂ : AreNaturallyEquivalent (g ≫ m ≫ τ) (g ≫ (i₀ ≫ β) ≫ fibreMap e heq x) :=
      (hτm.trans (hβi.comp_right _)).comp_left g
    have h₃ := (k'.comp_right τ).symm
    rw [Category.id_comp, Category.assoc] at h₃
    simpa only [Category.assoc] using h₃.trans h₂

end InfinityCat

end
