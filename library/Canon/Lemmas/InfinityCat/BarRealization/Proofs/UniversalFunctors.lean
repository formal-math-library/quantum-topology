import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CocontinuousColimits
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FullEmbeddings

/-!
# Universal functors and colimits along cocontinuous functors

Let `θ` be a functor to the elements of a diagram of infinity-categories and cocontinuous functors.
A functor to `T` is universal among those that correspond along `θ` to functors out of the elements
exactly when `T` is a colimit of the diagram.

## Main results

* `InfinityCat.BarRealization.universal_iff_exists_isColimitCocone`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (pre)
open FurtherTheorems.SmallTensor

namespace InfinityCat.BarRealization

variable {K : SSet.{u}} {Q : SSet.{u} → Prop} {T : CatObj.{u}}

/-- The cocone of a functor out of the elements of a diagram of cocontinuous functors consists of
cocontinuous functors exactly when the functor is cocontinuous on every value. -/
theorem range_mapCocone_le_iff {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (hq : Subcomplex.range q ≤ edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q))
    (hT : Q T.carrier) (i : catElements q ⟶ T.carrier) (hi : InvertsTransport q i) :
    Subcomplex.range (mapCocone q i hi) ≤ edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) ↔
      ∀ k : K _⦋0⦌, SSet.PreservesSmallColimits.{w} (catElements.inclusion q k ≫ i) := by
  have hv : CoherentNerve.vertexOf (C := CatObj.{u}) T ∈
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌) :=
    mem_edgeSubcomplex_cocontinuousEdges_iff.2 hT
  have h₀ := ι₀_mapCocone q i hi
  have h₁ := ι₁_mapCocone q i hi
  have key : ∀ k : (SSet.uliftFunctor.{u + 1, u}.obj K) _⦋0⦌,
      (MapEdge.component (mapCocone q i hi) h₀ h₁ k).edge ∈ cocontinuousEdges.{w} Q ↔
        SSet.PreservesSmallColimits.{w} (catElements.inclusion q k.down ≫ i) := fun k => by
    have hk : Q (CatInfty.obj (q.app _ k)).obj :=
      mem_edgeSubcomplex_cocontinuousEdges_iff.1 (hq _ ⟨k, rfl⟩)
    let e₀ := MapEdge.component (mapCocone q i hi) h₀ h₁ k
    let e : Edge (X := CatInfty.{u}) (q.app _ k) (CoherentNerve.vertexOf (C := CatObj.{u}) T) :=
      Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans (const_app_zero _ _))
    have he : (CatInfty.functor e).hom = catElements.inclusion q k.down ≫ i :=
      functor_mapCocone_edge q i hi k.down e (MapEdge.component_edge (mapCocone q i hi) h₀ h₁ k)
    refine (edge_mem_cocontinuousEdges e).trans ?_
    rw [he]
    exact ⟨fun h => h.2.2, fun h => ⟨hk, hT, h⟩⟩
  refine ⟨fun h k => (key ⟨k⟩).1 (Set.mem_of_eq_of_mem
    (MapEdge.component_edge (mapCocone q i hi) h₀ h₁ ⟨k⟩)
      (edge_mem_of_mem_edgeSubcomplex (h _ ⟨_, rfl⟩))),
    fun h => range_le_edgeSubcomplex _ _ fun z => ?_⟩
  exact app_mem_of_homotopy (mapCocone q i hi) h₀ h₁ cocontinuousEdges_comp
    z (edge_mem_of_mem_edgeSubcomplex (hq _ ⟨_, rfl⟩))
    (edge_mem_of_mem_edgeSubcomplex ((edgeSubcomplex _ _).map _ hv)) ((key _).2 (h _))

/-- A cocontinuous functor after a functor out of the elements that inverts transport and is
cocontinuous on every value. -/
theorem pre_mem_cocontinuousOnValues {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    {L E : SSet.{u}} {i : catElements q ⟶ L} (hi : InvertsTransport q i)
    (hk : ∀ k : K _⦋0⦌, SSet.PreservesSmallColimits.{w} (catElements.inclusion q k ≫ i))
    {G : ((ihom L).obj E) _⦋0⦌} (hG : G ∈ cocontinuousMaps.{w} L E) :
    ((pre i).app E).app _ G ∈ cocontinuousOnValues.{w} q E := by
  have h : homOfVertex (((pre i).app E).app _ G) = i ≫ homOfVertex G := homOfVertex_pre i G
  refine ⟨(CatTransfer.invertsEdges_homOfVertex_iff _).1 fun c hc => ?_, fun k => ?_⟩
  · refine (congrArg (fun φ : catElements q ⟶ E => E.IsInvertibleEdge (φ.app _ c)) h).mpr ?_
    exact LocalizationExistence.isInvertibleEdge_app (homOfVertex G) (hi c hc)
  · refine (congrArg (fun φ : catElements q ⟶ E =>
      SSet.PreservesSmallColimits.{w} (catElements.inclusion q k ≫ φ)) h).mpr ?_
    exact (congrArg SSet.PreservesSmallColimits.{w} (Category.assoc _ _ _)).mp
      (PresentableObj.preservesSmallColimits_comp (hk k) hG)


/-- **Universal functors and colimits.** Let `θ` be a functor to the elements of a diagram of
infinity-categories in the class `Q` and cocontinuous functors, and let restriction along `θ` be an
equivalence, for every `E` in `Q`, from the functors out of the elements that invert the transport
edges and are cocontinuous on every value to a class `S E` of functors. Then a functor `P` to `T` is
universal among the functors in these classes exactly when `T` is a colimit of the diagram and `P`
is `θ` followed by the functor that a colimit cocone gives. -/
theorem universal_iff_exists_isColimitCocone
    (hQ : ∀ E : SSet.{u}, Q E → ∃ _ : Quasicategory E, SSet.IsCocomplete.{w} E)
    (hQ' : ∀ E : SSet.{u}, Q E → ∀ n : ℕ, Q ((ihom Δ[n]).obj E))
    {B : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} (hB : B ≫ (edgeSubcomplex _ _).ι = q)
    {X : SSet.{u}} {θ : X ⟶ catElements q} {S : ∀ E : SSet.{u}, Set (((ihom X).obj E) _⦋0⦌)}
    (hS : ∀ (E : SSet.{u}) [Quasicategory E] (a b : ((ihom X).obj E) _⦋0⦌),
      ((ihom X).obj E).VertexIso a b → a ∈ S E → b ∈ S E)
    (hθ : ∀ E : SSet.{u}, Q E →
      IsEquivalenceBetween ((pre θ).app E) (cocontinuousOnValues.{w} q E) (S E))
    (hT : CoherentNerve.vertexOf (C := CatObj.{u}) T ∈
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌)) (P : X ⟶ T.carrier) :
    (diagramVertex P ∈ S T.carrier ∧ ∀ E : SSet.{u}, Q E →
        IsEquivalenceBetween ((pre P).app E) (cocontinuousMaps.{w} T.carrier E) (S E)) ↔
      ∃ (i : catElements q ⟶ T.carrier) (hi : InvertsTransport q i),
        AreNaturallyEquivalent P (θ ≫ i) ∧ ∃ c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶
            (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1}),
          c ≫ (edgeSubcomplex _ _).ι = mapCocone q i hi ∧ IsColimitCocone c ⟨_, hT⟩ := by
  subst hB
  let D := edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)
  have hTQ : Q T.carrier := mem_edgeSubcomplex_cocontinuousEdges_iff.1 hT
  have hr : Subcomplex.range (B ≫ D.ι) ≤ D := by
    rintro _ _ ⟨z, rfl⟩
    exact (B.app _ z).2
  have hpre : ∀ {E : SSet.{u}} (i : catElements (B ≫ D.ι) ⟶ T.carrier),
      (pre i).app E ≫ (pre θ).app E = (pre (θ ≫ i)).app E := fun i => by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  have hcol : ∀ {i : catElements (B ≫ D.ι) ⟶ T.carrier} {hi : InvertsTransport (B ≫ D.ι) i}
      {c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ (D : SSet.{u + 1})},
      c ≫ D.ι = mapCocone (B ≫ D.ι) i hi → (IsColimitCocone c ⟨_, hT⟩ ↔ ∀ E : SSet.{u}, Q E →
        IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} T.carrier E)
          (cocontinuousOnValues.{w} (B ≫ D.ι) E)) :=
    fun hc => isColimitCocone_iff_isEquivalenceBetween hQ hQ' _ _ hT hc
  constructor
  · rintro ⟨hP, hU⟩
    obtain ⟨F, hF, eF⟩ := hθ T.carrier hTQ
    rw [← (isFullEmbedding_of_lift (hS T.carrier) hF eF).2] at hP
    obtain ⟨⟨i, hi⟩, hiP⟩ := hP
    have hi' := (vertex_mem_fullSubcomplex_iff _).1 hi
    have hi₀ : InvertsTransport (B ≫ D.ι) (homOfVertex i) :=
      (CatTransfer.invertsEdges_homOfVertex_iff i).2 hi'.1
    have hrange := (range_mapCocone_le_iff hr hTQ (homOfVertex i) hi₀).2 hi'.2
    have e : AreNaturallyEquivalent (θ ≫ homOfVertex i) P := by
      have e := areNaturallyEquivalent_homOfVertex hiP
      rw [InfinityCat.homVertexEquiv_symm_eq_homOfVertex,
        InfinityCat.homVertexEquiv_symm_eq_homOfVertex, homOfVertex_diagramVertex_eq] at e
      exact (congrArg (AreNaturallyEquivalent · P) (homOfVertex_pre θ i)).mp e
    refine ⟨homOfVertex i, hi₀, e.symm, Subcomplex.lift _ hrange, Subcomplex.lift_ι _ _, ?_⟩
    refine (hcol (Subcomplex.lift_ι _ _)).2 fun E hE => ?_
    obtain ⟨_, -⟩ := hQ E hE
    exact SatakeTheory.isEquivalenceBetween_of_square (Φ := 𝟙 _) (Ψ := (pre θ).app E)
      ((Category.id_comp _).trans (hpre _).symm)
      (SatakeTheory.isEquivalenceBetween_preimage_of_isIso (𝟙 _) fun _ => Iff.rfl) (hθ E hE)
      (isEquivalenceBetween_of_areNaturallyEquivalent (AreNaturallyEquivalent.pre e.symm)
        (hS E) (hU E hE)) fun G hG => pre_mem_cocontinuousOnValues hi₀ hi'.2 hG
  · rintro ⟨i, hi, e, c, hci, hc⟩
    have hk := (range_mapCocone_le_iff hr hTQ i hi).1 (hci ▸ by
      rintro _ _ ⟨z, rfl⟩
      exact (c.app _ z).2)
    have hi' : diagramVertex i ∈ cocontinuousOnValues.{w} (B ≫ D.ι) T.carrier := by
      have h := homOfVertex_diagramVertex_eq i
      exact ⟨(CatTransfer.invertsEdges_homOfVertex_iff _).1 (h.symm ▸ hi), fun k => h.symm ▸ hk k⟩
    refine ⟨?_, fun E hE => ?_⟩
    · have h := SatakeTheory.app_mem_of_isEquivalenceBetween (hθ _ hTQ) hi'
      rw [pre_app_diagramVertex] at h
      exact hS _ _ _ (areNaturallyEquivalent_iff_natEquiv.1 e.symm) h
    · obtain ⟨_, -⟩ := hQ E hE
      refine isEquivalenceBetween_of_areNaturallyEquivalent (AreNaturallyEquivalent.pre e.symm)
        (hS E) ?_
      rw [← hpre]
      exact SatakeTheory.isEquivalenceBetween_comp ((hcol hci).1 hc E hE) (hθ E hE)

end InfinityCat.BarRealization
