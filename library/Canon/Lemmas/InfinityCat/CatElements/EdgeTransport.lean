import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Transport along an edge of the elements of a diagram of infinity-categories

The functor that the diagram gives an edge carries the value at its start to the value at its
end, and the elements over the edge that this gives form a coCartesian transformation.  So on
values it agrees with every functor associated to the edge.

## Main results

* `InfinityCat.sigma_functor_app`: the functor of an edge as the action of its path.
* `InfinityCat.edgeTransport`: the transformation.
* `InfinityCat.areNaturallyEquivalent_fibreInclusion_comp_associated`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
  {e e' d d' : SimplexCategoryᵒᵖ}

/-- The start of an edge. -/
abbrev edgeStartIdx : Idx.{u} (op ⦋1⦌) :=
  ⟨(0 : Fin 2)⟩

/-- The end of an edge. -/
abbrev edgeEndIdx : Idx.{u} (op ⦋1⦌) :=
  ⟨(1 : Fin 2)⟩

/-- The chains of paths from the start of an edge to one vertex are all equal. -/
theorem chains_edgeStart_eq {ε : Idx.{u} (op ⦋1⦌)}
    (w w' : (Chains edgeStartIdx ε).obj d) : w = w' := by
  rcases idxOne_cases ε with rfl | rfl
  · exact (Chains.eq_id w).trans (Chains.eq_id w').symm
  · exact (chains_edge_eq w).trans (chains_edge_eq w').symm

/-- The value of the transport from the start of an edge to one of its vertices. -/
noncomputable def edgeAct (σ : K _⦋1⦌) (ε : Idx.{u} (op ⦋1⦌)) {d : SimplexCategoryᵒᵖ}
    (z : (vertexValue p (K.δ 1 σ)).carrier.obj d) :
    ((simplexValue p σ).obj ⟨ε⟩).carrier.obj d :=
  CatObj.act (((simplexValue p σ).map ⟨edgeStartIdx⟩ ⟨ε⟩).app d
    (Chains.edge edgeStartIdx ε (Fin.zero_le _) d))
    (CatObj.castPt (by rw [vertexValue, SimplicialObject.δ, simplexValue_map]; rfl) z)

theorem edgeAct_map (σ : K _⦋1⦌) (ε : Idx.{u} (op ⦋1⦌)) (θ : d ⟶ d')
    (z : (vertexValue p (K.δ 1 σ)).carrier.obj d) :
    edgeAct p σ ε ((vertexValue p (K.δ 1 σ)).carrier.map θ z) =
      ((simplexValue p σ).obj ⟨ε⟩).carrier.map θ (edgeAct p σ ε z) := by
  unfold edgeAct
  rw [← CatObj.act_map, chains_edgeStart_eq (Chains.edge edgeStartIdx ε (Fin.zero_le _) d')
    ((Chains _ _).map θ (Chains.edge edgeStartIdx ε (Fin.zero_le _) d)),
    NatTrans.naturality_apply]
  exact congrArg _ (CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans
    (CatObj.map_congr θ (CatObj.mk_castPt _ _).symm)))

theorem edgeAct_act (σ : K _⦋1⦌) {ε ε' : Idx.{u} (op ⦋1⦌)} (w : (Chains ε ε').obj d)
    (z : (vertexValue p (K.δ 1 σ)).carrier.obj d) :
    CatObj.act (((simplexValue p σ).map ⟨ε⟩ ⟨ε'⟩).app d w) (edgeAct p σ ε z) =
      edgeAct p σ ε' z := by
  unfold edgeAct
  rw [← CatObj.act_sComp, ← map_app_chainsComp, chains_edgeStart_eq (Chains.comp _ w)
    (Chains.edge edgeStartIdx ε' (Fin.zero_le _) d)]

theorem sigma_edgeAct_start (σ : K _⦋1⦌) (z : (vertexValue p (K.δ 1 σ)).carrier.obj d) :
    (⟨_, edgeAct p σ edgeStartIdx z⟩ : Σ X : CatObj.{u}, X.carrier.obj d) = ⟨_, z⟩ := by
  unfold edgeAct
  rw [Chains.eq_id (Chains.edge edgeStartIdx edgeStartIdx _ d), map_app_chainsId,
    CatObj.act_sId]
  exact CatObj.mk_castPt _ _

/-- The transport along an edge is the functor that the diagram gives it. -/
theorem sigma_functor_app (σ : K _⦋1⦌) (z : (vertexValue p (K.δ 1 σ)).carrier.obj d) :
    (⟨vertexValue p (K.δ 0 σ), (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
      (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom.app d
        z⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, edgeAct p σ edgeEndIdx z⟩ := by
  have hcast : ∀ {X Y : SSet.QCat.{u}} (h : X = Y) (w : X.obj.obj d),
      (⟨(show CatObj.{u} from Y), (eqToHom h).hom.app d w⟩ :
        Σ X : CatObj.{u}, X.carrier.obj d) = ⟨X, w⟩ := by
    rintro X _ rfl w
    rfl
  have hvert : ∀ {X Y : CatObj.{u}} (v : (sHom X Y : SSet.{u}) _⦋0⦌) (θ : op ⦋0⦌ ⟶ d)
      (w : X.carrier.obj d), CatObj.act ((sHom X Y).map θ v) w =
        ((homEquiv' X.carrier Y.carrier).symm v.1).app d w := by
    intro X Y v θ w
    change v.1.app d (θ ≫ 𝟙 d) w = _
    rw [Category.comp_id,
      show θ = (SimplexCategory.const d.unop ⦋0⦌ 0).op from
        Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    rfl
  refine (hcast _ _).trans (congrArg (Sigma.mk ((simplexValue p σ).obj ⟨edgeEndIdx⟩)) ?_)
  unfold edgeAct
  rw [chains_edgeStart_eq (Chains.edge edgeStartIdx edgeEndIdx _ d) ((Chains _ _).map
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (Chains.edge edgeStartIdx edgeEndIdx
      (Fin.zero_le _) (op ⦋0⦌))), NatTrans.naturality_apply, hvert]
  exact congrArg _ (CatObj.eq_of_sigma_eq ((hcast _ _).trans (CatObj.mk_castPt _ _).symm))

/-- The operator of a simplex of the interval. -/
abbrev intervalOperator (t : (Δ[1] : SSet.{u}).obj e) : op ⦋1⦌ ⟶ e :=
  (SSet.stdSimplex.objEquiv t).op

theorem simplexValue_intervalOperator (σ : K _⦋1⦌) (t : (Δ[1] : SSet.{u}).obj e)
    (j : Idx.{u} e) :
    (simplexValue p (K.map (intervalOperator t) σ)).obj ⟨j⟩ =
      (simplexValue p σ).obj ⟨idxMap (intervalOperator t) j⟩ := by
  rw [simplexValue_map]
  rfl

/-- The element that is the transport of a simplex of the value at the start of an edge. -/
noncomputable def edgeElement (σ : K _⦋1⦌) (x : (vertexValue p (K.δ 1 σ)).carrier.obj e)
    (t : (Δ[1] : SSet.{u}).obj e) : (catElements p).obj e :=
  catElement p (K.map (intervalOperator t) σ)
    (fun j _ v => CatObj.castPt (simplexValue_intervalOperator p σ t j).symm
      (edgeAct p σ (idxMap (intervalOperator t) j)
        ((vertexValue p (K.δ 1 σ)).carrier.map (startOperator v) x)))
    (fun j _ _ θ v => by
      refine CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans ?_)
      rw [startOperator_map, Functor.map_comp_apply, edgeAct_map]
      exact CatObj.map_congr θ (CatObj.mk_castPt _ _).symm)
    fun i j _ v w => CatObj.eq_of_sigma_eq ((CatObj.mk_castPt _ _).trans (by
      rw [startOperator_comp, ← edgeAct_act p σ (Chains.push (idxMap (intervalOperator t)) w)]
      exact (CatObj.act_congr (simplexValue_sigma_push _ σ w)
        (CatObj.mk_castPt _ _)).symm))

theorem sigma_catValue_edgeElement (σ : K _⦋1⦌) (x : (vertexValue p (K.δ 1 σ)).carrier.obj e)
    (t : (Δ[1] : SSet.{u}).obj e) (j : Idx.{u} e) (v : (StageChains j).obj d) :
    (⟨_, catValue (edgeElement p σ x t) j v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, edgeAct p σ (idxMap (intervalOperator t) j)
        ((vertexValue p (K.δ 1 σ)).carrier.map (startOperator v) x)⟩ :=
  CatObj.mk_castPt (simplexValue_intervalOperator p σ t j).symm
    (edgeAct p σ (idxMap (intervalOperator t) j)
      ((vertexValue p (K.δ 1 σ)).carrier.map (startOperator v) x))

/-- The transport of the value at the start of an edge along it. -/
noncomputable def edgeTransport (σ : K _⦋1⦌) :
    (vertexValue p (K.δ 1 σ)).carrier ⊗ (Δ[1] : SSet.{u}) ⟶ catElements p where
  app e := ↾fun z => edgeElement p σ z.1 z.2
  naturality e e' φ := by
    ext ⟨x, t⟩
    refine catElements_ext ?_ fun d j v => ?_
    · exact Functor.map_comp_apply K (intervalOperator t) φ σ
    refine (sigma_catValue_edgeElement p σ _ ((Δ[1] : SSet.{u}).map φ t) j v).trans ?_
    refine Eq.trans ?_ ((catValue_push φ (edgeElement p σ x t) j v).trans
      (sigma_catValue_edgeElement p σ x t _ _)).symm
    rw [startOperator_push, Functor.map_comp_apply]
    rfl

theorem isCoCartesianTransformation_edgeTransport (σ : K _⦋1⦌) :
    IsCoCartesianTransformation (catElements.proj p) σ (edgeTransport p σ) := by
  refine ⟨?_, fun x => isCoCartesianEdge_of_isTransportEdge p ?_⟩
  · ext e z
    rfl
  · let X := (vertexValue p (K.δ 1 σ)).carrier
    have h : (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ edgeTransport p σ)) =
        edgeElement p σ (X.σ 0 x) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      refine congrArg (fun z => edgeElement p σ z _) ?_
      exact congrArg (fun φ => X.map (Quiver.Hom.op φ) x)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    rw [h]
    refine CatObj.isInvertibleEdge_congr (sigma_catValue_edgeElement p σ _ _ _ _).symm ?_
    have hop : startOperator (transportStep.{u}) = 𝟙 (op ⦋1⦌) := Quiver.Hom.unop_inj (by
      ext l
      fin_cases l <;> rfl)
    rw [hop, Functor.map_id_apply, SimplicialObject.σ, edgeAct_map]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The transport starts at the inclusion. -/
theorem ι₀_edgeTransport (σ : K _⦋1⦌) :
    ι₀ ≫ edgeTransport p σ =
      elements.fibreInclusion CatObj.forget p (K.δ 1 σ) ≫ (fibre (catElements.proj p) _).ι := by
  ext e x
  let t : (Δ[1] : SSet.{u}).obj e := ((ι₀ : _ ⟶ (vertexValue p (K.δ 1 σ)).carrier ⊗ Δ[1]).app e x).2
  refine catElements_ext ?_ fun d j v => ?_
  · refine Eq.trans ?_ (Functor.map_comp_apply K (SimplexCategory.δ (1 : Fin 2)).op _ σ)
    exact congrArg (fun φ => K.map φ σ) (Quiver.Hom.unop_inj (by ext l; rfl))
  · refine (sigma_catValue_edgeElement p σ x t j v).trans ?_
    exact (sigma_edgeAct_start p σ _).trans
      (sigma_catValue_fibreInclusion p (K.δ 1 σ) x j v).symm

/-- The transport ends at the functor of the edge followed by the inclusion. -/
theorem ι₁_edgeTransport (σ : K _⦋1⦌) :
    ι₁ ≫ edgeTransport p σ =
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
        (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom ≫
        elements.fibreInclusion CatObj.forget p (K.δ 0 σ)) ≫ (fibre (catElements.proj p) _).ι := by
  ext e x
  let t : (Δ[1] : SSet.{u}).obj e := ((ι₁ : _ ⟶ (vertexValue p (K.δ 1 σ)).carrier ⊗ Δ[1]).app e x).2
  refine catElements_ext ?_ fun d j v => ?_
  · refine Eq.trans ?_ (Functor.map_comp_apply K (SimplexCategory.δ (0 : Fin 2)).op _ σ)
    exact congrArg (fun φ => K.map φ σ) (Quiver.Hom.unop_inj (by ext l; rfl))
  · refine (sigma_catValue_edgeElement p σ x t j v).trans ?_
    refine Eq.trans ?_ (sigma_catValue_fibreInclusion p (K.δ 0 σ) _ j v).symm
    let Φ : (vertexValue p (K.δ 1 σ)).carrier ⟶ (vertexValue p (K.δ 0 σ)).carrier :=
      (CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
        (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom
    exact (sigma_functor_app p σ _).symm.trans (congrArg (Sigma.mk _)
      (NatTrans.naturality_apply Φ (startOperator v) x))

/-- A coCartesian transformation from the inclusion ends at the functor of the edge. -/
theorem areNaturallyEquivalent_of_edgeTransformation (σ : K _⦋1⦌)
    {V : (vertexValue p (K.δ 1 σ)).carrier ⟶ (fibre (catElements.proj p) (K.δ 0 σ) : SSet.{u})}
    {h : (vertexValue p (K.δ 1 σ)).carrier ⊗ (Δ[1] : SSet.{u}) ⟶ catElements p}
    (hh : IsCoCartesianTransformation (catElements.proj p) σ h)
    (h₀ : ι₀ ≫ h =
      elements.fibreInclusion CatObj.forget p (K.δ 1 σ) ≫ (fibre (catElements.proj p) _).ι)
    (h₁ : ι₁ ≫ h = V ≫ (fibre (catElements.proj p) _).ι) :
    AreNaturallyEquivalent V
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K)
        (x₀ := ULift.up (K.δ 1 σ)) (x₁ := ULift.up (K.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom ≫
        elements.fibreInclusion CatObj.forget p (K.δ 0 σ)) :=
  Straightening.areNaturallyEquivalent_of_transformations
    (isCoCartesianFibration_catElementsProj p) rfl hh
    (isCoCartesianTransformation_edgeTransport p σ) (h₀.trans (ι₀_edgeTransport p σ).symm) h₁
    (ι₁_edgeTransport p σ)

/-- On values the functor that a diagram gives an edge agrees with every functor associated to
the edge in its elements. -/
theorem areNaturallyEquivalent_fibreInclusion_comp_associated {s t : K _⦋0⦌} (a : Edge s t)
    (F : (fibre (catElements.proj p) s : SSet.{u}) ⟶ fibre (catElements.proj p) t)
    (hF : IsAssociatedFunctor (catElements.proj p) a F) :
    AreNaturallyEquivalent (elements.fibreInclusion CatObj.forget p s ≫ F)
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj K) (ULift.up a.edge)
        (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map p)).hom ≫
        elements.fibreInclusion CatObj.forget p t) := by
  obtain ⟨h, ⟨hp, hc⟩, h₀, h₁⟩ := hF
  let β : (vertexValue p s).carrier ⟶ (fibre (catElements.proj p) s : SSet.{u}) :=
    elements.fibreInclusion CatObj.forget p s
  let H := β ▷ Δ[1] ≫ h
  have hH : IsCoCartesianTransformation (catElements.proj p) a.edge H := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Category.assoc, hp, whiskerRight_snd_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hc _
  have hH₀ : ι₀ ≫ H = β ≫ (fibre (catElements.proj p) s).ι := by
    rw [ι₀_comp_assoc, h₀]
  have hH₁ : ι₁ ≫ H = (β ≫ F) ≫ (fibre (catElements.proj p) t).ι := by
    rw [ι₁_comp_assoc, h₁, Category.assoc]
  change AreNaturallyEquivalent (β ≫ F) _
  generalize β ≫ F = V at hH₁ ⊢
  generalize H = G at hH hH₀ hH₁
  obtain ⟨σ, rfl, rfl⟩ := a
  exact areNaturallyEquivalent_of_edgeTransformation p σ hH hH₀ hH₁

end InfinityCat
