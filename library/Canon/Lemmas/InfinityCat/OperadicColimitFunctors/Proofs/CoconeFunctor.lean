import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CoconeFunctors
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEndsUnique
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# The functor of a cocone of infinity-categories

A cocone under a diagram of infinity-categories is a functor out of the elements of the diagram that
inverts transport.  There is one such functor, up to natural equivalence, and it is compatible with
restriction of the diagram.

## Main definitions and results

* `InfinityCat.IsFunctorOfCocone c i`: the functor `i` is the cocone `c`.
* `InfinityCat.exists_isFunctorOfCocone`: every cocone is a functor.
* `InfinityCat.IsFunctorOfCocone.restrict`: restriction of the diagram.
* `InfinityCat.IsFunctorOfCocone.areNaturallyEquivalent`: a cocone is one functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

open BarRealization
open FurtherTheory (partOf)

variable {K K' : SSet.{u}} {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {T : CatObj.{u}}

/-- Restriction of the cocone of a functor out of the elements. -/
theorem whiskerRight_mapCocone (r : K' ⟶ K) (i : catElements q ⟶ T.carrier)
    (hi : InvertsTransport q i)
    (hi' : InvertsTransport (SSet.uliftFunctor.{u + 1, u}.map r ≫ q)
      (elementsPull CatObj.forget r q ≫ i)) :
    SSet.uliftFunctor.{u + 1, u}.map r ▷ Δ[1] ≫ mapCocone q i hi = mapCocone _ _ hi' := by
  have hr : SSet.uliftFunctor.{u + 1, u}.map (r ▷ (Δ[1] : SSet.{u})) ≫
      SSet.uliftFunctor.{u + 1, u}.map (fst K (Δ[1] : SSet.{u})) ≫ q =
      SSet.uliftFunctor.{u + 1, u}.map (fst K' (Δ[1] : SSet.{u})) ≫
        SSet.uliftFunctor.{u + 1, u}.map r ≫ q := by
    rw [← Functor.map_comp_assoc, whiskerRight_fst, Functor.map_comp_assoc]
  refine Eq.trans (congrArg (liftedTime K' ≫ ·)
    (((coconeOfMap q i hi).comap (fst K Δ[1])).comp_glue (isBasedAt_constTime K T)
      (r ▷ Δ[1]))) ?_
  refine congrArg (liftedTime K' ≫ ·) (glue_congr T hr rfl (whiskerRight_snd _ _)
    fun e σ j d s => coconeFunctors_sigma_congr rfl fun d' θ x x' hx => ?_)
  refine congrArg (i.app d') ?_
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hx).2
  exact (elementsPull_coconeElement CatObj.forget r q σ.1 j _ x).symm

/-- A functor `i` out of the elements of a diagram of infinity-categories *is the cocone* `c` if it
inverts transport and `c` is equivalent to the cocone of `i`, by the identity of the apex. -/
def IsFunctorOfCocone (c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u})
    (i : catElements q ⟶ T.carrier) : Prop :=
  ∃ (hi : InvertsTransport q i) (h₀ : ι₀ ≫ c = q)
    (h₁ : ι₁ ≫ c = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T))
    (e : Edge (altSlice.coconeVertexOf c _ h₀ h₁)
      (altSlice.coconeVertexOf (mapCocone q i hi) _ (ι₀_mapCocone q i hi) (ι₁_mapCocone q i hi))),
    (altSlice.forget q).app _ e.edge = CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) T)

/-- **Every cocone is a functor** out of the elements of the diagram. -/
theorem exists_isFunctorOfCocone
    (c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ c = q)
    (h₁ : ι₁ ≫ c = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T)) :
    ∃ i : catElements q ⟶ T.carrier, IsFunctorOfCocone c i := by
  obtain ⟨i, hi, e, he⟩ := exists_edge_mapCocone c h₀ h₁
  exact ⟨i, hi, h₀, h₁, e, he⟩

/-- The edges of cocones over the degenerate edge of their apex are edges of cocones with this
apex. -/
theorem nonempty_edge_sliceOver (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})
    {x y : (altSlice p) _⦋0⦌} (e : Edge x y)
    (he : (altSlice.forget p).app _ e.edge =
      CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) T))
    {x' y' : (sliceOver (apexMap T) p) _⦋0⦌}
    (hx : (pullback.fst (altSlice.forget p) (apexMap T)).app _ x' = x)
    (hy : (pullback.fst (altSlice.forget p) (apexMap T)).app _ y' = y) : Nonempty (Edge x' y') := by
  have w : SSet.yonedaEquiv.symm e.edge ≫ altSlice.forget p =
      stdSimplex.isTerminalObj₀.from _ ≫ apexMap T := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he]
    exact Eq.trans (b := SSet.yonedaEquiv (SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T)))
      rfl (congrArg SSet.yonedaEquiv (comp_const _ _).symm)
  let E : (Δ[1] : SSet.{u + 1}) ⟶ sliceOver (apexMap T) p :=
    pullback.lift (SSet.yonedaEquiv.symm e.edge) _ w
  have hE : (pullback.fst (altSlice.forget p) (apexMap T)).app _ (SSet.yonedaEquiv E) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hs : ∀ a b : (Δ[0] : SSet.{u + 1}) _⦋0⦌, a = b := fun a b =>
    SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨Edge.mk (SSet.yonedaEquiv E) (pullback_simplex_ext ?_ (hs _ _))
    (pullback_simplex_ext ?_ (hs _ _))⟩
  · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hE).trans (e.src_eq.trans hx.symm))
  · exact (δ_naturality_apply _ _ _).trans ((congrArg _ hE).trans (e.tgt_eq.trans hy.symm))

namespace IsFunctorOfCocone

variable {c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}}

/-- Functors of cocones restrict. -/
theorem restrict {i : catElements q ⟶ T.carrier} (h : IsFunctorOfCocone c i) {r : K' ⟶ K}
    {q' : SSet.uliftFunctor.{u + 1, u}.obj K' ⟶ CatInfty.{u}}
    (hq : q' = SSet.uliftFunctor.{u + 1, u}.map r ≫ q) :
    IsFunctorOfCocone (SSet.uliftFunctor.{u + 1, u}.map r ▷ Δ[1] ≫ c) (partOf hq ≫ i) := by
  subst hq
  obtain ⟨hi, h₀, h₁, e, he⟩ := h
  have hi' : InvertsTransport (SSet.uliftFunctor.{u + 1, u}.map r ≫ q)
      (elementsPull CatObj.forget r q ≫ i) := fun a ha =>
    hi _ ((isTransportEdge_elementsPull CatObj.forget r q a).2 ha)
  have hv : ∀ {d : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}}
      {d' : SSet.uliftFunctor.{u + 1, u}.obj K' ⊗ Δ[1] ⟶ CatInfty.{u}}
      (k₀ : ι₀ ≫ d = q) (k₁ : ι₁ ≫ d = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T))
      (k₀' : ι₀ ≫ d' = SSet.uliftFunctor.{u + 1, u}.map r ≫ q)
      (k₁' : ι₁ ≫ d' = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T)),
      SSet.uliftFunctor.{u + 1, u}.map r ▷ Δ[1] ≫ d = d' →
      (altSlice.precompOf (SSet.uliftFunctor.{u + 1, u}.map r) rfl).app _
        (altSlice.coconeVertexOf d _ k₀ k₁) = altSlice.coconeVertexOf d' _ k₀' k₁' := by
    rintro d _ k₀ k₁ k₀' k₁' rfl
    refine altSlice.obj_ext ?_ rfl
    change (_ ▷ _) ▷ _ ≫ fst _ _ ▷ _ ≫ d = fst _ _ ▷ _ ≫ _ ▷ _ ≫ d
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst]
  refine ⟨hi', ?_, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, h₀]
  · exact (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) h₁).trans (comp_const _ _))
  · exact Edge.mk ((altSlice.precompOf (SSet.uliftFunctor.{u + 1, u}.map r) rfl).app _ e.edge)
      ((δ_naturality_apply _ _ _).symm.trans ((congrArg _ e.src_eq).trans (hv _ _ _ _ rfl)))
      ((δ_naturality_apply _ _ _).symm.trans ((congrArg _ e.tgt_eq).trans
        (hv _ _ _ _ (whiskerRight_mapCocone r i hi hi'))))
  · exact he

/-- A functor out of the elements that inverts transport is a point of the space of functors. -/
theorem homVertexEquiv_mem_transportMaps {C : Over K}
    {f : catElements (overDiagram q C) ⟶ T.carrier} (hf : InvertsTransport (overDiagram q C) f) :
    homVertexEquiv _ _ f ∈ (transportMaps q T C).obj (op ⦋0⦌) := by
  refine ⟨HigherCat.vertex_mem_core _ _, fun v a ha => ?_⟩
  exact hf a ha

/-- Functors of the same cocone are naturally equivalent, over the shape. -/
theorem areNaturallyEquivalent_overDiagram {C : Over K}
    {c : SSet.uliftFunctor.{u + 1, u}.obj C.left ⊗ Δ[1] ⟶ CatInfty.{u}}
    {j j' : catElements (overDiagram q C) ⟶ T.carrier}
    (h : IsFunctorOfCocone c j) (h' : IsFunctorOfCocone c j') : AreNaturallyEquivalent j j' := by
  obtain ⟨hj, h₀, h₁, e, he⟩ := h
  obtain ⟨hj', _, _, e', he'⟩ := h'
  have kC' : KanComplex (SSet.uliftFunctor.{u + 1, u}.obj (transportMaps q T C : SSet.{u})) :=
    kanComplex_transportFamily q T (op C)
  have : KanComplex (sliceOver (apexMap T) (overDiagram q C)) := kanComplex_coconeFamily q T (op C)
  have eτ := (isEquivalence_iff_isWeakEquivalence (toCoconesApp q T C)).2
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_toCoconesApp T))
  obtain ⟨-, -, R, ⟨H, k₀, k₁, -⟩, -⟩ := eτ
  -- the functors as points of the space of functors
  let g : ∀ {f : catElements (overDiagram q C) ⟶ T.carrier}, InvertsTransport (overDiagram q C) f →
    (SSet.uliftFunctor.{u + 1, u}.obj (transportMaps q T C : SSet.{u})) _⦋0⦌ :=
      fun hf => ⟨⟨_, homVertexEquiv_mem_transportMaps hf⟩⟩
  -- the cocone as a point of the space of cocones
  let G := fst (SSet.uliftFunctor.{u + 1, u}.obj C.left) (Δ[0] : SSet.{u + 1}) ▷ Δ[1] ≫ c
  let c₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have g₀ : ι₀ ≫ G = fst _ _ ≫ overDiagram q C := (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) h₀)
  have g₁ : ι₁ ≫ G = snd _ _ ≫ c₀ ≫ apexMap T :=
    (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) h₁).trans ((comp_const _ _).trans
      ((comp_const _ _).symm.trans (congrArg (snd _ _ ≫ ·) (comp_const c₀ _).symm))))
  let s : (sliceOver (apexMap T) (overDiagram q C)) _⦋0⦌ :=
    SSet.yonedaEquiv (sliceOver.hom G c₀ g₀ g₁)
  have key : ∀ {f : catElements (overDiagram q C) ⟶ T.carrier}
      (hf : InvertsTransport (overDiagram q C) f)
      (e : Edge (altSlice.coconeVertexOf c _ h₀ h₁) (altSlice.coconeVertexOf (mapCocone _ f hf) _
        (ι₀_mapCocone _ f hf) (ι₁_mapCocone _ f hf))),
      (altSlice.forget _).app _ e.edge =
        CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) T) →
      Nonempty (Edge s ((toCoconesApp q T C).app _ (g hf))) := fun {f} hf e he => by
    refine nonempty_edge_sliceOver _ e he
      (fst_app_yonedaEquiv_hom h₀ h₁ rfl (comp_const _ _) g₀ g₁) ?_
    have hv : ∀ {f' : catElements (overDiagram q C) ⟶ T.carrier}
        (hf' : InvertsTransport (overDiagram q C) f'), f' = f →
        altSlice.coconeVertexOf (mapCocone _ f' hf') _ (ι₀_mapCocone _ f' hf')
          (ι₁_mapCocone _ f' hf') = altSlice.coconeVertexOf (mapCocone _ f hf) _
            (ι₀_mapCocone _ f hf) (ι₁_mapCocone _ f hf) := by
      rintro f' hf' rfl
      rfl
    exact (fst_app_yonedaEquiv_hom _ _ (transportCylinder_eq_mapCocone _) (comp_const _ _)
      (ι₀_transportCylinder q T _) (ι₁_transportCylinder q T _)).trans
      (hv (invertsTransport_symm _) ((homVertexEquiv _ _).symm_apply_apply f))
  obtain ⟨a⟩ := key hj e he
  obtain ⟨a'⟩ := key hj' e' he'
  obtain ⟨b⟩ := SSet.KanHomotopy.exists_edge_symm a
  obtain ⟨d⟩ := SSet.KanHomotopy.exists_edge_trans b a'
  obtain ⟨r⟩ := SSet.KanHomotopy.exists_edge_symm (MapEdge.component H k₀ k₁ (g hj'))
  obtain ⟨t⟩ := SSet.KanHomotopy.exists_edge_trans (MapEdge.component H k₀ k₁ (g hj)) (d.map R)
  obtain ⟨t⟩ := SSet.KanHomotopy.exists_edge_trans t r
  have ht := FoundationalLemmas.PrL.areNaturallyEquivalent_of_isInvertibleEdge
    (e := SSet.Edge.mk (x₀ := homVertexEquiv _ _ j) (x₁ := homVertexEquiv _ _ j') t.edge.down.1
      (congrArg (fun z => z.down.1) t.src_eq) (congrArg (fun z => z.down.1) t.tgt_eq))
    (isInvertibleEdge_of_edge_eq (Functor.map_id_apply _ _ _) (t.edge.down.2.1 (𝟙 _)))
  exact cast (congrArg₂ AreNaturallyEquivalent ((homVertexEquiv _ _).symm_apply_apply j)
    ((homVertexEquiv _ _).symm_apply_apply j')) ht

/-- **A cocone is one functor**, up to natural equivalence. -/
theorem areNaturallyEquivalent {i i' : catElements q ⟶ T.carrier} (h : IsFunctorOfCocone c i)
    (h' : IsFunctorOfCocone c i') : AreNaturallyEquivalent i i' := by
  have key : ∀ p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u},
      overDiagram q (Over.mk (𝟙 K)) = p → ∀ {j j' : catElements p ⟶ T.carrier},
        IsFunctorOfCocone c j → IsFunctorOfCocone c j' → AreNaturallyEquivalent j j' := by
    rintro _ rfl j j' hj hj'
    exact areNaturallyEquivalent_overDiagram (q := q) (C := Over.mk (𝟙 K)) hj hj'
  exact key q ((congrArg (· ≫ q) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp q)) h
    h'

end IsFunctorOfCocone

end InfinityCat
