import Canon.Lemmas.InfinityCat.BarRealization.CocontinuousEdges
import Canon.Lemmas.InfinityCat.BarRealization.JoinedCocones
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CatLegs

/-!
# Cocones of infinity-categories as functors out of the elements

Every cocone under a diagram of infinity-categories is equivalent to that of a functor out of the
elements of the diagram that inverts the transport edges.

## Main results

* `InfinityCat.BarRealization.exists_edge_mapCocone`: cocones are functors out of the elements.
* `InfinityCat.BarRealization.exists_isColimitCocone_mapCocone`: so are colimit cocones along
  cocontinuous functors.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits

namespace InfinityCat.BarRealization

/-- The cocone of a family over a point given by a cylinder. -/
theorem fst_app_yonedaEquiv_hom {D K N : SSet.{u}} {π : K ⟶ D} {q : N ⟶ D} {h : N ⊗ Δ[1] ⟶ D}
    {x : D _⦋0⦌} (h₀ : ι₀ ≫ h = q) (h₁ : ι₁ ≫ h = SSet.const x)
    {G : (N ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1] ⟶ D} (hG : G = fst N Δ[0] ▷ Δ[1] ≫ h)
    {c : (Δ[0] : SSet.{u}) ⟶ K} (hc : c ≫ π = SSet.const x) (g₀ : ι₀ ≫ G = fst N _ ≫ q)
    (g₁ : ι₁ ≫ G = snd N _ ≫ c ≫ π) :
    (pullback.fst (altSlice.forget q) π).app _ (SSet.yonedaEquiv (sliceOver.hom G c g₀ g₁)) =
      altSlice.coconeVertexOf h x h₀ h₁ := by
  rw [← SSet.yonedaEquiv_comp, sliceOver.hom, pullback.lift_fst]
  refine altSlice.obj_ext ?_ ?_
  · subst hG
    exact congrArg (· ≫ h) ((comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ Δ[1]) (whiskerLeft_fst _ _)))
  · exact (congrArg (_ ≫ ·) hc).trans (comp_const _ _)

section OverDiagram

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {C : Over K}
  {T : CatObj.{u}}

/-- **Cocones are functors out of the elements**, for a diagram on a shape over the shape: every
cocone is equivalent to that of a functor that inverts the transport edges. -/
theorem exists_edge_mapCocone_overDiagram
    (c : SSet.uliftFunctor.{u + 1, u}.obj C.left ⊗ Δ[1] ⟶ CatInfty.{u})
    (h₀ : ι₀ ≫ c = overDiagram p C)
    (h₁ : ι₁ ≫ c = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T)) :
    ∃ (i : catElements (overDiagram p C) ⟶ T.carrier) (hi : InvertsTransport (overDiagram p C) i)
      (e : Edge (altSlice.coconeVertexOf c _ h₀ h₁)
        (altSlice.coconeVertexOf (mapCocone _ i hi) _ (ι₀_mapCocone _ i hi) (ι₁_mapCocone _ i hi))),
      (altSlice.forget _).app _ e.edge =
        CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) T) := by
  have kC' : KanComplex (SSet.uliftFunctor.{u + 1, u}.obj (transportMaps p T C : SSet.{u})) :=
    kanComplex_transportFamily p T (op C)
  have : KanComplex (sliceOver (apexMap T) (overDiagram p C)) := kanComplex_coconeFamily p T (op C)
  have eτ := (isEquivalence_iff_isWeakEquivalence (toCoconesApp p T C)).2
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_toCoconesApp T))
  let G := fst (SSet.uliftFunctor.{u + 1, u}.obj C.left) (Δ[0] : SSet.{u + 1}) ▷ Δ[1] ≫ c
  let c₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have g₀ : ι₀ ≫ G = fst _ _ ≫ overDiagram p C := (ι₀_comp_assoc _ _).trans (congrArg (_ ≫ ·) h₀)
  have g₁ : ι₁ ≫ G = snd _ _ ≫ c₀ ≫ apexMap T :=
    (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) h₁).trans ((comp_const _ _).trans
      ((comp_const _ _).symm.trans (congrArg (snd _ _ ≫ ·) (comp_const c₀ _).symm))))
  let s : (sliceOver (apexMap T) (overDiagram p C)) _⦋0⦌ :=
    SSet.yonedaEquiv (sliceOver.hom G c₀ g₀ g₁)
  obtain ⟨-, -, R, -, hR⟩ := eτ
  obtain ⟨H, k₀, k₁, -⟩ := hR.symm
  let g := (R.app _ s).down
  let e := (MapEdge.component H k₀ k₁ s).map (pullback.fst (altSlice.forget _) (apexMap T))
  refine ⟨(homVertexEquiv _ _).symm g.1, invertsTransport_symm g,
    Edge.mk e.edge (e.src_eq.trans ?_) (e.tgt_eq.trans ?_), ?_⟩
  · exact fst_app_yonedaEquiv_hom h₀ h₁ rfl (comp_const _ _) g₀ g₁
  · exact fst_app_yonedaEquiv_hom _ _ (transportCylinder_eq_mapCocone g) (comp_const _ _)
      (ι₀_transportCylinder p T g) (ι₁_transportCylinder p T g)
  · exact congrArg (fun φ => φ.app _ (MapEdge.component H k₀ k₁ s).edge)
      (pullback.condition (f := altSlice.forget (overDiagram p C)) (g := apexMap T))

end OverDiagram

variable {K : SSet.{u}} {Q : SSet.{u} → Prop} {T : CatObj.{u}}

/-- **Cocones are functors out of the elements**: every cocone of infinity-categories is equivalent
to that of a functor out of the elements of the diagram that inverts the transport edges. -/
theorem exists_edge_mapCocone {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ CatInfty.{u}) (h₀ : ι₀ ≫ c = q)
    (h₁ : ι₁ ≫ c = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T)) :
    ∃ (i : catElements q ⟶ T.carrier) (hi : InvertsTransport q i)
      (e : Edge (altSlice.coconeVertexOf c _ h₀ h₁)
        (altSlice.coconeVertexOf (mapCocone q i hi) _ (ι₀_mapCocone q i hi) (ι₁_mapCocone q i hi))),
      (altSlice.forget q).app _ e.edge =
        CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) T) := by
  have key : ∀ p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u},
      overDiagram q (Over.mk (𝟙 K)) = p → ∀ h₀ : ι₀ ≫ c = p,
        ∃ (i : catElements p ⟶ T.carrier) (hi : InvertsTransport p i)
          (e : Edge (altSlice.coconeVertexOf c _ h₀ h₁) (altSlice.coconeVertexOf
            (mapCocone p i hi) _ (ι₀_mapCocone p i hi) (ι₁_mapCocone p i hi))),
          (altSlice.forget p).app _ e.edge =
            CatInfty.{u}.σ 0 (CoherentNerve.vertexOf (C := CatObj.{u}) T) := by
    rintro _ rfl h₀
    exact exists_edge_mapCocone_overDiagram (p := q) (C := Over.mk (𝟙 K)) c h₀ h₁
  exact key q ((congrArg (· ≫ q) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp q)) h₀

/-- **Colimits are functors out of the elements.** An object that is the apex of a colimit cocone in
an infinity-category of infinity-categories in the class `Q` and cocontinuous functors is the apex
of the colimit cocone of a functor out of the elements of the diagram. -/
theorem exists_isColimitCocone_mapCocone
    {B : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} (hB : B ≫ (edgeSubcomplex _ _).ι = q)
    (hT : CoherentNerve.vertexOf (C := CatObj.{u}) T ∈
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).obj (op ⦋0⦌))
    {c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶
      (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})}
    (h₀ : ι₀ ≫ c = B) (hc : IsColimitCocone c ⟨_, hT⟩) :
    ∃ (i : catElements q ⟶ T.carrier) (hi : InvertsTransport q i)
      (c' : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶
        (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q) : SSet.{u + 1})),
      c' ≫ (edgeSubcomplex _ _).ι = mapCocone q i hi ∧ IsColimitCocone c' ⟨_, hT⟩ := by
  have : Quasicategory CatInfty.{u} :=
    SSet.simplicialNerve_isQuasicategory CatObj.{u} CatObj.kanComplex_sHom
  have k₀ : ι₀ ≫ c ≫ (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).ι = q :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans hB)
  have k₁ : ι₁ ≫ c ≫ (edgeSubcomplex CatInfty.{u} (cocontinuousEdges.{w} Q)).ι =
      SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc.1).trans (const_comp _ _))
  obtain ⟨i, hi, e, he⟩ := exists_edge_mapCocone _ k₀ k₁
  exact ⟨i, hi, exists_isColimitCocone_of_edge cocontinuousEdges_comp cocontinuousEdges_of_constant
    hc k₀ k₁ (ι₀_mapCocone _ i hi) (ι₁_mapCocone _ i hi) e he⟩

end InfinityCat.BarRealization
