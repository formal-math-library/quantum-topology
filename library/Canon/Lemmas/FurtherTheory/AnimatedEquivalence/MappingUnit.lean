import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingAction
import Canon.Lemmas.InfinityCat.CoherentBottomMap
import Canon.Lemmas.InfinityCat.CoherentNerveClasses

/-!
# The mapping objects of a simplicial category in its coherent nerve

A simplex of maps from `X` to `Y` in a simplicial category gives a family of edges of the coherent
nerve: the constant family at `Y`, precomposed at the bottom.  The resulting map from the mapping
object to the mapping space of the coherent nerve is natural in simplicial functors, and it is
bijective on vertices.

## Main definitions and results

* `FurtherTheory.AnimatedEquivalence.mappingUnit`: the map.
* `FurtherTheory.AnimatedEquivalence.mappingUnit_push`: it is natural.
* `FurtherTheory.AnimatedEquivalence.bijective_mappingUnit_zero`: it is bijective on vertices.
-/

universe v u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat SimplicialCategory CoherentNerve

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {L : SSet.{max u v}}

/-- A constant map to the coherent nerve is constant over `0`. -/
theorem isConstantAtZero_const (m : C) (τ : L ⟶ Δ[1]) :
    BottomTransfer.IsConstantAtZero (fun _ : PUnit.{1} => m) ⟨⟩
      (fun _ => (SSet.const (vertexOf m) : L ⟶ SimplicialNerve C)) τ :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The constant family, precomposed at the bottom with a family of maps. -/
abbrev bottomFamily {X Y : C} (e : L ⟶ liftedHom X Y) : L ⊗ Δ[1] ⟶ SimplicialNerve C :=
  BottomAction.nerveMap (fst L Δ[1] ≫ e) (isConstantAtZero_const Y (snd L Δ[1]))

/-- The family starts at the source. -/
theorem ι₀_bottomFamily {X Y : C} (e : L ⟶ liftedHom X Y) :
    ι₀ ≫ bottomFamily e = SSet.const (vertexOf X) := by
  ext d x
  exact BottomAction.nerveMap_app_of_zero (fst L Δ[1] ≫ e)
    (isConstantAtZero_const Y (snd L Δ[1])) ((ι₀ : L ⟶ L ⊗ Δ[1]).app d x) fun _ => rfl

/-- The family ends at the target. -/
theorem ι₁_bottomFamily {X Y : C} (e : L ⟶ liftedHom X Y) :
    ι₁ ≫ bottomFamily e = SSet.const (vertexOf Y) := by
  ext d x
  exact BottomAction.nerveMap_app_of_one (fst L Δ[1] ≫ e)
    (isConstantAtZero_const Y (snd L Δ[1])) ((ι₁ : L ⟶ L ⊗ Δ[1]).app d x) fun _ => rfl

/-- A family of maps gives a family of edges of the coherent nerve. -/
theorem exists_mappingFamily (X Y : C) : ∃ ν : liftedHom X Y ⟶
    SSet.mapSpace (SimplicialNerve C) (vertexOf X) (vertexOf Y),
    MapSpace.family ν = bottomFamily (𝟙 (liftedHom X Y)) :=
  MapSpace.exists_family_eq _ (ι₀_bottomFamily (𝟙 (liftedHom X Y)))
    (ι₁_bottomFamily (𝟙 (liftedHom X Y)))

/-- The mapping object, in the mapping space of the coherent nerve. -/
def mappingUnit (X Y : C) : liftedHom X Y ⟶
    SSet.mapSpace (SimplicialNerve C) (vertexOf X) (vertexOf Y) :=
  (exists_mappingFamily X Y).choose

/-- The family of a map to the mapping object. -/
theorem family_mappingUnit {X Y : C} (e : L ⟶ liftedHom X Y) :
    MapSpace.family (e ≫ mappingUnit X Y) = bottomFamily e := by
  rw [MapSpace.family_comp, mappingUnit, (exists_mappingFamily X Y).choose_spec]
  exact BottomAction.comp_nerveMap _ _ _

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- The mapping unit is natural in simplicial functors. -/
theorem mappingUnit_push (X Y : C) :
    mappingUnit X Y ≫ push (mapOfEnriched G) (mapOfEnriched_vertexOf G X)
      (mapOfEnriched_vertexOf G Y) =
    SSet.uliftFunctor.{u, v}.map (G.map X Y) ≫ mappingUnit (G.obj X) (G.obj Y) := by
  refine MapSpace.hom_ext_family ?_
  rw [family_push, family_mappingUnit, ← Category.id_comp (mappingUnit X Y), family_mappingUnit]
  exact BottomAction.nerveMap_comp_mapOfEnriched G _ _ _

/-! ### Vertices -/

/-- An edge is constant at its source on the simplices over `0`. -/
theorem edge_app_of_zero {N : SSet.{w}} {x y : N _⦋0⦌} (e : SSet.Edge x y) {d : SimplexCategoryᵒᵖ}
    (θ : (Δ[1] : SSet.{w}).obj d) (hθ : ∀ k, SSet.stdSimplex.objEquiv θ k = 0) :
    (SSet.yonedaEquiv.symm e.edge).app d θ =
      N.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x := by
  have h : SSet.stdSimplex.objEquiv θ =
      SimplexCategory.const d.unop ⦋0⦌ 0 ≫ SimplexCategory.δ 1 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hθ))
  have h' : (SSet.yonedaEquiv.symm e.edge).app d θ =
      N.map (SSet.stdSimplex.objEquiv θ).op e.edge := rfl
  rw [h', h, op_comp, Functor.map_comp_apply]
  exact congrArg _ e.src_eq

/-- An edge is constant at its target on the simplices over `1`. -/
theorem edge_app_of_one {N : SSet.{w}} {x y : N _⦋0⦌} (e : SSet.Edge x y) {d : SimplexCategoryᵒᵖ}
    (θ : (Δ[1] : SSet.{w}).obj d) (hθ : ∀ k, SSet.stdSimplex.objEquiv θ k = 1) :
    (SSet.yonedaEquiv.symm e.edge).app d θ =
      N.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y := by
  have h : SSet.stdSimplex.objEquiv θ =
      SimplexCategory.const d.unop ⦋0⦌ 0 ≫ SimplexCategory.δ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hθ))
  have h' : (SSet.yonedaEquiv.symm e.edge).app d θ =
      N.map (SSet.stdSimplex.objEquiv θ).op e.edge := rfl
  rw [h', h, op_comp, Functor.map_comp_apply]
  exact congrArg _ e.tgt_eq

/-- The leg of the constant family is the identity. -/
theorem sigma_sComp_leg {X Y : C} {d : SimplexCategoryᵒᵖ} (x : (L ⊗ Δ[1]).obj d)
    (a b : ULift.{v} (Fin (d.unop.len + 1))) (ha : thr (snd L Δ[1]) x a = 0)
    (hb : thr (snd L Δ[1]) x b = 1) {d' : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d')
    (q : (sHom X Y).obj d') :
    (⟨X, _, sComp q (((isConstantAtZero_const Y (snd L Δ[1])).isBottomed x).leg ha hb w ⟨⟩)⟩ :
      Σ P Q : C, (sHom P Q).obj d') = ⟨X, Y, q⟩ := by
  have hl : ((isConstantAtZero_const Y (snd L Δ[1])).isBottomed x).leg ha hb w ⟨⟩ = sId Y d' :=
    eq_of_heq ((Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (mk_sCast _ _ _ |>.trans
      (vertexOf_sigma Y _ _
        (Chains.push (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap w)))).2)).2)
  exact congrArg (fun z => (⟨X, Y, z⟩ : Σ P Q : C, (sHom P Q).obj d'))
    ((congrArg (sComp q) hl).trans (sComp_id q))

/-- The family of a single map is its edge. -/
theorem bottomFamily_const {X Y : C} (f : X ⟶ Y) :
    bottomFamily (SSet.const ⟨homEquiv' X Y f⟩ : L ⟶ liftedHom X Y) =
      snd L Δ[1] ≫ SSet.yonedaEquiv.symm (nerveEdge f).edge := by
  refine BottomAction.nerveMap_eq _ _ _ (fun d x hx => ?_) (fun d x hx => ?_)
    fun d x a b ha hb d' w => ?_
  · exact edge_app_of_zero (nerveEdge f) x.2 fun k => hx ⟨k⟩
  · exact (edge_app_of_one (nerveEdge f) x.2 fun k => hx ⟨k⟩).symm
  · refine (sigma_sComp_leg x a b ha hb w _).trans ?_
    have h : a.down ≤ b.down := ULift.down_le.2 (SimplicialThickening.Path.le (w.obj 0))
    have key : ∀ (i j : Fin 2) (hij : i ≤ j), i = 0 → j = 1 →
        (⟨_, _, (ComposableArrows.mk₁ f).map (homOfLE hij)⟩ : Σ P Q : C, P ⟶ Q) = ⟨X, Y, f⟩ := by
      rintro _ _ _ rfl rfl
      rfl
    exact (congrArg (fun m : Σ P Q : C, P ⟶ Q =>
      (⟨m.1, m.2.1, constSimplex m.2.2 d'⟩ : Σ P Q : C, (sHom P Q).obj d'))
        (key _ _ ((SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone h) ha hb)).symm

/-- A cylinder on the point is the edge it gives. -/
theorem exists_edge_of_cylinder {N : SSet.{w}} {x y : N _⦋0⦌}
    (F : (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ N) (h₀ : ι₀ ≫ F = SSet.const x)
    (h₁ : ι₁ ≫ F = SSet.const y) :
    ∃ e : SSet.Edge x y, F = snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  let s := lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ F
  have hs : snd (Δ[0] : SSet.{w}) Δ[1] ≫
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv s) ?_ ?_, ?_⟩
  · refine (NatTrans.naturality_apply s _ _).symm.trans (Eq.trans (congrArg (F.app _) ?_)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (SSet.const_app_vertex _ _)))
    exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  · refine (NatTrans.naturality_apply s _ _).symm.trans (Eq.trans (congrArg (F.app _) ?_)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌))
        (SSet.stdSimplex.obj₀Equiv.symm 0)).trans (SSet.const_app_vertex _ _)))
    exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  · refine Eq.trans ?_ (congrArg (snd Δ[0] Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply s).symm)
    exact ((Category.id_comp F).symm.trans (congrArg (· ≫ F) hs.symm)).trans (Category.assoc _ _ _)

/-- The vertices of the mapping space are the maps. -/
theorem bijective_mappingUnit_zero (X Y : C) :
    Function.Bijective ((mappingUnit X Y).app (op ⦋0⦌)) := by
  have hF : ∀ f : X ⟶ Y, MapSpace.family (SSet.const ((mappingUnit X Y).app _ ⟨homEquiv' X Y f⟩) :
      Δ[0] ⟶ SSet.mapSpace (SimplicialNerve C) (vertexOf X) (vertexOf Y)) =
        snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (nerveEdge f).edge := fun f => by
    refine (congrArg MapSpace.family (const_comp _ (mappingUnit X Y)).symm).trans ?_
    rw [family_mappingUnit, bottomFamily_const]
  constructor
  · rintro ⟨x⟩ ⟨y⟩ h
    obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective x
    obtain ⟨g, rfl⟩ := (homEquiv' X Y).surjective y
    have h' := (hF f).symm.trans
      ((congrArg (fun z => MapSpace.family (SSet.const z)) h).trans (hF g))
    have h'' := congrArg
      (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ ·) h'
    simp only [lift_snd_assoc, Category.id_comp] at h''
    rw [nerveEdge_injective (SSet.yonedaEquiv.symm.injective h'')]
  · intro y
    let φ : Δ[0] ⟶ SSet.mapSpace (SimplicialNerve C) (vertexOf X) (vertexOf Y) := SSet.const y
    obtain ⟨e, he⟩ := exists_edge_of_cylinder (MapSpace.family φ) (MapSpace.ι₀_family φ)
      (MapSpace.ι₁_family φ)
    obtain ⟨f, hf⟩ := exists_nerveEdge_eq e
    refine ⟨⟨homEquiv' X Y f⟩, ?_⟩
    have h := MapSpace.hom_ext_family ((hF f).trans ((congrArg (fun z =>
      snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm z) hf).trans he.symm))
    let o : (Δ[0] : SSet.{max u v}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    exact (SSet.const_app_vertex _ o).symm.trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) o).trans
        (SSet.const_app_vertex _ _))

end FurtherTheory.AnimatedEquivalence
