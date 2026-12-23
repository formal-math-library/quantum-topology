/-
The action of a monad on its modules as a natural transformation.
-/
import Canon.Lemmas.InfinityCat.Monadicity.ModuleSections

/-!
# The action as a natural transformation

The values of a module over a monad `T` at the two edges of `N(Δᵒᵖ)` from `[1]` to `[0]`, pushed
into the value at `[0]`, give two natural transformations to the forgetful functor: the edge at the
last vertex from the value `inner` at `[1]`, and the action from `T ∘ inner`.

## Main definitions and results

* `InfinityCat.Monadicity.moduleTransformation`: the transformation of an edge.
* `InfinityCat.Monadicity.moduleInner`: the value at `[1]`.
* `InfinityCat.Monadicity.ι₀_moduleTransformation_action`: the source of the action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {C : SSet.{u}} (T : (monads C) _⦋0⦌)

/-- Pushing to the last value moves only along an equality at simplices through the last
vertex. -/
theorem exists_pushLast_app_eq {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}
    {n : SimplexCategory} (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}}
    (g : A ⟶ stdSimplex.obj n) (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b) {k : SimplexCategory} (a : A.obj (op k))
    (ha : (stdSimplex.objEquiv (g.app (op k) a)).toOrderHom (Fin.last k.len) = Fin.last n.len) :
    ∃ e, (pushLast b g σ h).app (op k) a =
      (F.map (eqToHom e)).app (op k) ((simplexAt σ a).family k (𝟙 k)) := by
  have key : ∀ (j : Fin (n.len + 1)) (hj : j ≤ Fin.last n.len), j = Fin.last n.len →
      ∃ e, (chainAt b (topSimplex n)).map (homOfLE hj) = eqToHom e := by
    rintro j hj rfl
    exact ⟨rfl, (congrArg _ (Subsingleton.elim _ (𝟙 _))).trans ((chainAt b _).map_id _)⟩
  obtain ⟨e, he⟩ := key _ (Fin.le_last _) ha
  have hc : (simplexAt σ a).chain.obj (Fin.last k.len) = lastObj b (g.app (op k) a) :=
    congrArg (fun c : ComposableArrows I k.len => c.obj (Fin.last _)) (simplexAt_chain σ h a)
  refine ⟨hc.trans ((congrArg (lastObj b) (eq_map_topSimplex _).symm).trans
    ((lastObj_map b _ _).trans e)), ?_⟩
  rw [pushLast_app, toLast, lastTransition, he, eqToHom_trans, eqToHom_trans]
  exact map_eqToHom_lastValue _ _ _

/-- An equality of objects keeps marked entries. -/
theorem evaluationDiagram_eqToHom_snd {I J : SmallDeltaOp.{u}} (h : I = J)
    {k : SimplexCategoryᵒᵖ} (w : ((evaluationDiagram C).obj I).obj k) :
    (((evaluationDiagram C).map (eqToHom h)).app k w).2 = w.2 := by
  subst h
  rw [eqToHom_refl, (evaluationDiagram C).map_id]
  rfl

/-- The edge of `N(Δᵒᵖ)` of a map `[0] → [1]`. -/
def unitEdge (i : Fin 2) : (Δ[1] : SSet.{u}) ⟶ NDelta.{u} 1 :=
  SSet.yonedaEquiv.symm (NDelta.edgeOf (SimplexCategory.δ i)).edge

/-- The values of modules over an edge from `[1]` to `[0]`. -/
def edgeValues (i : Fin 2) : monadModules C T ⊗ Δ[1] ⟶ evaluationTotal C :=
  lift (snd _ _ ≫ unitEdge i) (fst _ _) ≫ uncurry (monadModulesι T)

/-- They lie over the values of the monad. -/
theorem edgeValues_action (i : Fin 2) :
    edgeValues T i ≫ evaluationAction C =
      (snd _ _ ≫ unitEdge i) ≫ (homVertexEquiv (NDelta.{u} 1) (compositionTotal C)).symm T.1 := by
  rw [edgeValues, Category.assoc, uncurry_monadModulesι_comp, lift_fst_assoc]
  rfl

/-- They lie over the edge. -/
theorem edgeValues_proj (i : Fin 2) :
    edgeValues T i ≫ Export.relativeNerve.proj (evaluationDiagram C) =
      snd (monadModules C T) Δ[1] ≫ unitEdge i ≫ SmallDeltaOp.fromNDelta := by
  have h : edgeValues T i ≫ (Export.relativeNerve.proj (evaluationDiagram C) ≫
      SmallDeltaOp.toNDelta) = snd _ _ ≫ unitEdge i := by
    rw [← evaluationAction_comp, ← Category.assoc, edgeValues_action, Category.assoc,
      homVertexEquiv_symm_comp, Category.comp_id]
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, SmallDeltaOp.toNDelta_fromNDelta,
    Category.comp_id]

variable (C) in
/-- The marked entries of a value of the evaluation diagram. -/
abbrev markedCoordinate (I : SmallDeltaOp.{u}) : (evaluationDiagram C).obj I ⟶ C :=
  snd (endofunctorPower C I.len) C

/-- The marked entry of a value is the second component. -/
theorem markedCoordinate_app (I : SmallDeltaOp.{u}) {k : SimplexCategoryᵒᵖ}
    (w : ((evaluationDiagram C).obj I).obj k) : (markedCoordinate C I).app k w = w.2 :=
  rfl

/-- The value over `[1] → [0]` pushed into `C`, as a transformation. -/
def moduleTransformation (i : Fin 2) : monadModules C T ⊗ Δ[1] ⟶ C :=
  pushLast (n := ⦋1⦌) (unitEdge i ≫ SmallDeltaOp.fromNDelta) (snd _ _) (edgeValues T i)
    (edgeValues_proj T i) ≫ markedCoordinate C _

/-- At simplices through the end `1` it is the marked entry. -/
theorem moduleTransformation_app_of_last (i : Fin 2) {k : SimplexCategory}
    (z : (monadModules C T ⊗ Δ[1]).obj (op k))
    (hz : (stdSimplex.objEquiv z.2).toOrderHom (Fin.last k.len) = 1) :
    (moduleTransformation T i).app (op k) z = markedEntry ((edgeValues T i).app (op k) z) := by
  obtain ⟨e, he⟩ := exists_pushLast_app_eq (n := ⦋1⦌) (unitEdge i ≫ SmallDeltaOp.fromNDelta)
    (snd _ _) (edgeValues T i) (edgeValues_proj T i) z hz
  rw [moduleTransformation, NatTrans.comp_app, ConcreteCategory.comp_apply, he,
    markedCoordinate_app]
  exact evaluationDiagram_eqToHom_snd (k := op k) e _

/-- Its end at `1` is the forgetful map. -/
theorem ι₁_moduleTransformation (i : Fin 2) :
    ι₁ ≫ moduleTransformation T i = monadModulesForget C T := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨k⟩ := k
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (moduleTransformation_app_of_last T i ((ι₁ : monadModules C T ⟶ _).app (op k) x) ?_).trans
    (Eq.trans ?_ (monadModulesForget_app T x).symm)
  · rfl
  refine congrArg markedEntry ?_
  have e : ι₁ ≫ edgeValues T i =
      monadModulesι T ≫ evalVertex (evaluationTotal C) (NDelta.pt fun _ => ⦋0⦌) := by
    rw [edgeValues, MonoidalClosed.uncurry_eq, evalVertex, comp_lift_assoc,
      comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp, comp_const, Category.comp_id,
      lift_whiskerLeft_assoc, Category.id_comp]
    refine congrArg (fun v => lift (SSet.const v) (monadModulesι T) ≫ (ihom.ev _).app _) ?_
    exact (yonedaEquiv_symm_app_one _).trans (Edge.tgt_eq _)
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op k)) x
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at e'
  exact e'.trans rfl

/-- The simplex with one more vertex over the end `1`. -/
def stepUp (k : ℕ) : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => if j = Fin.last (k + 1) then 1 else 0, fun a b hab => by
      by_cases ha : a = Fin.last (k + 1)
      · have hb : b = Fin.last (k + 1) := Fin.last_le_iff.1 (ha ▸ hab)
        simp [ha, hb]
      · simp [ha]⟩

/-- A simplex of modules with the extended interval. -/
def extended {k : ℕ} (x : (monadModules C T).obj (op ⦋k⦌)) :
    (monadModules C T ⊗ Δ[1]).obj (op ⦋k + 1⦌) :=
  ((monadModules C T).map (SimplexCategory.σ (Fin.last k)).op x,
    stdSimplex.objEquiv.symm (stepUp k))

/-- Its face without the last vertex lies over the end `0`. -/
theorem map_extended {k : ℕ} (x : (monadModules C T).obj (op ⦋k⦌)) :
    (monadModules C T ⊗ Δ[1]).map (SimplexCategory.δ (Fin.last (k + 1))).op (extended T x) =
      (ι₀ : monadModules C T ⟶ _).app (op ⦋k⦌) x := by
  refine Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun j => ?_)
  · refine ((monadModules C T).map_comp_apply _ _ x).symm.trans ?_
    rw [← op_comp, SimplexCategory.δ_comp_σ_succ' (i := Fin.last k) (Fin.succ_last k).symm, op_id,
      Functor.map_id_apply]
    rfl
  · exact (if_neg (by simp [SimplexCategory.δ, Fin.succAbove_last, (Fin.castSucc_lt_last j).ne])).trans rfl

/-- The value at `[1]` of a module. -/
def moduleInner : monadModules C T ⟶ C :=
  ι₀ ≫ moduleTransformation T 0

/-- The value at an end `0` is read off the extended simplex. -/
theorem ι₀_moduleTransformation_app (i : Fin 2) {k : ℕ} (x : (monadModules C T).obj (op ⦋k⦌)) :
    (ι₀ ≫ moduleTransformation T i).app (op ⦋k⦌) x =
      C.map (SimplexCategory.δ (Fin.last (k + 1))).op
        (markedEntry ((edgeValues T i).app _ (extended T x))) := by
  rw [← moduleTransformation_app_of_last T i (extended T x) (if_pos rfl)]
  exact (congrArg ((moduleTransformation T i).app (op ⦋k⦌)) (map_extended T x).symm).trans
    (NatTrans.naturality_apply (moduleTransformation T i) _ _)

/-- The values over the end `0` do not depend on the edge. -/
theorem ι₀_edgeValues (i : Fin 2) :
    ι₀ ≫ edgeValues T i = monadModulesι T ≫ evalVertex (evaluationTotal C) (NDelta.corolla 1) := by
  rw [edgeValues, MonoidalClosed.uncurry_eq, evalVertex, comp_lift_assoc,
    comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]
  refine congrArg (fun v => lift (SSet.const v) (monadModulesι T) ≫ (ihom.ev _).app _) ?_
  exact (yonedaEquiv_symm_app_zero _).trans (Edge.src_eq _)

/-- The value of an edge at the step of the extended simplex. -/
theorem map'_unitEdge_stepUp (i : Fin 2) (k : ℕ)
    (c : ComposableArrows (DeltaN.{u} 1)ᵒᵖ (k + 1))
    (hc : c = (unitEdge i).app (op ⦋k + 1⦌) (stdSimplex.objEquiv.symm (stepUp k))) :
    ((((ComposableArrows.map' c
      ((SimplexCategory.δ (Fin.last (k + 1))).toOrderHom (Fin.last k) : ℕ) (k + 1)
        (Fin.le_last _) le_rfl)).unop 0).toOrderHom (Fin.last _) : ℕ) = (1 - i : ℕ) := by
  subst hc
  have key : ∀ (a b : Fin 2) (h : a ≤ b), a = 0 → b = 1 →
      ((((show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 from
        (NDelta.edgeOf (SimplexCategory.δ i)).edge).map (homOfLE h)).unop 0).toOrderHom
          (Fin.last _) : ℕ) = (1 - i : ℕ) := by
    rintro a b h rfl rfl
    fin_cases i <;> rfl
  refine key _ _ ((stepUp k).toOrderHom.monotone (Fin.le_last _)) (if_neg ?_) (if_pos rfl)
  simp [SimplexCategory.δ, Fin.ext_iff]

/-- The value at `[1]` is the marked entry there. -/
theorem moduleInner_app {k : ℕ} (x : (monadModules C T).obj (op ⦋k⦌)) :
    (moduleInner T).app (op ⦋k⦌) x = markedEntry
      ((monadModulesι T ≫ evalVertex (evaluationTotal C) (NDelta.corolla 1)).app _ x) := by
  rw [moduleInner, ι₀_moduleTransformation_app, ← ι₀_edgeValues T 0]
  refine (map_markedEntry_app_of_full (edgeValues_action T 0) (homVertexEquiv_symm_comp T) _ _
    fun c hc => ?_).trans (congrArg (fun z => markedEntry ((edgeValues T 0).app _ z))
      (map_extended T x))
  refine (map'_unitEdge_stepUp 0 k c hc).trans ?_
  subst hc
  symm
  refine (congrArg (fun j => (((show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 from
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge).obj j).unop.shape 0).len)
      (if_neg ?_)).trans rfl
  simp [SimplexCategory.δ, Fin.succAbove_last, (Fin.castSucc_lt_last (Fin.last k)).ne]

/-- **The action starts at `T` applied to the value at `[1]`.** -/
theorem ι₀_moduleTransformation_action :
    ι₀ ≫ moduleTransformation T 1 = moduleInner T ≫ monadEndofunctor C T := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨⟨n⟩⟩ := k
  change _ = (monadEndofunctor C T).app _ ((moduleInner T).app (op ⦋n⦌) x)
  rw [ι₀_moduleTransformation_app, moduleInner_app, ← ι₀_edgeValues T 1]
  have hf : (snd (monadModules C T) Δ[1] ≫ unitEdge 1).app (op ⦋n⦌)
      ((monadModules C T ⊗ Δ[1]).map (SimplexCategory.δ (Fin.last (n + 1))).op (extended T x)) =
      (NDelta.{u} 1).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (NDelta.corolla 1) := by
    rw [map_extended]
    change (unitEdge 1).app _ ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app (op ⦋n⦌) x) = _
    refine Eq.trans ?_ (congrArg ((NDelta.{u} 1).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)
      ((yonedaEquiv_symm_app_zero _).trans
        (Edge.src_eq (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))))))
    exact (congrArg ((unitEdge 1).app (op ⦋n⦌)) rfl).trans (NatTrans.naturality_apply (unitEdge 1) _ _)
  refine (map_markedEntry_app_of_first (edgeValues_action T 1) (homVertexEquiv_symm_comp T) _ _ hf
    (Fin.ext (map'_unitEdge_stepUp 1 n _ rfl)) (len_homVertexEquiv_symm_corolla T)).trans ?_
  rw [← monadEndofunctor_eq T _ rfl (len_homVertexEquiv_symm_corolla T), map_extended]
  rfl

/-- The components of the action transformation are the actions, those of the other one the edges
at the last vertex. -/
theorem yonedaEquiv_moduleTransformation (i : Fin 2) (m : (monadModules C T) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ moduleTransformation T i) =
      markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _
        (NDelta.edgeOf (SimplexCategory.δ i)).edge) := by
  let top : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have h₁ : SSet.yonedaEquiv (lift (SSet.const m) (𝟙 Δ[1]) ≫ moduleTransformation T i) =
      (moduleTransformation T i).app (op ⦋1⦌) ((lift (SSet.const m) (𝟙 Δ[1])).app (op ⦋1⦌) top) :=
    SSet.yonedaEquiv_comp _ _
  refine h₁.trans ((moduleTransformation_app_of_last T i
    ((lift (SSet.const m) (𝟙 Δ[1])).app (op ⦋1⦌) top) ?_).trans (congrArg markedEntry ?_))
  · rfl
  have e : lift (SSet.const m) (𝟙 Δ[1]) ≫ edgeValues T i =
      unitEdge i ≫ (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1 := by
    have h := homVertexEquiv_symm_curry_app (uncurry (monadModulesι T)) m
    rw [MonoidalClosed.curry_uncurry] at h
    rw [show m.1.1 = (monadModulesι T).app _ m from rfl, h, edgeValues, comp_lift_assoc,
      lift_snd_assoc, Category.id_comp, lift_fst, comp_lift_assoc, Category.comp_id, comp_const]
  exact (congrArg SSet.yonedaEquiv e).trans ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The transformation at the last vertex has invertible components. -/
theorem isInvertibleTransformation_moduleTransformation [Quasicategory C] :
    IsInvertibleTransformation (moduleTransformation T 0) := fun m => (isInvertibleEdge_iff_edge _).2 <| by
  have hlast : NDelta.IsLastVertexEdge
      (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge.{u} :=
    ⟨fun _ j => by fin_cases j; rfl, rfl⟩
  have h := isInvertibleEdge_markedOf_modulesSection m _ hlast
  refine (congrArg C.IsInvertibleEdge ((yonedaEquiv_moduleTransformation T 0 m).trans ?_)).mpr h
  exact (congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app (op ⦋1⦌)
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge)) (modulesSection_app m)).symm

end InfinityCat.Monadicity
