/-
The comparison functor into the modules over the monad of a final pair.
-/
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveTensor

/-!
# The comparison functor of a final pair

The values at the objects of `D` of the section of compatible pairs are modules over the monad of
the final pair, naturally in the objects; the underlying object at `d` is the value at `d` of
the functor that the final vertex lies over.

## Main definitions and results

* `InfinityCat.Monadicity.pairComparison`: the comparison.
* `InfinityCat.Monadicity.pairComparison_forget`: it lies over that functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

/-- A map with a parameter followed by a map of a transformation, when the parameter drops out. -/
theorem nerveMapTensor_nerveMapNat {I : Type u} [SmallCategory I] {D : SSet.{u}}
    {F G H : I ⥤ SSet.{u}} (α : F ⋙ tensorLeft D ⟶ G) (β : G ⟶ H) (γ : F ⟶ H)
    (h : ∀ i, tensorApp α i ≫ β.app i = snd D (F.obj i) ≫ γ.app i) :
    nerveMapTensor α ≫ nerveMapNat β = snd _ _ ≫ nerveMapNat γ :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => by
    let s : RelativeNerveSimplex F n.unop := z.2
    refine simplex_ext (s := mapSimplex β (mapSimplexTensor α z.1 s))
      (t := mapSimplex γ s) rfl fun k θ => ?_
    refine (map_eqToHom_heq H rfl _).eq.trans ?_
    exact congrArg (fun φ : D ⊗ F.obj (s.chain.obj (θ.toOrderHom (Fin.last k.len))) ⟶ _ =>
      φ.app (op k) (D.map θ.op z.1, s.family k θ)) (h _)

variable {C D S : SSet.{u}} {p : S ⟶ (ihom D).obj C}
  {e : (compatiblePairs p : SSet.{u}) _⦋0⦌} {t : S _⦋0⦌}
  (he : IsStronglyFinal e) (ht : IsStronglyFinal t)

/-- The values at the objects of `D` of the section of compatible pairs. -/
def pairModuleMap : NDelta.{u} 1 ⊗ D ⟶ evaluationTotal C :=
  lift (snd _ _) (fst _ _ ≫ pairSection he ht) ≫ nerveMapTensor (pairsToEvaluation p)

/-- Their endofunctors are the algebra of the section. -/
theorem pairModuleMap_action :
    pairModuleMap he ht ≫ evaluationAction C = fst _ _ ≫ pairAlgebra he ht := by
  rw [pairModuleMap, evaluationAction, Category.assoc,
    nerveMapTensor_nerveMapNat (pairsToEvaluation p) (forgetMarked C) (pairsToComposition p)
      (fun _ => lift_fst _ _),
    lift_snd_assoc, Category.assoc, pairAlgebra]

/-- At an object of `D` they are the image of the section. -/
theorem lift_const_pairModuleMap (d : D _⦋0⦌) :
    lift (𝟙 _) (SSet.const d) ≫ pairModuleMap he ht =
      pairSection he ht ≫ nerveMapNat (natAt (pairsToEvaluation p) d) := by
  rw [← lift_const_nerveMapTensor, pairModuleMap, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ nerveMapTensor (pairsToEvaluation p))
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [comp_const]
  · simp

/-- The values at an object of `D` form a left module. -/
theorem isLeftModule_pairModuleMap [Quasicategory C] (d : D _⦋0⦌) :
    IsLeftModule (compositionMonoidal C) (evaluationAction C)
      (lift (𝟙 _) (SSet.const d) ≫ pairModuleMap he ht) where
  isAlgebra := by
    rw [Category.assoc, pairModuleMap_action, lift_fst_assoc, Category.id_comp]
    exact isDeltaAlg_pairAlgebra he ht
  isCoCartesianEdge a ha := by
    rw [lift_const_pairModuleMap, evaluationAction_comp]
    refine isCoCartesianEdge_comp_iso _ ?_
    refine Eq.mpr (congrArg (fun b => IsCoCartesianEdge (Export.relativeNerve.proj _)
      ((pairNerveSection he ht ≫ nerveMapNat (natAt (pairsToEvaluation p) d)).app _ b))
      (fromNDelta_edge a)) ?_
    exact isCoCartesianEdge_section_nerveMapNat (pairNerveSection_proj he ht)
      (fun X => constPairs e t X.len) (pairNerveSection_objVertex he ht) _
      (quasicategory_evaluationDiagram _) _ fun ε =>
        (IsStronglyFinal.isInvertibleEdge (isStronglyFinal_map_constPairs e t he ht _ (ha.1 0) ha.2)
          (isStronglyFinal_constPairs e t he ht _) ε).map _

variable [Quasicategory C]

/-- The modules of the values form a map from `D`. -/
def pairModules : D ⟶ (leftModules (compositionMonoidal C) (evaluationAction C) : SSet.{u}) :=
  Subcomplex.lift (curry (pairModuleMap he ht)) (le_inf
    (range_le_fibre _ _ _ (by
      rw [← curry_natural_right, reassoc_of% (pairModuleMap_action he ht), pairAlgebra_comp,
        curry_fst_eq_const]))
    (range_le_fullSubcomplex _ fun d =>
      (congrArg (IsLeftModule _ _) (homVertexEquiv_symm_curry_app (pairModuleMap he ht) d)).mpr
        (isLeftModule_pairModuleMap he ht d)))

/-- The modules are over the monad of the pair. -/
theorem pairModules_toAlgebras :
    pairModules he ht ≫ leftModulesToAlgebras (compositionMonoidal C) (evaluationAction C) =
      SSet.const (pairMonad he ht) := by
  refine (cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) (compositionMonoidal C)).ι).1 ?_
  refine ((Category.assoc _ _ _).trans (congrArg (pairModules he ht ≫ ·)
    (Subcomplex.lift_ι _ _))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom _).map (evaluationAction C))
    (Subcomplex.lift_ι (curry (pairModuleMap he ht)) _))).trans ?_
  rw [← curry_natural_right, pairModuleMap_action, curry_fst_eq_const, const_comp]
  rfl

/-- The comparison functor of a final pair. -/
def pairComparison : D ⟶ monadModules C (pairMonad he ht) :=
  Subcomplex.lift (pairModules he ht) (range_le_fibre _ _ _ (pairModules_toAlgebras he ht))

omit [Quasicategory C] in
/-- The marked entry of an image under a map with a parameter. -/
theorem markedEntry_nerveMapTensor {F : SmallDeltaOp.{u} ⥤ SSet.{u}}
    (α : F ⋙ tensorLeft D ⟶ evaluationDiagram C) {k : SimplexCategory} (d : D.obj (op k))
    (s : (relativeNerve F).obj (op k)) :
    markedEntry ((nerveMapTensor α).app (op k) (d, s)) =
      ((tensorApp α ((show RelativeNerveSimplex F k from s).chain.obj
        (((SimplexCategory.Hom.toOrderHom (𝟙 k))) (Fin.last k.len)))).app (op k)
        (D.map (𝟙 k).op d, (show RelativeNerveSimplex F k from s).family k (𝟙 k))).2 :=
  rfl

omit [Quasicategory C] in
/-- The marked entry of the values of compatible pairs at an object of `D`. -/
theorem tensorApp_pairsToEvaluation_marked (X : SmallDeltaOp.{u}) {k : SimplexCategoryᵒᵖ}
    (d : D.obj k) (w : ((pairDiagram p).obj X).obj k) :
    ((tensorApp (pairsToEvaluation p) X).app k (d, w)).2 =
      ((ihom.ev D).app C).app k (d, p.app k (show (pairPower p X.len : SSet.{u}).obj k from w).1.2.2) :=
  rfl

omit [Quasicategory C] in
/-- The marked entry of the values at an included family of compatible pairs. -/
theorem markedEntry_pairsToEvaluation {k : SimplexCategory} (d : D.obj (op k))
    (X : SmallDeltaOp.{u}) (w : (pairPower p X.len : SSet.{u}).obj (op k)) :
    markedEntry ((nerveMapTensor (pairsToEvaluation p)).app (op k)
      (d, (valueIncl (pairDiagram p) X).app (op k) w)) =
      ((ihom.ev D).app C).app (op k) (d, p.app (op k) w.1.2.2) := by
  refine ((markedEntry_nerveMapTensor (pairsToEvaluation p) d _).trans
    (tensorApp_pairsToEvaluation_marked _ _ _)).trans ?_
  refine congrArg (((ihom.ev D).app C).app (op k)) ?_
  refine congrArg₂ Prod.mk (D.map_id_apply (op k) d) ?_
  exact congrArg (fun w' : (pairPower p X.len : SSet.{u}).obj (op k) => p.app (op k) w'.1.2.2)
    ((map_eqToHom_heq (pairDiagram p) rfl _).eq.trans
      ((pairPower p X.len : SSet.{u}).map_id_apply (op k) w))

omit [Quasicategory C] in
/-- The transpose of the values, evaluated at a vertex of `N(Δᵒᵖ)`. -/
theorem curry_pairModuleMap_evalVertex (a : (NDelta.{u} 1) _⦋0⦌) :
    curry (pairModuleMap he ht) ≫ evalVertex (evaluationTotal C) a =
      lift (SSet.const a) (𝟙 D) ≫ pairModuleMap he ht := by
  rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id,
    ← Category.id_comp (curry (pairModuleMap he ht)), ← lift_whiskerLeft_assoc,
    whiskerLeft_curry_ihom_ev_app]

omit [Quasicategory C] in
/-- The values at a vertex of `N(Δᵒᵖ)` in terms of the section. -/
theorem lift_const_pairModuleMap_app (a : (NDelta.{u} 1) _⦋0⦌) {k : SimplexCategory}
    (d : D.obj (op k)) :
    (lift (SSet.const a) (𝟙 D) ≫ pairModuleMap he ht).app (op k) d =
      (nerveMapTensor (pairsToEvaluation p)).app (op k)
        (d, (pairSection he ht).app (op k) ((SSet.const a : D ⟶ NDelta.{u} 1).app (op k) d)) := by
  simp only [pairModuleMap, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

omit [Quasicategory C] in
/-- The section at a constant simplex is an included constant family. -/
theorem pairSection_const (a : (NDelta.{u} 1) _⦋0⦌) {k : SimplexCategory} (d : D.obj (op k)) :
    (pairSection he ht).app (op k) ((SSet.const a : D ⟶ NDelta.{u} 1).app (op k) d) =
      (valueIncl (pairDiagram p) (AsSmall.up.obj (a.obj 0))).app (op k)
        ((pairPower p (SmallDeltaOp.len (AsSmall.up.obj (a.obj 0))) : SSet.{u}).map
          (SimplexCategory.const k ⦋0⦌ 0).op (constPairs e t _)) :=
  (NatTrans.naturality_apply (pairSection he ht) (SimplexCategory.const k ⦋0⦌ 0).op a).trans
    ((congrArg ((relativeNerve (pairDiagram p)).map (SimplexCategory.const k ⦋0⦌ 0).op)
      (pairSection_vertex he ht a)).trans
      (NatTrans.naturality_apply (valueIncl (pairDiagram p) _)
        (SimplexCategory.const k ⦋0⦌ 0).op _).symm)

omit [Quasicategory C] in
/-- The marked entry of the values at `[0]`. -/
theorem markedEntry_pairModuleMap {G : D ⟶ C} (htG : p.app _ t = homVertexEquiv D C G)
    (a : (NDelta.{u} 1) _⦋0⦌) {k : SimplexCategory} (d : D.obj (op k)) :
    markedEntry ((lift (SSet.const a) (𝟙 D) ≫ pairModuleMap he ht).app (op k) d) =
      G.app (op k) d := by
  rw [lift_const_pairModuleMap_app, pairSection_const]
  refine (markedEntry_pairsToEvaluation d _ _).trans ?_
  have hp : p.app (op k) (S.map (SimplexCategory.const k ⦋0⦌ 0).op t) =
      ((ihom D).obj C).map (SimplexCategory.const k ⦋0⦌ 0).op (homVertexEquiv D C G) :=
    (NatTrans.naturality_apply p _ t).trans (congrArg _ htG)
  refine (congrArg (fun v => ((ihom.ev D).app C).app (op k) (d, v)) hp).trans ?_
  have hG : lift (𝟙 D) (SSet.const (homVertexEquiv D C G)) ≫ (ihom.ev D).app C = G := by
    have h := homVertexEquiv_symm_curry_app ((ihom.ev D).app C) (homVertexEquiv D C G)
    rw [← MonoidalClosed.uncurry_id_eq_ev, MonoidalClosed.curry_uncurry] at h
    rw [← MonoidalClosed.uncurry_id_eq_ev]
    exact h.symm.trans (Equiv.symm_apply_apply _ _)
  exact congrArg (fun φ : D ⟶ C => φ.app (op k) d) hG

omit [Quasicategory C] in
/-- The forgetful map of modules over a monad is the marked entry at `[0]`. -/
theorem monadModulesForget_app (T : (monads C) _⦋0⦌) {k : SimplexCategoryᵒᵖ}
    (x : (monadModules C T).obj k) :
    (monadModulesForget C T).app k x =
      markedEntry ((evalVertex (evaluationTotal C) (NDelta.pt fun _ => ⦋0⦌)).app k x.1.1) := by
  simp only [monadModulesForget, leftModulesForget, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

/-- The comparison on simplices is the transpose of the values. -/
theorem pairComparison_app {k : SimplexCategoryᵒᵖ} (d : D.obj k) :
    ((pairComparison he ht).app k d).1.1 = (curry (pairModuleMap he ht)).app k d :=
  rfl

/-- The underlying object of the comparison is the value of the functor of the final vertex. -/
theorem pairComparison_forget {G : D ⟶ C} (htG : p.app _ t = homVertexEquiv D C G) :
    pairComparison he ht ≫ monadModulesForget C (pairMonad he ht) = G := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun d => ?_
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, monadModulesForget_app, pairComparison_app,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, curry_pairModuleMap_evalVertex]
  exact markedEntry_pairModuleMap he ht htG _ d

end InfinityCat.Monadicity
