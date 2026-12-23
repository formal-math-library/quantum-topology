/-
The category underlying a 1-morphism over a 1-morphism of `Fus`.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.UnitArrow
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.FurtherNotions.FusTheories.UnitLifts

/-!
# The category underlying a bimodule category

A 1-morphism of `Fus` from vector spaces to themselves is labelled by a semisimple bimodule
category, and the linear category that underlies its image in `C` is that bimodule category.

* `HigherFusion.exists_homSpaceArrow_eq_of_π₀_mk_eq`
* `FurtherNotions.FusTheories.nonempty_equivalence_of_π₀_mk_eq`
* `FurtherNotions.FusTheories.exists_label_isUnderlyingCategory`
* `FurtherNotions.FusTheories.isUnderlyingCategory_of_isArrowValue`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  HigherFusion FurtherTheory.FusionLoops FurtherTheory.FusionLoops.HigherCat
  FurtherTheory.FusionLoops.HigherFusion

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

universe w

/-- A 1-morphism is one between any two objects in the components of its source and target. -/
theorem exists_homSpaceArrow_eq_of_π₀_mk_eq {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}
    [SSet.KanComplex (X.zeroSlice _⦋0⦌)] {x y : X.Obj} (a : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hx : SSet.π₀.mk (edgeSource X.zeroSlice a) = SSet.π₀.mk (X.objZero x))
    (hy : SSet.π₀.mk (edgeTarget X.zeroSlice a) = SSet.π₀.mk (X.objZero y)) :
    ∃ f : (X.homSpace x y).Obj, objMap (homSpaceArrow X x y) f = a := by
  have key {s t : (X.zeroSlice _⦋0⦌) _⦋0⦌} (h : SSet.π₀.mk s = SSet.π₀.mk t) :
      ∃ p : Δ[1] ⟶ X.zeroSlice _⦋0⦌,
        intervalVertex 0 ≫ p = SSet.const s ∧ intervalVertex 1 ≫ p = SSet.const t := by
    obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ h
    exact ⟨SSet.yonedaEquiv.symm γ.edge,
      (HigherBord.intervalVertex_zero_comp_yonedaEquiv_symm _).trans (congrArg SSet.const γ.src_eq),
      (HigherBord.intervalVertex_one_comp_yonedaEquiv_symm _).trans (congrArg SSet.const γ.tgt_eq)⟩
  obtain ⟨p, hp₀, hp₁⟩ := key hx
  obtain ⟨q, hq₀, hq₁⟩ := key hy
  exact ⟨SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁),
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const a))⟩

end HigherFusion

namespace FurtherNotions.FusTheories

/-- Bimodule categories over vector spaces with labels in one component of all 1-morphisms are
equivalent. -/
theorem nonempty_equivalence_of_π₀_mk_eq {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {M N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (h : SSet.π₀.mk (labelPoint P M) = SSet.π₀.mk (labelPoint P N)) :
    Nonempty (Bicategory.Equivalence M N) := by
  obtain ⟨i⟩ := nonempty_arrowIso_of_π₀_mk_eq (P.one M) (P.one N) h
  have h₀ : i.hom.left = 𝟙 _ := eq_id_of_isSplitMono P i.hom.left
  have h₁ : i.hom.right = 𝟙 _ := eq_id_of_isSplitMono P i.hom.right
  refine P.one_equiv_iff.1 ((FusionFieldTheory.homMk_eq_iff P.complete).1 ?_)
  have hw := i.hom.w
  rw [h₀, h₁] at hw
  exact ((Category.comp_id _).symm.trans hw.symm).trans (Category.id_comp _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- A 1-morphism of the model with source and target in the component of a unit is labelled by a
semisimple bimodule category over vector spaces, and this is the linear category that underlies its
image. -/
theorem exists_label_isUnderlyingCategory (e : (E.model.obj (0 : ℕ)).Obj)
    (m : ((E.model.obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : SSet.π₀.mk (edgeSource (E.model.obj (1 : ℕ)).zeroSlice m) = SSet.π₀.mk
      ((E.model.obj (1 : ℕ)).objZero (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)))
    (ht : SSet.π₀.mk (edgeTarget (E.model.obj (1 : ℕ)).zeroSlice m) = SSet.π₀.mk
      ((E.model.obj (1 : ℕ)).objZero (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e))) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      labelPoint E.pres M ∈ fusArrows E.pres ∧
      SSet.π₀.mk (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app _ |>.app (op ⦋0⦌) m) =
        SSet.π₀.mk (labelPoint E.pres M) ∧
      E.IsUnderlyingCategory M.carrier
        (objMap ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌)) m) := by
  have : SSet.KanComplex ((E.model.obj (1 : ℕ)).zeroSlice _⦋0⦌) :=
    (E.model_complete.2 (1 : ℕ)).2.1 _
  obtain ⟨k, rfl⟩ := exists_homSpaceArrow_eq_of_π₀_mk_eq m hs ht
  obtain ⟨M, hM, hl, G, hG, hlin⟩ := E.exists_linearComparison_modelUnit e k
  have hk : ∀ {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (g : E.model ⟶ D),
      objMap ((curryMap (g.app (1 : ℕ))).app (op ⦋1⦌)) (objMap (homSpaceArrow _ _ _) k) =
        objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (g.app (1 : ℕ)) _ _) k) := fun g =>
    (homSpaceArrow_app_homSpaceMapOfEq (g.app (1 : ℕ)) rfl rfl (op (zeroIndex 2)) k).symm.trans
      (congrArg (fun t => objMap (homSpaceArrow _ _ _) (objMap t k)) (homSpaceMapOfEq_rfl _ _ _))
  refine ⟨M, hM, (congrArg SSet.π₀.mk (hk _)).trans hl, _, _,
    ⟨E.part_complete.1, objMap (E.incl.app (0 : ℕ)) e, ?_⟩, ?_, G, hG, hlin⟩
  · exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))) ▸
      IsEquivalentObj.refl _ _
  · refine Eq.subst (motive := fun t => IsEquivalentObj _ t _)
      (congrArg (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))) (hk E.incl)) ?_
    exact isEquivalentObj_self _ _

/-- **The category under a value.** A 1-morphism of `C` that is the value of a bimodule category `Q`
over vector spaces has `Q` as its underlying linear category. -/
theorem isUnderlyingCategory_of_isArrowValue
    {Q : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (h : E.IsArrowValue Q p) :
    E.IsUnderlyingCategory Q.carrier p := by
  obtain ⟨m, hm, hp⟩ := h
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  obtain ⟨-, e', he'⟩ := E.pres.obj_vect
  have hv := (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).1
    (isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
      (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
        (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image E.pres.monoidal _ e') he')
  have hm := (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows E.pres.complete) _ _).1 hm
  have : ∀ K, SSet.KanComplex ((E.tc.obj (1 : ℕ)).obj K) := fun K => E.pres.complete.2.1 K.unop
  have key : ∀ i : Fin 2, SSet.π₀.mk (((E.model.obj (1 : ℕ)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) m) =
        SSet.π₀.mk ((E.model.obj (1 : ℕ)).objZero v) := fun i => by
    refine ((E.toFus_weakEquivalence (1 : ℕ) _).bijective_mapπ₀).1
      (CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
        (isComponentInclusion_fusGamma E.pres (1 : ℕ) _) ?_)
    have h₁ : SSet.π₀.mk (((E.tc.obj (1 : ℕ)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) (labelPoint E.pres Q)) =
          SSet.π₀.mk ((E.tc.obj (1 : ℕ)).objZero (E.pres.obj (FinTensorCat.vect ℂ))) := by
      fin_cases i
      · exact π₀_mk_source_homSpaceFst _ _ _ (zeroIndex 2) (E.pres.one Q)
      · exact π₀_mk_target_homSpaceFst _ _ _ (zeroIndex 2) (E.pres.one Q)
    have h₂ : (τ.app _).app (op ⦋0⦌) (((E.model.obj (1 : ℕ)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) m) =
          ((E.tc.obj (1 : ℕ)).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
            (objMap ((curryMap τ).app (op ⦋1⦌)) m) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality ((consFunctor 2).map
        (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 (zeroIndex 2)))).op) (op ⦋0⦌)) m
    have h₃ : (E.tc.obj (1 : ℕ)).objZero (objMap τ v) =
        (τ.app _).app (op ⦋0⦌) ((E.model.obj (1 : ℕ)).objZero v) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (τ.naturality
        (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op) (op ⦋0⦌)) v).symm
    exact (congrArg SSet.π₀.mk h₂).trans ((congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).zeroSlice.map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)) hm).trans (h₁.trans
        ((congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map
          (toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))).op)) hv).symm.trans
            (congrArg SSet.π₀.mk h₃))))
  obtain ⟨M, -, hl, u, w, hu, hw, G, hG, hlin⟩ :=
    exists_label_isUnderlyingCategory E e m (key 0) (key 1)
  obtain ⟨Φ⟩ := nonempty_equivalence_of_π₀_mk_eq E.pres (hl.symm.trans hm)
  have : Φ.hom.toFunctor.IsEquivalence := FinBimodCat.isEquivalence_of_equivalence Φ
  have : Φ.hom.toFunctor.Additive := Φ.hom.isRightExactLinear.1
  have : Φ.hom.toFunctor.Linear ℂ := Φ.hom.isRightExactLinear.2.1
  exact ⟨u, w, hu, isEquivalentObj_trans_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ))) hw hp, G ⋙ Φ.hom.toFunctor,
      inferInstance, fun z _ _ η θ h =>
        (congrArg Φ.hom.toFunctor.map (hlin z η θ h)).trans (Φ.hom.toFunctor.map_smul _ _)⟩

end FurtherNotions.FusTheories

end
