import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.FurtherNotions.SelfModule.Basic
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# Maps of modules of symmetric monoidal functors

A symmetric monoidal functor `h : B ⟶ T` under `V` is a linear functor from `B`, as a module over
`V`, to `T`, and `fB : V ⟶ B` is one from `V`, as a module over itself, to `B`.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.4.

## Main definitions and results

* `InfinityCat.selfModule.map`, `InfinityCat.functorModule.map`, `InfinityCat.functorModule.ofSelf`.
* `InfinityCat.functorModule.isCoCartesianEdge_map`,
  `InfinityCat.functorModule.isCoCartesianEdge_ofSelf`: these maps are linear.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V B T : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
  {fB : V ⟶ B} {fT : V ⟶ T} {h : B ⟶ T}

namespace selfModule

/-- The images of coCartesian edges are coCartesian, as maps of the simplicial sets of them. -/
theorem range_coCartesianArrows_le (hh : IsSymMonFunctor qB qT h) :
    Subcomplex.range ((coCartesianArrows qB).ι ≫ (ihom (Δ[1] : SSet.{u})).map h) ≤
      coCartesianArrows qT :=
  range_le_fullSubcomplex _ fun x => by
    change IsCoCartesianEdge qT (ihomEdge (((ihom (Δ[1] : SSet.{u})).map h).app _ x.1))
    rw [ihomEdge_ihomMap]
    exact hh.2 _ ((vertex_mem_fullSubcomplex_iff _).1 x.2)

/-- A symmetric monoidal functor, as a map of infinity-categories as modules over themselves. -/
noncomputable def map (hh : IsSymMonFunctor qB qT h) : selfModule qB ⟶ selfModule qT :=
  pullback.lift
    (pullback.fst _ _ ≫ Subcomplex.lift _ (range_coCartesianArrows_le hh))
    (pullback.snd _ _) (by
      rw [Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc, ← Functor.map_comp, hh.1,
        ← pullback.condition])

variable (hh : IsSymMonFunctor qB qT h)

/-- The map keeps the marked sets. -/
@[reassoc]
theorem map_toBase : map hh ≫ toBase qT = toBase qB :=
  pullback.lift_snd _ _ _

/-- The map applies the functor to the edges. -/
@[reassoc]
theorem map_arrow : map hh ≫ arrow qT = arrow qB ≫ (ihom (Δ[1] : SSet.{u})).map h := by
  rw [arrow, map, pullback.lift_fst_assoc, Category.assoc, Subcomplex.lift_ι, arrow,
    Category.assoc]

/-- The map applies the functor to the families that act. -/
@[reassoc]
theorem map_toAlgebra : map hh ≫ toAlgebra qT = toAlgebra qB ≫ h := by
  rw [toAlgebra, map_arrow_assoc, map_arrowEnd, toAlgebra, Category.assoc]

/-- The map keeps coCartesian edges. -/
theorem isCoCartesianEdge_map (hB : IsCoCartesianFibration qB) (hT : IsCoCartesianFibration qT)
    {e : (selfModule qB : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (toBase qB) e) :
    IsCoCartesianEdge (toBase qT) ((map hh).app _ e) := by
  refine (TransformationArrows.isCoCartesianEdge_toBase_iff
    (α := MarkedFin.forgetMarked) hT _).2 ?_
  have hs : map hh ≫ arrow qT ≫ arrowEnd T 0 = (arrow qB ≫ arrowEnd B 0) ≫ h := by
    rw [map_arrow_assoc, map_arrowEnd, Category.assoc]
  exact (congrArg (fun φ : selfModule qB ⟶ T => IsCoCartesianEdge qT (φ.app _ e)) hs).mpr
    (hh.2 _ ((TransformationArrows.isCoCartesianEdge_toBase_iff
      (α := MarkedFin.forgetMarked) hB e).1 he))

end selfModule

namespace IsCommutativeModule

variable {W M : SSet.{u}} {qW : W ⟶ NFin.{u}} {f : W ⟶ V} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V}

/-- An edge of a restricted module with coCartesian components is coCartesian. -/
theorem isCoCartesianEdge_restrictAlong (hm : IsCommutativeModule q s r) (hf : f ≫ q = qW)
    {e : (pullback r f) _⦋1⦌} (he₁ : IsCoCartesianEdge s ((pullback.fst r f).app _ e))
    (he₂ : IsCoCartesianEdge qW ((pullback.snd r f).app _ e)) :
    IsCoCartesianEdge (pullback.fst r f ≫ s) e := by
  let l : pullback r f ⟶ algebraOverMarked qW Unit :=
    pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s) (FurtherNotions.restrictAlong_comp_eq hm hf)
  have hc := (IsCoCartesianEdge.of_isPullback (FurtherNotions.isPullback_restrictAlong hm hf)
    (hm.isCoCartesianEdge_toAlgebraOver_of_base he₁)).comp_of_app
      (q := pullback.snd qW NMarked.collapse)
      (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _)
        ((congrArg (fun φ : pullback r f ⟶ W => IsCoCartesianEdge qW (φ.app _ e))
          (pullback.lift_fst _ _ _ : l ≫ pullback.fst _ _ = _)).mpr he₂))
  rwa [pullback.lift_snd] at hc

/-- The components of a coCartesian edge of a restricted module are coCartesian. -/
theorem isCoCartesianEdge_components (hm : IsCommutativeModule q s r)
    (hW : IsSymmetricMonoidal qW) (hf : IsSymMonFunctor qW q f)
    {e : (pullback r f) _⦋1⦌} (he : IsCoCartesianEdge (pullback.fst r f ≫ s) e) :
    IsCoCartesianEdge s ((pullback.fst r f).app _ e) ∧
      IsCoCartesianEdge qW ((pullback.snd r f).app _ e) := by
  have hr := FurtherNotions.isCommutativeModule_restrictAlong hm hW hf
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  exact ⟨FurtherTheory.ExteriorProduct.isCoCartesianEdge_app_of_exists_lift
      hm.isCoCartesianFibration.1 hr.isCoCartesianFibration.1 _ (fun x e hx => by
        obtain ⟨e', h₁, h₂, h₃, -, h₅⟩ :=
          FurtherNotions.exists_edge_restrictAlong hm hW hf.2 x e hx hf.1
        exact ⟨e', h₁, h₂, h₃, h₅⟩) he,
    hr.isCoCartesianEdge_map e he⟩

end IsCommutativeModule

namespace functorModule

/-- A symmetric monoidal functor under `V`, as a map of modules over `V`. -/
noncomputable def map (hh : IsSymMonFunctor qB qT h) (e : fB ≫ h = fT) :
    functorModule qB fB ⟶ functorModule qT fT :=
  pullback.map _ _ _ _ (selfModule.map hh) (𝟙 V) h (selfModule.map_toAlgebra hh).symm
    (by rw [e, Category.id_comp])

/-- A symmetric monoidal functor out of `V`, as a map from `V` as a module over itself. -/
noncomputable def ofSelf (hf : IsSymMonFunctor q qB fB) : selfModule q ⟶ functorModule qB fB :=
  pullback.lift (selfModule.map hf) (selfModule.toAlgebra q) (selfModule.map_toAlgebra hf)

variable (hh : IsSymMonFunctor qB qT h) (e : fB ≫ h = fT) (hf : IsSymMonFunctor q qB fB)

/-- The map keeps the marked sets. -/
@[reassoc]
theorem map_toBase : map hh e ≫ toBase qT fT = toBase qB fB := by
  rw [toBase, map, pullback.lift_fst_assoc, Category.assoc, selfModule.map_toBase, toBase]

/-- The map keeps the families that act. -/
@[reassoc]
theorem map_toAlgebra : map hh e ≫ toAlgebra qT fT = toAlgebra qB fB :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The map out of `V` keeps the marked sets. -/
@[reassoc]
theorem ofSelf_toBase : ofSelf hf ≫ toBase qB fB = selfModule.toBase q := by
  rw [toBase, ofSelf, pullback.lift_fst_assoc, selfModule.map_toBase]

/-- The map out of `V` keeps the families that act. -/
@[reassoc]
theorem ofSelf_toAlgebra : ofSelf hf ≫ toAlgebra qB fB = selfModule.toAlgebra q :=
  pullback.lift_snd _ _ _

/-- The map is linear. -/
theorem isCoCartesianEdge_map (hV : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
    (hT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor q qB fB)
    (hfT : IsSymMonFunctor q qT fT) {x : (functorModule qB fB : SSet.{u}) _⦋1⦌}
    (hx : IsCoCartesianEdge (toBase qB fB) x) :
    IsCoCartesianEdge (toBase qT fT) ((map hh e).app _ x) := by
  obtain ⟨h₁, h₂⟩ :=
    (FurtherNotions.isCommutativeModule_selfModule hB).isCoCartesianEdge_components hV hfB hx
  refine (FurtherNotions.isCommutativeModule_selfModule hT).isCoCartesianEdge_restrictAlong hfT.1 ?_ ?_
  · rw [← NatTrans.comp_app_apply, map, pullback.lift_fst]
    exact selfModule.isCoCartesianEdge_map hh hB.isCoCartesianFibration
      hT.isCoCartesianFibration h₁
  · rw [← NatTrans.comp_app_apply, map, pullback.lift_snd, Category.comp_id]
    exact h₂

/-- The map out of `V` is linear. -/
theorem isCoCartesianEdge_ofSelf (hV : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
    {x : (selfModule q : SSet.{u}) _⦋1⦌} (hx : IsCoCartesianEdge (selfModule.toBase q) x) :
    IsCoCartesianEdge (toBase qB fB) ((ofSelf hf).app _ x) := by
  refine (FurtherNotions.isCommutativeModule_selfModule hB).isCoCartesianEdge_restrictAlong hf.1 ?_ ?_
  · rw [← NatTrans.comp_app_apply, ofSelf, pullback.lift_fst]
    exact selfModule.isCoCartesianEdge_map hf hV.isCoCartesianFibration
      hB.isCoCartesianFibration hx
  · rw [← NatTrans.comp_app_apply, ofSelf, pullback.lift_snd]
    exact (FurtherNotions.isCommutativeModule_selfModule hV).isCoCartesianEdge_map x hx

end functorModule

end InfinityCat
