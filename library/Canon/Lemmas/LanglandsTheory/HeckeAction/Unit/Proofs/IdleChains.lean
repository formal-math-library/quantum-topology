import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ChangedChain
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddlePoints
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver

/-!
# Chains with trivial modifications over any inputs

The chains over the projection of one colour with one label give, for every operation with the
module as output whose module has one label, chains over it in which nothing is modified,
naturally in maps of operations.  For the Hecke map these are the trivial modifications.

## Main definitions and results

* `LanglandsTheory.idleOperation`: such an operation.
* `LanglandsTheory.idleFunctor`: the chains over it, as a morphism of prestacks in groupoids.
* `LanglandsTheory.natOver_idleFunctor`, `LanglandsTheory.natOver_idleFunctor_trivialFibreMap`.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (NatOver IsMapOver)

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

variable {s s' : HeckeActionOperad.{u + 1}} {t t' : FactorisationOperad.{u + 1}}
  {v v' : MarkedFin.{u + 1} Unit}

/-- An operation with one label of the module. -/
abbrev idleOperation (h : s ⟶ ⟨t, v, 1⟩) : ModuleOperation.{u + 1} :=
  ⟨s, ⟨t, v, 1⟩, h⟩

/-- A morphism with its number of labels rewritten. -/
def castLabels {N : ℕ} (e : N = 1) (h : s ⟶ ⟨t, v, 1⟩) : s ⟶ ⟨t, v, N⟩ :=
  e.symm ▸ h

/-- It gives the same operation. -/
theorem operation_castLabels {N : ℕ} (e : N = 1) (h : s ⟶ ⟨t, v, 1⟩) :
    (⟨s, ⟨t, v, N⟩, castLabels e h⟩ : ModuleOperation.{u + 1}) = idleOperation h := by
  subst e
  rfl

section Read

variable {A B C : RootedGlobalChain.{u, u + 1} L}
  (hA : ModuleOperation.actingInputs A.chain.operation = ∅) (hA₁ : A.chain.operation.tgt.size = 1)
  (hB : ModuleOperation.actingInputs B.chain.operation = ∅) (hB₁ : B.chain.operation.tgt.size = 1)

/-- A chain without modifications read over an operation with one label. -/
abbrev idleRead (h : s ⟶ ⟨t, v, 1⟩) : RootedGlobalChain.{u, u + 1} L :=
  changedChain A (NodeReading.idle hA (castLabels hA₁ h))

variable {h : s ⟶ ⟨t, v, 1⟩} {h' : s' ⟶ ⟨t', v', 1⟩}

omit [Algebra.FiniteType k H] in
/-- It is over that operation. -/
theorem operation_idleRead : (idleRead hA hA₁ h).chain.operation = idleOperation h :=
  operation_castLabels hA₁ h

/-- The map of its operations. -/
abbrev idleReadOperation (o : idleOperation h ⟶ idleOperation h') :
    (idleRead hA hA₁ h).chain.operation ⟶ (idleRead hB hB₁ h').chain.operation :=
  eqToHom (operation_idleRead hA hA₁) ≫ o ≫ eqToHom (operation_idleRead hB hB₁).symm

include hA₁ in
omit [Algebra.FiniteType k H] in
/-- With one label all maps of labels agree. -/
theorem label_eq {i j : Fin A.chain.operation.tgt.size} : i = j :=
  have : Subsingleton (Fin A.chain.operation.tgt.size) := by rw [hA₁]; infer_instance
  Subsingleton.elim i j

/-- The map of chains read over a map of operations. -/
def idleReadMap (g : A ⟶ B) (o : idleOperation h ⟶ idleOperation h') :
    idleRead hA hA₁ h ⟶ idleRead hB hB₁ h' :=
  changedMap g (idleReadOperation hA hA₁ hB hB₁ o) (fun _ => label_eq hA₁)
    (NodeReading.idle_lift _ _ _ _ fun _ => label_eq hA₁)

omit [Algebra.FiniteType k H] in
/-- The identity is read as the identity. -/
theorem idleReadMap_id : idleReadMap hA hA₁ hA hA₁ (𝟙 A) (𝟙 (idleOperation h)) = 𝟙 _ :=
  changedMap_id _ (by simp [idleReadOperation]) _ _

omit [Algebra.FiniteType k H] in
/-- Composites are read as composites. -/
theorem idleReadMap_comp (hC : ModuleOperation.actingInputs C.chain.operation = ∅)
    (hC₁ : C.chain.operation.tgt.size = 1) {s'' : HeckeActionOperad.{u + 1}}
    {t'' : FactorisationOperad.{u + 1}} {v'' : MarkedFin.{u + 1} Unit} {h'' : s'' ⟶ ⟨t'', v'', 1⟩}
    (g : A ⟶ B) (g' : B ⟶ C) (o : idleOperation h ⟶ idleOperation h')
    (o' : idleOperation h' ⟶ idleOperation h'') :
    idleReadMap hA hA₁ hC hC₁ (g ≫ g') (o ≫ o') =
      idleReadMap hA hA₁ hB hB₁ g o ≫ idleReadMap hB hB₁ hC hC₁ g' o' :=
  changedMap_comp g g' _ _ _ (by simp [idleReadOperation]) _ _ _ _ _ _

end Read

/-- The chains over the projection of one colour with one label. -/
abbrev DroppedChain :=
  (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber (droppedOperation.{u} 0)

variable {χ hχ}

omit [Algebra.FiniteType k H] in
/-- Nothing acts on a chain over the projection. -/
theorem actingInputs_dropped {A : RootedGlobalChain.{u, u + 1} L}
    (e : A.chain.operation.toOperationObj = droppedOperation.{u} 0) :
    ModuleOperation.actingInputs A.chain.operation = ∅ :=
  ForgetChain.idle_of_eq e

omit [Algebra.FiniteType k H] in
/-- Its module has one label. -/
theorem size_dropped {A : RootedGlobalChain.{u, u + 1} L}
    (e : A.chain.operation.toOperationObj = droppedOperation.{u} 0) :
    A.chain.operation.tgt.size = 1 :=
  congrArg (fun o : Operation HeckeActionOperad.toFinPtd.{u + 1} => o.tgt.size) e

/-- A chain on discs is not over the projection. -/
theorem false_of_right {P : PartChain k H X}
    (e : ((HeckeChain.toBase χ hχ).obj (.right P)).1 = droppedOperation.{u} 0) : False :=
  ForgetChain.root_ne_module (a := (unitSingle.{u + 1} 0).longAvoiding) e rfl

/-- The chain without modifications over an operation. -/
def idleObj (h : s ⟶ ⟨t, v, 1⟩) : DroppedChain χ hχ → HeckeChain χ hχ
  | ⟨.left _, e⟩ => .left (idleRead (actingInputs_dropped e) (size_dropped e) h)
  | ⟨.right _, e⟩ => (false_of_right e).elim

/-- The map of chains over a map of operations. -/
def idleHom {h : s ⟶ ⟨t, v, 1⟩} {h' : s' ⟶ ⟨t', v', 1⟩} (o : idleOperation h ⟶ idleOperation h') :
    ∀ {a b : DroppedChain χ hχ}, (a.1 ⟶ b.1) → (idleObj h a ⟶ idleObj h' b)
  | ⟨.left _, ea⟩, ⟨.left _, eb⟩, g =>
    idleReadMap (actingInputs_dropped ea) (size_dropped ea) (actingInputs_dropped eb)
      (size_dropped eb) g o
  | ⟨.right _, ea⟩, _, _ => (false_of_right ea).elim
  | ⟨.left _, _⟩, ⟨.right _, eb⟩, _ => (false_of_right eb).elim

/-- The operation of the chain without modifications. -/
theorem idleObj_operation (h : s ⟶ ⟨t, v, 1⟩) (a : DroppedChain χ hχ) :
    ((HeckeChain.toBase χ hχ).obj (idleObj h a)).1 = (idleOperation h).toOperationObj := by
  obtain ⟨A | P, e⟩ := a
  · exact congrArg ModuleOperation.toOperationObj (operation_castLabels (size_dropped e) h)
  · exact (false_of_right e).elim

/-- Its algebra is that of the chain. -/
theorem idleObj_algebra (h : s ⟶ ⟨t, v, 1⟩) (a : DroppedChain χ hχ) :
    ((HeckeChain.toBase χ hχ).obj (idleObj h a)).2 = ((HeckeChain.toBase χ hχ).obj a.1).2 := by
  obtain ⟨A | P, e⟩ := a
  · rfl
  · exact (false_of_right e).elim

/-- The base of the maps of chains. -/
theorem toBase_map_idleHom {h : s ⟶ ⟨t, v, 1⟩} {h' : s' ⟶ ⟨t', v', 1⟩}
    (o : idleOperation h ⟶ idleOperation h') {a b : DroppedChain χ hχ} (g : a.1 ⟶ b.1) :
    (HeckeChain.toBase χ hχ).map (idleHom o g) =
      Prod.mkHom (eqToHom (idleObj_operation h a) ≫ ModuleOperation.toOperation.map o ≫
          eqToHom (idleObj_operation h' b).symm)
        (eqToHom (idleObj_algebra h a) ≫ ((HeckeChain.toBase χ hχ).map g).2 ≫
          eqToHom (idleObj_algebra h' b).symm) := by
  obtain ⟨A | P, ea⟩ := a
  · obtain ⟨B | P, eb⟩ := b
    · refine Prod.ext ?_ ?_
      · refine (ModuleOperation.toOperation.{u + 1}.map_comp _ _).trans ?_
        rw [Functor.map_comp, eqToHom_map, eqToHom_map]
        rfl
      · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact (false_of_right eb).elim
  · exact (false_of_right ea).elim

/-- The identity goes to the identity. -/
theorem idleHom_id (h : s ⟶ ⟨t, v, 1⟩) (a : DroppedChain χ hχ) :
    idleHom (𝟙 (idleOperation h)) (𝟙 a.1) = 𝟙 (idleObj h a) := by
  obtain ⟨A | P, e⟩ := a
  · exact idleReadMap_id _ _
  · exact (false_of_right e).elim

/-- Composites go to composites. -/
theorem idleHom_comp {s'' : HeckeActionOperad.{u + 1}} {t'' : FactorisationOperad.{u + 1}}
    {v'' : MarkedFin.{u + 1} Unit} {h : s ⟶ ⟨t, v, 1⟩} {h' : s' ⟶ ⟨t', v', 1⟩}
    {h'' : s'' ⟶ ⟨t'', v'', 1⟩} (o : idleOperation h ⟶ idleOperation h')
    (o' : idleOperation h' ⟶ idleOperation h'') {a b c : DroppedChain χ hχ} (g : a.1 ⟶ b.1)
    (g' : b.1 ⟶ c.1) : idleHom (o ≫ o') (g ≫ g') = idleHom o g ≫ idleHom o' g' := by
  obtain ⟨A | P, ea⟩ := a
  · obtain ⟨B | P, eb⟩ := b
    · obtain ⟨C | P, ec⟩ := c
      · exact idleReadMap_comp _ _ _ _ _ _ g g' o o'
      · exact (false_of_right ec).elim
    · exact (false_of_right eb).elim
  · exact (false_of_right ea).elim

variable (χ hχ)

/-- **The chains without modifications over an operation with one label.** -/
def idleFunctor (h : s ⟶ ⟨t, v, 1⟩) :
    (chainPrestack χ hχ hG (droppedOperation.{u} 0)).toBasedCategory ⥤ᵇ
      (chainPrestack χ hχ hG (idleOperation h).toOperationObj).toBasedCategory where
  obj a := ⟨idleObj h a, idleObj_operation h a⟩
  map {a b} φ := ⟨idleHom (𝟙 _) φ.1, IsHomLift.of_fac' _ _ _ (idleObj_operation h a)
    (idleObj_operation h b) ((congrArg Prod.fst (toBase_map_idleHom (𝟙 _) φ.1)).trans (by
      refine (congrArg (fun z => _ ≫ z ≫ _) (ModuleOperation.toOperation.{u + 1}.map_id _)).trans
        ((congrArg (eqToHom (idleObj_operation h a) ≫ ·) (Category.id_comp _)).trans
          ((eqToHom_trans _ _).trans ?_))
      simp))⟩
  map_id a := Subtype.ext (idleHom_id h a)
  map_comp {a b c} φ ψ := Subtype.ext
    ((congrArg (fun o => idleHom o (φ.1 ≫ ψ.1)) (Category.id_comp _).symm).trans
      (idleHom_comp (𝟙 _) (𝟙 _) φ.1 ψ.1))
  w := CategoryTheory.Functor.ext (fun a => idleObj_algebra h a) fun a b φ =>
    congrArg Prod.snd (toBase_map_idleHom (𝟙 _) φ.1)

/-- **They are natural in the operation.** -/
theorem natOver_idleFunctor {h : s ⟶ ⟨t, v, 1⟩} {h' : s' ⟶ ⟨t', v', 1⟩}
    (o : (idleOperation h).toOperationObj ⟶ (idleOperation h').toOperationObj) :
    NatOver (hfac := existsUnique_factor_of_leftFibrations hG) o (idleFunctor χ hχ hG h)
      (idleFunctor χ hχ hG h') := by
  refine ⟨fun a => idleHom (o : idleOperation h ⟶ idleOperation h') (𝟙 a.1),
    fun a => ⟨idleObj_operation h a, idleObj_operation h' a,
      (idleObj_algebra h a).trans (idleObj_algebra h' a).symm,
      (toBase_map_idleHom _ (𝟙 a.1)).trans (Prod.ext rfl ?_)⟩, fun a b φ => ?_⟩
  · refine (congrArg (fun z => _ ≫ z ≫ _) (congrArg Prod.snd
      ((HeckeChain.toBase χ hχ).map_id a.1))).trans ?_
    refine (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans ?_
    exact eqToHom_trans _ _
  · refine (idleHom_comp _ _ φ.1 (𝟙 b.1)).symm.trans (Eq.trans ?_ (idleHom_comp _ _ (𝟙 a.1) φ.1))
    rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

omit [Algebra.FiniteType k H] in
/-- Maps of chains read over other operations make a square where their operations do. -/
theorem changedMap_square {A B : RootedGlobalChain.{u, u + 1} L}
    {sA sB sA' sB' : HeckeActionOperad.{u + 1}} {tA tB tA' tB' : FactorisationOperad.{u + 1}}
    {vA vB vA' vB' : MarkedFin.{u + 1} Unit} {hA : sA ⟶ ⟨tA, vA, A.chain.operation.tgt.size⟩}
    {hA' : sA' ⟶ ⟨tA', vA', A.chain.operation.tgt.size⟩}
    {hB : sB ⟶ ⟨tB, vB, B.chain.operation.tgt.size⟩}
    {hB' : sB' ⟶ ⟨tB', vB', B.chain.operation.tgt.size⟩}
    {rA : NodeReading A.chain.operation hA} {rA' : NodeReading A.chain.operation hA'}
    {rB : NodeReading B.chain.operation hB} {rB' : NodeReading B.chain.operation hB'} (g : A ⟶ B)
    (f : (changedChain A rA).chain.operation ⟶ (changedChain B rB).chain.operation)
    (f' : (changedChain A rA').chain.operation ⟶ (changedChain B rB').chain.operation)
    (p : (changedChain A rA).chain.operation ⟶ (changedChain A rA').chain.operation)
    (q : (changedChain B rB).chain.operation ⟶ (changedChain B rB').chain.operation)
    (hc : f ≫ q = p ≫ f') (hf hn hq hnq hp hnp hf' hn') :
    changedMap (rA := rA) (rB := rB) g f hf hn ≫
        changedMap (rA := rB) (rB := rB') (𝟙 B) q hq hnq =
      changedMap (rA := rA) (rB := rA') (𝟙 A) p hp hnp ≫
        changedMap (rA := rA') (rB := rB') g f' hf' hn' := by
  refine (changedMap_comp g (𝟙 B) f q (f ≫ q) rfl hf hq (fun j => ?_) hn hnq
    (fun n => ?_)).symm.trans (Eq.trans ?_
      (changedMap_comp (𝟙 A) g p f' (p ≫ f') rfl hp hf' (fun j => ?_) hnp hn' (fun n => ?_)))
  · exact (hf _).trans (congrArg (ModuleOperation.labelMap g.chain.operation) (hq j))
  · exact (congrArg rA.node (n.lift_comp f q)).trans ((hn _).trans
      ((congrArg (GlobalNode.lift g.chain.operation) (hnq n)).trans
        (GlobalNode.lift_comp _ _ _).symm))
  · congr 1
    exact (Category.comp_id g).trans (Category.id_comp g).symm
  · exact (hp _).trans
      (congrArg (ModuleOperation.labelMap (RootedGlobalChain.Hom.chain (𝟙 A)).operation) (hf' j))
  · exact (congrArg rA.node (n.lift_comp p f')).trans ((hnp _).trans
      ((congrArg (GlobalNode.lift (RootedGlobalChain.Hom.chain (𝟙 A)).operation) (hn' n)).trans
        (GlobalNode.lift_comp _ _ _).symm))

/-- The map to the trivial modification from the chain read over the Hecke map. -/
def idleTrivialMap {A : RootedGlobalChain.{u, u + 1} L}
    (e : A.chain.operation.toOperationObj = droppedOperation.{u} 0) :
    idleRead (actingInputs_dropped e) (size_dropped e) (heckeMap.{u + 1} 0) ⟶
      ForgetChain.modified (a := (unitSingle.{u + 1} 0).longAvoiding) e :=
  changedMap (rA := NodeReading.idle (actingInputs_dropped e)
      (castLabels (size_dropped e) (heckeMap.{u + 1} 0)))
    (rB := ForgetChain.actionReading (a := (unitSingle.{u + 1} 0).longAvoiding) e) (𝟙 A)
    (eqToHom ((congrArg ModuleOperation.toOperationObj
      (operation_castLabels (size_dropped e) (heckeMap.{u + 1} 0))).trans
      (ForgetChain.modified_operation (a := (unitSingle.{u + 1} 0).longAvoiding) e).symm) :
      (idleRead (actingInputs_dropped e) (size_dropped e)
          (heckeMap.{u + 1} 0)).chain.operation.toOperationObj ⟶
        (ForgetChain.modified (a := (unitSingle.{u + 1} 0).longAvoiding)
          e).chain.operation.toOperationObj)
    (fun _ => label_eq (A := A) (size_dropped e))
    (NodeReading.idle_lift _ _ _ _ fun _ => label_eq (A := A) (size_dropped e))

/-- These maps at all chains. -/
def idleTrivialHom : ∀ a : DroppedChain χ hχ, idleObj (heckeMap.{u + 1} 0) a ⟶
    (trivialModification χ hχ 0).obj ((toForgetChain χ hχ 0).obj a)
  | ⟨.left _, e⟩ => idleTrivialMap e
  | ⟨.right _, e⟩ => (false_of_right e).elim

/-- **Over the Hecke map they are the trivial modifications.** -/
theorem natOver_idleFunctor_trivialFibreMap :
    NatOver (hfac := existsUnique_factor_of_leftFibrations hG) (𝟙 (actedOperation.{u} 0))
      (idleFunctor χ hχ hG (heckeMap.{u + 1} 0))
      (trivialFibreMap χ hχ 0 hG) := by
  refine ⟨idleTrivialHom χ hχ, fun a => ?_, fun a b φ => ?_⟩
  · obtain ⟨A | P, e⟩ := a
    · refine ⟨idleObj_operation (heckeMap.{u + 1} 0) (⟨.left A, e⟩ : DroppedChain χ hχ),
        toForgetChain_operation χ hχ 0 (⟨.left A, e⟩ : DroppedChain χ hχ), rfl, Prod.ext ?_ ?_⟩
      · refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm
        rfl
      · exact rfl
    · exact (false_of_right e).elim
  obtain ⟨A | P, ea⟩ := a
  · obtain ⟨B | P, eb⟩ := b
    · change idleReadMap _ _ _ _ φ.1 (𝟙 _) ≫ idleTrivialMap eb =
        idleTrivialMap ea ≫ ((trivialFibreMap χ hχ 0 hG).map φ).1
      refine changedMap_square φ.1 _ _ _ _ ?_ _ _ _ _ _ _ _ _
      change CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _ _ =
        CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _ _
      simp [idleReadOperation, ForgetChain.modifiedOperation, toForgetChain]
      refine (congrArg (· ≫ _) (eqToHom_map ModuleOperation.toOperation
        ((operation_idleRead (h := heckeMap.{u + 1} 0) (actingInputs_dropped ea)
          (size_dropped ea)).trans (operation_idleRead (h := heckeMap.{u + 1} 0)
          (actingInputs_dropped eb) (size_dropped eb)).symm))).trans ?_
      exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm
    · exact (false_of_right eb).elim
  · exact (false_of_right ea).elim

end LanglandsTheory

end
