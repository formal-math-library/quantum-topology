import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialRelation
import Canon.Lemmas.LanglandsStatement.Whittaker.LevelCycles

/-!
# A sheaf with an exponential frame is the exponential crystal

A sheaf on the de Rham prestack of the line with a frame at the universal lift, moved by the
exponential of the displacement along maps of resolutions of algebras of finite type, is the
exponential crystal: the frame of a lift at a dg point is the image of that frame.

## Main results

* `LanglandsStatement.isExponentialDModule_of_relation`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry InfinityCat CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map at level zero of the edge of a map of pairs. -/
theorem SemifreePair.moduleEdgeMap_edge {X Y : SemifreePair k} (f : X ⟶ Y) :
    moduleEdgeMap (SemifreePair.edge f) =
      tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌) := by
  refine eq_of_heq ((congr_arg_heq moduleEdgeMap (SemifreePair.edge_eq_ofNerve f)).trans
    (heq_of_eq ?_))
  exact congrArg
    (fun g : (show (moduleTuples k).Obj from X.tuple) ⟶ (show (moduleTuples k).Obj from Y.tuple) =>
      g.1.app (op ⦋0⦌))
    (CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁
        ((SemifreePair.toTuples k ⋙ tupleConstantForms k).map f))
      ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))

/-- Semifree algebras with a class are known from their dg points. -/
theorem linePoints_injective {p p' : (semifreeClasses k).Elements}
    (h : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) =
      (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p')) : p = p' := by
  have h₁ : p.1 = p'.1 := congrArg (fun y => simplexAlgebra y.1.2 0) h
  have h₂ := congrArg (fun y =>
    (y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) h
  obtain ⟨A, x⟩ := p
  obtain ⟨A', x'⟩ := p'
  obtain rfl : A = A' := h₁
  exact congrArg (Sigma.mk A) (eq_of_heq (Sigma.mk.inj h₂).2)

end DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (g : (classesPair e (linePoint k)).module.toDGModule.cycles 0)

/-- The frame of a lift of the class at a dg point. -/
def frameOf {y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    {p : (semifreeClasses k).Elements} (hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y)
    {M : SemifreeTuple k} (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M)
    (j : Fin M.index.card) (a : {a : zeroCycles M.alg.1 // reducedClass y (tupleCycle e y hM a) =
      ClassicalPrestack.affineLine.coord k
        ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)}) :
    (levelModule M j).cycles 0 := by
  subst hp
  obtain rfl := (tupleOf_classesFamily e p).symm.trans hM
  exact levelCycle (classesPair e p).tuple j (pushCycle (classesEdge e
    (pointHom p a.1 ((reducedClass_linePoints p a.1).symm.trans a.2))) g)

/-- It does not depend on the semifree algebra with a class chosen for the point. -/
theorem frameOf_eq {y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    {p p' : (semifreeClasses k).Elements} (hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y)
    (hp' : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p') = y)
    {M : SemifreeTuple k} (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M)
    (j : Fin M.index.card) (a : {a : zeroCycles M.alg.1 // reducedClass y (tupleCycle e y hM a) =
      ClassicalPrestack.affineLine.coord k
        ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)}) :
    frameOf g hp hM j a = frameOf g hp' hM j a := by
  obtain rfl := linePoints_injective (hp.trans hp'.symm)
  rfl

variable {g} (hg : IsFrame (R := (classesPair e (linePoint k)).alg.1)
    (classesPair e (linePoint k)).module.toDGModule g)

include hg in
/-- It is a frame. -/
theorem isFrame_frameOf {y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    {p : (semifreeClasses k).Elements} (hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y)
    {M : SemifreeTuple k} (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M)
    (j : Fin M.index.card) (a : {a : zeroCycles M.alg.1 // reducedClass y (tupleCycle e y hM a) =
      ClassicalPrestack.affineLine.coord k
        ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)}) :
    IsFrame (levelModule M j) (frameOf g hp hM j a) := by
  subst hp
  obtain rfl := (tupleOf_classesFamily e p).symm.trans hM
  exact isFrame_levelCycle _ j (isFrame_pushCycle_classesEdge e _ hg)

/-- Frames of lifts with nilpotent difference differ by the exponential of the difference. -/
theorem mk_frameOf_eq
    (hrel : ∀ (p : (semifreeClasses k).Elements) (a b : zeroCycles p.1.1)
      (ha : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) = p.2)
      (hb : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 b) = p.2),
      IsNilpotent (toZeroHomology p.1.1 (b - a)) →
        classesPush e (pointHom p b hb) (QuotientAddGroup.mk g) =
          nilpotentExp (k := k) (toZeroHomology p.1.1 (b - a)) •
            classesPush e (pointHom p a ha) (QuotientAddGroup.mk g))
    {y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    {p : (semifreeClasses k).Elements} (hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y)
    {M : SemifreeTuple k} (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = M)
    (j : Fin M.index.card) (a b : {a : zeroCycles M.alg.1 // reducedClass y (tupleCycle e y hM a) =
      ClassicalPrestack.affineLine.coord k
        ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)})
    (hn : IsNilpotent (toZeroHomology M.alg.1 (b.1 - a.1))) :
    (QuotientAddGroup.mk (frameOf g hp hM j b) : (levelModule M j).homology 0) =
      nilpotentExp (k := k) (toZeroHomology _
          (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom
            (show zeroCycles M.alg.1 from b.1 - a.1))) •
        (QuotientAddGroup.mk (frameOf g hp hM j a) : (levelModule M j).homology 0) := by
  subst hp
  obtain rfl := (tupleOf_classesFamily e p).symm.trans hM
  have h := hrel p a.1 b.1 ((reducedClass_linePoints p a.1).symm.trans a.2)
    ((reducedClass_linePoints p b.1).symm.trans b.2) hn
  rw [classesPush_mk, classesPush_mk] at h
  refine (mk_levelCycle_eq_smul _ j h).trans (congrArg (· • _) ?_)
  exact map_nilpotentExp (zeroHomologyMap (levelConstants (classesPair e p).tuple)) hn

/-- Maps of points carry the frames to those of the images of the lifts, up to boundaries. -/
theorem single_frameOf_sub_mem_boundaries {p q : (semifreeClasses k).Elements} (φ : p ⟶ q)
    {y y' : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) = y)
    (hq : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm q) = y')
    {S : (moduleFamily k) _⦋1⦌} (hS : SemifreePair.edge (classesEdge e φ) = S)
    (hM : tupleOf ((Prestack.sectionMap _ e).app _ y) = tupleOf ((moduleFamily k).δ 1 S))
    (hM' : tupleOf ((Prestack.sectionMap _ e).app _ y') = tupleOf ((moduleFamily k).δ 0 S))
    (i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card)
    (j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card)
    (a : {a : zeroCycles (tupleOf ((moduleFamily k).δ 1 S)).alg.1 //
      reducedClass y (tupleCycle e y hM a) = ClassicalPrestack.affineLine.coord k
        ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)})
    (b : {b : zeroCycles (tupleOf ((moduleFamily k).δ 0 S)).alg.1 //
      reducedClass y' (tupleCycle e y' hM' b) = ClassicalPrestack.affineLine.coord k
        ((y'.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)})
    (hab : ((degreeZeroCycles (k := k)).map
        ((constIncl (tupleOf ((moduleFamily k).δ 0 S)).alg.1).app (op ⦋0⦌))).hom b.1 =
      ((degreeZeroCycles (k := k)).map (moduleEdgeMap S).algHom).hom
        (((degreeZeroCycles (k := k)).map
          ((constIncl (tupleOf ((moduleFamily k).δ 1 S)).alg.1).app (op ⦋0⦌))).hom a.1)) :
    ((moduleEdgeMap S).maps j).single i 0 (frameOf g hp hM i a).1 (frameOf g hp hM i a).2.1 -
        (frameOf g hq hM' j b).1 ∈
      (levelModule (tupleOf ((moduleFamily k).δ 0 S)) j).boundaries 0 := by
  subst hS hp hq
  have hab' : zeroCyclesMap (underlyingAlgMap φ.val) a.1 = b.1 := by
    have h₁ : ((moduleEdgeMap (SemifreePair.edge (classesEdge e φ))).algHom :
        (tensorForms p.1.1).obj (op ⦋0⦌) ⟶ (tensorForms q.1.1).obj (op ⦋0⦌)) =
        formsMap (underlyingAlgMap φ.val) (op ⦋0⦌) := by
      rw [SemifreePair.moduleEdgeMap_edge, tupleExtension_algHom]
      exact congrArg (formsMap · (op ⦋0⦌)) (algMap_classesEdge e φ)
    refine Subtype.ext ((DGModule.constIncl_zero_bijective (R := q.1.1)).1 ?_)
    refine Eq.trans ?_ (congrArg Subtype.val hab).symm
    refine Eq.trans ?_ (congrArg (fun h : (tensorForms p.1.1).obj (op ⦋0⦌) ⟶
      (tensorForms q.1.1).obj (op ⦋0⦌) => h.hom.toAlgHom
        (((constIncl p.1.1).app (op ⦋0⦌)).hom.toAlgHom a.1.1)) h₁).symm
    exact (congrArg (fun h => h.hom.toAlgHom a.1.1)
      (constIncl_formsMap (underlyingAlgMap φ.val) (op ⦋0⦌))).symm
  obtain ⟨i', rfl⟩ : ∃ i' : Fin 1, i' = i := ⟨i, rfl⟩
  obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let ha := (reducedClass_linePoints p a.1).symm.trans a.2
  let hb := (reducedClass_linePoints q b.1).symm.trans b.2
  let v := pushCycle (classesEdge e (pointHom p a.1 ha)) g
  let w := pushCycle (classesEdge e (pointHom q b.1 hb)) g
  have h : (QuotientAddGroup.mk (pushCycle (classesEdge e φ) v) :
      (classesPair e q).module.toDGModule.homology 0) = (1 : q.1.1.zeroHomology) • QuotientAddGroup.mk w := by
    rw [one_smul, ← classesPush_mk, ← classesPush_mk, ← classesPush_mk]
    exact classesPush_pointHom_comp e φ ha hab' hb _
  have h' := mk_levelCycle_eq_smul (classesPair e q).tuple (0 : Fin 1) h
  rw [map_one, one_smul] at h'
  refine Eq.mpr (congrArg (· ∈ _) (congrArg (· - _) ?_)) ((DGModule.mk_eq_mk_iff_sub_mem _ _ _).1 h')
  rw [SemifreePair.moduleEdgeMap_edge]
  exact single_moduleEdgeMap_levelCycle (classesEdge e φ) v

include hg in
/-- **A sheaf with an exponential frame at the universal lift is the exponential crystal.** -/
theorem isExponentialDModule_of_relation
    (hrel : ∀ (A : RanContractible.Algebras k) (f₀ f₁ : lineAlgebra k ⟶ A)
      (x : (semifreeClasses k).obj ((RanContractible.resolution k).obj A))
      (F₀ F₁ : linePoint k ⟶ (⟨(RanContractible.resolution k).obj A, x⟩ :
        (semifreeClasses k).Elements)),
      F₀.val = (RanContractible.resolution k).map f₀ →
      F₁.val = (RanContractible.resolution k).map f₁ →
        classesPush e F₁ (QuotientAddGroup.mk g) = nilpotentExp (k := k) (toZeroHomology _
            (zeroCyclesMap (underlyingAlgMap F₁.val) (lineCycle k) -
              zeroCyclesMap (underlyingAlgMap F₀.val) (lineCycle k))) •
          classesPush e F₀ (QuotientAddGroup.mk g)) :
    IsExponentialDModule e := by
  refine ⟨fun y M hM j a => frameOf g (exists_linePoints_vertex y).choose_spec hM j a,
    fun y M hM j => ⟨fun a => isFrame_frameOf hg _ hM j a, fun a b hn =>
      mk_frameOf_eq (classesPush_pointHom_eq hg hrel) _ hM j a b hn⟩, ?_⟩
  intro ε S M M' f hM hM' i j _ a b hab
  obtain ⟨p, q, φ, hφ⟩ := exists_linePoints_edge ε
  have hp : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p) =
      (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).δ 1 ε :=
    (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl :
      nerveEquiv.symm p = (nerve _).δ 1 (ComposableArrows.mk₁ φ))).trans
        ((SSet.δ_naturality_apply (linePoints k) 1 _).trans (congrArg _ hφ))
  have hq : (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm q) =
      (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}).δ 0 ε :=
    (congrArg ((linePoints k).app _) (ComposableArrows.ext₀ rfl :
      nerveEquiv.symm q = (nerve _).δ 0 (ComposableArrows.mk₁ φ))).trans
        ((SSet.δ_naturality_apply (linePoints k) 0 _).trans (congrArg _ hφ))
  refine Eq.mpr (congrArg (· ∈ (levelModule M' j).boundaries 0) (congrArg₂
    (fun (v : (levelModule M i).cycles 0) (w : (levelModule M' j).cycles 0) =>
      (f.maps j).single i 0 v.1 v.2.1 - w.1)
    (frameOf_eq g _ hp hM i a) (frameOf_eq g _ hq hM' j b))) ?_
  exact single_frameOf_sub_mem_boundaries φ hp hq
    ((edge_classesEdge e φ).trans (congrArg ((Prestack.sectionMap _ e).app _) hφ))
    hM hM' i j a b hab

end LanglandsStatement

end
