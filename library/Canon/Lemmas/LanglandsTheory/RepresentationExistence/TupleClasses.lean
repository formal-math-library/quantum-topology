import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.FreeGenerators
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PairEdge
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PairCycles

/-!
# Classes of a pair at level zero of the forms

The classes of degree zero of a pair give classes at level zero of the forms of any tuple equal to
that of the pair, injectively and semilinearly; free generators go to free generators, and the
edge of a map of pairs moves these classes as the map.

## Main definitions and results

* `LanglandsTheory.pairClass`: the classes of a pair at level zero of its tuple;
* `LanglandsTheory.isFreelyGenerated_pairClass`;
* `LanglandsTheory.single_sub_mem_boundaries`: along the edge of a map of pairs.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry CommDGAlgCat LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X Y : SemifreePair k} {m : ℕ}

section Tuple

variable (M : SemifreeTuple k) (j : Fin M.index.card)

/-- The classes of degree zero of a module of a tuple, at level zero of the forms. -/
abbrev levelClass : (M.obj j).toDGModule.homology 0 →ₛₗ[
    (CommDGAlgCat.zeroHomologyMap (levelScalars M)).toRingHom] (levelModule M j).homology 0 :=
  DGModule.homologyMapAlong (levelScalars M) (levelToBase M j) 0

/-- The class of a cycle goes to the class of its cycle at level zero. -/
theorem levelClass_mk (v : (M.obj j).toDGModule.cycles 0) :
    levelClass M j (QuotientAddGroup.mk v) = QuotientAddGroup.mk (levelZeroCycle M j v) :=
  congrArg QuotientAddGroup.mk (Subtype.ext rfl)

/-- Every cycle at level zero is that of a cycle. -/
theorem exists_levelCycle_eq (x : (levelModule M j).cycles 0) : ∃ v, levelZeroCycle M j v = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨u, rfl⟩ := DGModule.toLevel_bijective_zero.2 x
  exact ⟨⟨u, SemifreePair.mem_cycles_toLevel_zero_iff.1 hx⟩, Subtype.ext rfl⟩

/-- Free generators give free generators at level zero. -/
theorem isFreelyGenerated_levelCycle {v : Fin m → (M.obj j).toDGModule.cycles 0}
    (hv : IsFreelyGenerated (R := M.alg.1) (M.obj j).toDGModule v) :
    IsFreelyGenerated (R := (tensorForms M.alg.1).obj (op ⦋0⦌)) (levelModule M j)
      fun i => levelZeroCycle M j (v i) := by
  have h : DGModule.baseChangeLift (levelScalars M).hom (levelToBase M j) = 𝟙 _ :=
    ((M.obj j).baseChange _).hom_ext fun i => (DGModule.baseChangeLift_gen _ (levelToBase M j) i).trans
      ((M.obj j).toBaseChange_gen _ i)
  refine isFreelyGenerated_map (levelToBase M j) ?_ hv
  rw [h]
  exact DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun n y hy => ⟨y, hy, rfl⟩

end Tuple

/-- A map of pairs whose extension to the base change is a quasi-isomorphism takes free
generators to free generators. -/
theorem isFreelyGenerated_pushCycle {f : X ⟶ Y}
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f)))
    {w : Fin m → X.module.toDGModule.cycles 0}
    (hw : IsFreelyGenerated (R := X.alg.1) X.module.toDGModule w) :
    IsFreelyGenerated (R := Y.alg.1) Y.module.toDGModule fun i => pairPushCycle f (w i) :=
  isFreelyGenerated_map (φ := SemifreePair.algMap f) (DGModuleOver.Hom.map f) hf hw

variable {M : SemifreeTuple k} (h : X.tuple = M)

/-- The scalars of a pair at level zero of its tuple. -/
def pairRing : X.alg.1.zeroHomology →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology := by
  subst h
  exact CommDGAlgCat.zeroHomologyMap (levelScalars X.tuple)

/-- The classes of degree zero of a pair at level zero of its tuple. -/
def pairClass (j : Fin M.index.card) :
    X.module.toDGModule.homology 0 →+ (levelModule M j).homology 0 := by
  subst h
  exact (levelClass X.tuple j).toAddMonoidHom

/-- The classes are semilinear over the scalars. -/
theorem pairClass_smul (j : Fin M.index.card) (r : X.alg.1.zeroHomology)
    (c : X.module.toDGModule.homology 0) :
    pairClass h j (r • c) = pairRing h r • pairClass h j c := by
  subst h
  exact (levelClass X.tuple j).map_smulₛₗ r c

/-- The scalars of the class of a cycle. -/
theorem pairRing_toZeroHomology (a : CommDGAlgCat.zeroCycles X.alg.1)
    (a' : CommDGAlgCat.zeroCycles M.alg.1) (ha : a ≍ a') :
    pairRing h (CommDGAlgCat.toZeroHomology _ a) = CommDGAlgCat.toZeroHomology _
      (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom a') := by
  subst h
  obtain rfl := eq_of_heq ha
  rfl

/-- Classes linear in a vector that have free generators keep having them at level zero, in any
basis. -/
theorem isFreelyGenerated_pairClass {j : Fin M.index.card} {W : Type*} [AddCommGroup W]
    [Module k W] {φ : W →+ X.module.toDGModule.homology 0}
    (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k X.alg.1.zeroHomology a • φ v)
    {b b' : Module.Basis (Fin m) k W} {w : Fin m → X.module.toDGModule.cycles 0}
    {w' : Fin m → (levelModule M j).cycles 0}
    (hw : ∀ i, QuotientAddGroup.mk (w i) = φ (b i))
    (hw' : ∀ i, QuotientAddGroup.mk (w' i) = pairClass h j (φ (b' i)))
    (hfree : IsFreelyGenerated (R := X.alg.1) X.module.toDGModule w) :
    IsFreelyGenerated (R := (tensorForms M.alg.1).obj (op ⦋0⦌)) (levelModule M j) w' := by
  subst h
  refine isFreelyGenerated_of_basis (φ := (levelClass X.tuple j).toAddMonoidHom.comp φ) ?_
    (b := b) (b' := b') (fun i => ?_) hw' (isFreelyGenerated_levelCycle X.tuple j hfree)
  · intro a v
    refine (congrArg (levelClass X.tuple j) (hφ a v)).trans
      (((levelClass X.tuple j).map_smulₛₗ _ _).trans (congrArg (· • _) ?_))
    exact AlgHom.commutes _ a
  · exact (levelClass_mk X.tuple j (w i)).symm.trans (congrArg _ (hw i))

/-- Along the edge of a map of pairs the classes at level zero move as the map. -/
theorem single_sub_mem_boundaries {f : X ⟶ Y} {S : (moduleFamily k) _⦋1⦌}
    (hS : SemifreePair.edge f = S) (hX : X.tuple = tupleOf ((moduleFamily k).δ 1 S))
    (hY : Y.tuple = tupleOf ((moduleFamily k).δ 0 S))
    {i : Fin (tupleOf ((moduleFamily k).δ 1 S)).index.card}
    {j : Fin (tupleOf ((moduleFamily k).δ 0 S)).index.card}
    {c : X.module.toDGModule.homology 0}
    {x : (levelModule _ i).cycles 0} {x' : (levelModule _ j).cycles 0}
    (hx : QuotientAddGroup.mk x = pairClass hX i c)
    (hx' : QuotientAddGroup.mk x' = pairClass hY j (pairPushClass f c)) :
    ((moduleEdgeMap S).maps j).single i 0 x.1 x.2.1 - x'.1 ∈
      (levelModule _ j).boundaries 0 := by
  subst hS
  obtain ⟨i', rfl⟩ : ∃ i' : Fin 1, i' = i := ⟨i, rfl⟩
  obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨v, rfl⟩ := exists_levelCycle_eq X.tuple (0 : Fin 1) x
  obtain rfl : QuotientAddGroup.mk v = c :=
    (SemifreePair.homologyMapAlong_toLevel_bijective X.module 0).1 ((levelClass_mk X.tuple (0 : Fin 1) v).trans hx)
  have hy : QuotientAddGroup.mk (levelZeroCycle Y.tuple (0 : Fin 1) (pairPushCycle f v)) =
      (QuotientAddGroup.mk x' : (levelModule Y.tuple (0 : Fin 1)).homology 0) :=
    (levelClass_mk Y.tuple (0 : Fin 1) _).symm.trans
      ((congrArg (levelClass Y.tuple (0 : Fin 1)) (pairPushClass_mk f v).symm).trans
        hx'.symm)
  refine Eq.mpr (congrArg (· ∈ _) (congrArg (· - _) ?_))
    ((mk_eq_mk_iff_sub_mem_boundaries _ _ _).1 hy)
  rw [moduleEdgeMap_pairEdge]
  exact single_levelZeroCycle f v

end LanglandsTheory

end
