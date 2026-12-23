import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameTorsors
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.FreeGenerators
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.PairCycles
import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LevelZero

/-!
# The classes along an edge of free modules

Along the edge of a map of free modules of rank `ι` the class of a generator goes to the
combination of the classes of the generators by its column of the matrix in homology.

## Main results

* `LanglandsTheory.pushClass_frameCycle`;
* `LanglandsTheory.isFreelyGenerated_frameCycle`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat DerivedGeometry
  DerivedGeometry.Frame DerivedGeometry.Koszul LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {ι : Type u}

variable (ι) in
/-- The free module of rank `ι` over a semifree algebra, as a pair. -/
abbrev framePair (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreePair k :=
  ⟨R, SemifreeModule.free R.1.obj fun _ : ι => (0 : ℤ)⟩

/-- A generator of the free module, as a cycle. -/
def frameCycle (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (l : ι) :
    (framePair ι R).module.toDGModule.cycles 0 :=
  ⟨((framePair ι R).module.gen l).val, (framePair ι R).module.gen_mem l,
    (framePair ι R).module.d_gen l⟩

/-- The generators freely generate. -/
theorem isFreelyGenerated_frameCycle (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (m : ℕ) :
    IsFreelyGenerated (R := R.1) (framePair (ULift.{u} (Fin m)) R).module.toDGModule
      fun i => frameCycle R ⟨i⟩ := by
  refine (isFreelyGenerated_iff_quasiIsomorphisms _).2 ?_
  have h : generatorsLift (fun i => frameCycle R (ι := ULift.{u} (Fin m)) ⟨i⟩) = 𝟙 _ :=
    (freeGenerators R.1 m).hom_ext fun i => (freeGenerators R.1 m).lift_gen _ _ _ i
  rw [h]
  exact DGModule.quasiIsomorphisms_of_bijective Function.bijective_id fun n y hy => ⟨y, hy, rfl⟩

/-- A map of pairs with the edge of a map of free modules extends to that map at level zero. -/
theorem tupleExtension_eq_of_edge {R S : (frameModules k ι).Obj} {f : R ⟶ S}
    (t : framePair ι R ⟶ framePair ι S)
    (ht : SemifreePair.edge t = (toFamily k ι).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) :
    tupleExtension (SemifreePair.tupleHom t) (op ⦋0⦌) =
      (homEquiv' R S f).1.app (op ⦋0⦌) (𝟙 _) := by
  let g := (CoherentNerve.underlying (inclusion k ι)).map f
  have hg : (SemifreePair.toTuples k ⋙ tupleConstantForms k).map t = g := by
    have key : ∀ {S S' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        (moduleTuples k).Obj}, S = S' → HEq
        ((CoherentNerve.underlying S).map (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
          (Fin.zero_le (1 : Fin 2))))
        ((CoherentNerve.underlying S').map (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩
          (Fin.zero_le (1 : Fin 2)))) := by
      rintro _ _ rfl
      rfl
    exact eq_of_heq ((heq_of_eq (SemifreePair.underlying_edge_map t).symm).trans
      ((key (ht.trans (mapOfEnriched_edge (inclusion k ι) f))).trans
        (heq_of_eq (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _))))
  refine (congrArg (fun m : @Quiver.Hom (moduleTuples k).Obj _ (framePair ι R).tuple
    (framePair ι S).tuple => m.1.app (op ⦋0⦌)) hg).trans ?_
  dsimp only [g]
  rw [CoherentNerve.underlying_map]
  have h : ∀ φ : (sHom (C := (moduleTuples k).Obj) (frameTuple ι R) (frameTuple ι S)) _⦋0⦌,
      ((homEquiv' (C := (moduleTuples k).Obj) (frameTuple ι R) (frameTuple ι S)).symm φ).1.app
          (op ⦋0⦌) = φ.1.app (op ⦋0⦌) (𝟙 _) := fun φ => by
    refine congrArg (φ.1.app (op ⦋0⦌)) ?_
    exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact h _

variable [Fintype ι]

/-- **Along an edge of free modules** the class of a generator goes to the combination of the
generators by its column of the matrix in homology. -/
theorem pushClass_frameCycle {R S : (frameModules k ι).Obj} {f : R ⟶ S}
    (t : framePair ι R ⟶ framePair ι S)
    (ht : SemifreePair.edge t = (toFamily k ι).app _
      ((CoherentNerve.ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) (l : ι) :
    ∃ c : ι → (framePair ι S).alg.1.zeroHomology,
      pairPushClass t (QuotientAddGroup.mk (frameCycle R l)) =
          ∑ i, c i • (QuotientAddGroup.mk (frameCycle S i) :
            (framePair ι S).module.toDGModule.homology 0) ∧
        ∀ i, CommDGAlgCat.zeroHomologyMap ((constIncl (framePair ι S).alg.1).app (op ⦋0⦌)) (c i) =
          classMatrix (homEquiv' R S f) i l := by
  let v := pairPushCycle t (frameCycle R l)
  let x : ι →₀ (framePair ι S).alg.1.obj.carrier := v.1
  let z : ι → CommDGAlgCat.zeroCycles (framePair ι S).alg.1 := fun i =>
    ⟨x i, (sub_zero (0 : ℤ)) ▸ v.2.1 i, (UnitMaps.extendD_apply_of_eq_zero (fun _ => rfl) x i).symm.trans
      (DFunLike.congr_fun (show _ = (0 : ι →₀ (framePair ι S).alg.1.obj.carrier) from v.2.2) i)⟩
  refine ⟨fun i => CommDGAlgCat.toZeroHomology _ (z i), ?_, fun i => ?_⟩
  · let w : ι → (framePair ι S).module.toDGModule.cycles 0 := fun i =>
      DGModule.cyclesMul _ (frameCycle S i) (zero_add 0) ⟨x i, (z i).2.1, (z i).2.2⟩
    refine (pairPushClass_mk t _).trans
      (Eq.trans ?_ (map_sum (QuotientAddGroup.mk' _) w Finset.univ))
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    rw [AddSubgroup.val_finsetSum]
    refine (Finsupp.univ_sum_single x).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact ((Finsupp.smul_single (x i) i (1 : (framePair ι S).alg.1.obj.carrier)).trans
      (congrArg (Finsupp.single i) (mul_one (x i)))).symm
  · refine (CommDGAlgCat.zeroHomologyMap_toZeroHomology _ (z i)).trans
      (congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext ?_))
    let G := (homEquiv' R S f).1.app (op ⦋0⦌) (𝟙 _)
    have hG : G.indexHom = 𝟙 _ := (homEquiv' R S f).2.2 _ _
    have hG' : fibre (tupleExtension (SemifreePair.tupleHom t) (op ⦋0⦌)).indexHom (0 : Fin 1) =
        {(0 : Fin 1)} := by
      rw [tupleExtension_indexHom]
      exact ModuleTuple.fibre_id.{u} (0 : Fin 1)
    have hi : (Frame.image G hG l).1 = (framePair ι S).module.toBaseChange
        ((constIncl (framePair ι S).alg.1).app (op ⦋0⦌)).hom v.1 := by
      have e : (frameTuple ι R).levelGen (op ⦋0⦌) (0 : Fin 1) l =
          ⟨(framePair ι R).module.toBaseChange
            ((constIncl (framePair ι R).alg.1).app (op ⦋0⦌)).hom (frameCycle R l).1,
            (framePair ι R).module.toBaseChange_mem _ (frameCycle R l).2.1⟩ :=
        Subtype.ext ((framePair ι R).module.toBaseChange_gen _ l).symm
      refine (congrArg Subtype.val (SemifreeTuple.genValue_congr G (fibre_eq G hG)
        (tupleExtension_eq_of_edge t ht).symm hG' l)).trans ?_
      refine (congrArg (fun y => (ModuleTuple.onDegree
        (tupleExtension (SemifreePair.tupleHom t) (op ⦋0⦌)) hG' 0 y).1) e).trans ?_
      exact SemifreePair.coe_onDegree_tupleExtension t (op ⦋0⦌) (0 : Fin 1) hG' (frameCycle R l).2.1
    exact ((congrArg (fun y : ι →₀ ((tensorForms (framePair ι S).alg.1).obj (op ⦋0⦌)).obj.carrier =>
      y i) hi).trans (Finsupp.mapRange_apply (hf := map_zero _))).symm

end LanglandsTheory

end
