import Canon.DerivedGeometry.DG.EdgeMap
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedDegreeZero
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexModules
import Canon.Lemmas.LanglandsStatement.Whittaker.PairClasses

/-!
# Cycles at level zero of the forms

At level zero of the forms the algebra and the modules of a tuple are those of the tuple, so a
cycle of a module of the tuple gives one there, with frames giving frames, semilinearly on
classes, and the edge of a map of pairs acts on these cycles as the map.

## Main results

* `LanglandsStatement.levelCycle`, with `isFrame_levelCycle`, `mk_levelCycle_eq_smul`;
* `LanglandsStatement.single_moduleEdgeMap_levelCycle`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (M : SemifreeTuple k) (j : Fin M.index.card)

/-- The constants of level zero, as a map of dg algebras. -/
abbrev levelConstants : M.alg.1 ⟶ (tensorForms M.alg.1).obj (op ⦋0⦌) :=
  (constIncl M.alg.1).app (op ⦋0⦌)

/-- The elements of a module of a tuple at level zero, semilinearly over the constants. -/
abbrev toLevel : (M.obj j).toDGModule ⟶
    (levelModule M j).restrictScalars (levelConstants M).hom :=
  DGModule.toBaseChangeHom (levelConstants M).hom (M.obj j)

omit M j in
/-- A cycle in the base change. -/
def baseChangeCycle {R S : CommDGAlgCat.{u} k} (φ : R ⟶ S) (P : SemifreeModule R.obj)
    (v : P.toDGModule.cycles 0) : (P.baseChange φ.hom).toDGModule.cycles 0 :=
  ⟨P.toBaseChange φ.hom v.1, P.toBaseChange_mem φ.hom v.2.1,
    (P.toBaseChange_d φ.hom v.1).symm.trans
      ((congrArg (P.toBaseChange φ.hom) (show P.toDGModule.d v.1 = 0 from v.2.2)).trans
        (map_zero (P.toBaseChange φ.hom)))⟩

/-- The cycle at level zero of a cycle of a module of a tuple. -/
abbrev levelCycle (v : (M.obj j).toDGModule.cycles 0) : (levelModule M j).cycles 0 :=
  baseChangeCycle (levelConstants M) (M.obj j) v

/-- A frame gives a frame at level zero. -/
theorem isFrame_levelCycle {v : (M.obj j).toDGModule.cycles 0}
    (hv : IsFrame (R := M.alg.1) (M.obj j).toDGModule v) :
    IsFrame (R := (tensorForms M.alg.1).obj (op ⦋0⦌)) (levelModule M j) (levelCycle M j v) := by
  let φ := levelConstants M
  have hφ := DGModule.constIncl_zero_bijective (R := M.alg.1)
  have hι : Function.Injective ((M.obj j).toBaseChange φ.hom) :=
    Finsupp.mapRange_injective φ.hom.toAlgHom (map_zero _) hφ.1
  have hsmul : ∀ r u, (M.obj j).toBaseChange φ.hom (r • u) =
      φ.hom.toAlgHom r • (M.obj j).toBaseChange φ.hom u := (M.obj j).toBaseChange_smul φ.hom
  have hpre : ∀ {n : ℤ} {r' : ((tensorForms M.alg.1).obj (op ⦋0⦌)).obj.carrier},
      r' ∈ ((tensorForms M.alg.1).obj (op ⦋0⦌)).obj.deg n →
        ∃ r ∈ M.alg.1.obj.deg n, φ.hom.toAlgHom r = r' := fun {n r'} hr' => by
    obtain ⟨r, rfl⟩ := hφ.2 r'
    refine ⟨r, ?_, rfl⟩
    rw [← hφ.1 ((CommDGAlgCat.map_decompose φ r n).trans (DirectSum.decompose_of_mem_same _ hr'))]
    exact Subtype.property _
  intro n
  refine ⟨fun z hz => ?_, fun r' hr' hd hb => ?_⟩
  · obtain ⟨⟨x, hx⟩, e⟩ := (M.constantAt_bijective j n).2 ⟨z, hz.1⟩
    have e' : (M.obj j).toBaseChange φ.hom x = z := congrArg Subtype.val e
    have hxd : (M.obj j).toDGModule.d x = 0 := hι (((M.obj j).toBaseChange_d φ.hom x).trans
      ((congrArg (levelModule M j).d e').trans (hz.2.trans (map_zero _).symm)))
    obtain ⟨r, hr, hdr, hb⟩ := (hv n).1 x ⟨hx, hxd⟩
    refine ⟨φ.hom.toAlgHom r, φ.hom.map_mem hr,
      (φ.hom.map_d r).symm.trans ((congrArg φ.hom.toAlgHom hdr).trans (map_zero _)), ?_⟩
    obtain ⟨y, hy, ey⟩ := AddSubgroup.mem_map.1 hb
    refine AddSubgroup.mem_map.2
      ⟨(M.obj j).toBaseChange φ.hom y, (M.obj j).toBaseChange_mem _ hy, ?_⟩
    refine ((M.obj j).toBaseChange_d φ.hom y).symm.trans ?_
    refine (congrArg ((M.obj j).toBaseChange φ.hom) ey).trans ?_
    refine (map_sub ((M.obj j).toBaseChange φ.hom) _ x).trans ?_
    exact congrArg₂ (· - ·) (hsmul r v.1) e'
  · obtain ⟨r, hr, rfl⟩ := hpre hr'
    have hdr : M.alg.1.obj.d r = 0 :=
      hφ.1 ((φ.hom.map_d r).trans (hd.trans (map_zero _).symm))
    obtain ⟨y', hy', ey⟩ := AddSubgroup.mem_map.1 hb
    obtain ⟨⟨y, hy⟩, e⟩ := (M.constantAt_bijective j (n + 1)).2 ⟨y', hy'⟩
    obtain ⟨b, hb', eb⟩ := (hv n).2 r hr hdr (AddSubgroup.mem_map.2 ⟨y, hy, hι (by
      refine ((M.obj j).toBaseChange_d φ.hom y).trans ?_
      refine ((congrArg (levelModule M j).d (congrArg Subtype.val e :)).trans ey).trans ?_
      exact (hsmul r v.1).symm)⟩)
    exact ⟨φ.hom.toAlgHom b, φ.hom.map_mem hb',
      (φ.hom.map_d b).symm.trans (congrArg φ.hom.toAlgHom eb)⟩

/-- Relations of classes pass to level zero. -/
theorem mk_levelCycle_eq_smul {v w : (M.obj j).toDGModule.cycles 0} {c : M.alg.1.zeroHomology}
    (h : (QuotientAddGroup.mk v : (M.obj j).toDGModule.homology 0) = c • QuotientAddGroup.mk w) :
    (QuotientAddGroup.mk (levelCycle M j v) : (levelModule M j).homology 0) =
      CommDGAlgCat.zeroHomologyMap (levelConstants M) c •
        QuotientAddGroup.mk (levelCycle M j w) := by
  let g := DGModule.homologyMapAlong (levelConstants M) (toLevel M j) 0
  have hg : ∀ u, g (QuotientAddGroup.mk u) = QuotientAddGroup.mk (levelCycle M j u) := fun u =>
    congrArg QuotientAddGroup.mk (Subtype.ext rfl)
  rw [← hg, ← hg, h]
  exact g.map_smulₛₗ c _

/-- The edge of a map of pairs acts on the cycles at level zero as the map. -/
theorem single_moduleEdgeMap_levelCycle {X Y : SemifreePair k} (f : X ⟶ Y)
    (v : X.module.toDGModule.cycles 0)
    {hv : (levelCycle X.tuple (0 : Fin 1) v).1 ∈ (levelModule X.tuple (0 : Fin 1)).deg 0} :
    ((tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).maps (0 : Fin 1)).single (0 : Fin 1) 0
        (levelCycle X.tuple (0 : Fin 1) v).1 hv =
      (levelCycle Y.tuple (0 : Fin 1) (pushCycle f v)).1 := by
  have h : Koszul.fibre (tupleExtension (SemifreePair.tupleHom f) (op ⦋0⦌)).indexHom (0 : Fin 1) =
      {(0 : Fin 1)} := by
    rw [tupleExtension_indexHom]
    exact ModuleTuple.fibre_id _
  refine Eq.trans ?_ (SemifreePair.coe_onDegree_tupleExtension f (op ⦋0⦌) (0 : Fin 1) h v.2.1)
  exact (ModuleTuple.coe_onDegree _ h 0 _ (DGModule.slot (fun b => ((X.tuple.level (op ⦋0⦌)).obj b).zeroHomog) (0 : Fin 1)
    ⟨0, (levelCycle X.tuple (0 : Fin 1) v).1, hv⟩) (Function.update_self ..)).symm

end LanglandsStatement

end
