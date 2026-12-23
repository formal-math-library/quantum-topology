import Canon.Lemmas.DerivedGeometry.DeRhamLine.CrystalTuple
import Canon.Lemmas.DerivedGeometry.ReducedPoints.PointSpace
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialConnection
import Canon.Lemmas.LanglandsStatement.Whittaker.PairClasses

/-!
# The exponential crystal on pairs

The crystal of the exponential connection gives a pair at each point and a map of pairs along
each map of points, which moves the class of the frame by the exponential of the displacement.

## Main definitions and results

* `DerivedGeometry.SemifreePair.exists_edge_eq_tuples_edge`: maps of tuples with one position.
* `DerivedGeometry.DeRhamLine.exponentialPair z`, with
  `DerivedGeometry.DeRhamLine.exists_exponentialEdge`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry.Koszul InfinityCat

namespace DerivedGeometry

variable {k : Type u}

/-- A map of tuples with one position that keeps it is that of a map of pairs. -/
theorem SemifreePair.exists_edge_eq_tuples_edge [CommRing k]
    {A B : {R : CommDGAlgCat.{u} k // IsSemifree R}} {Ms : Fin 1 → SemifreeModule A.1.obj}
    {Ns : Fin 1 → SemifreeModule B.1.obj}
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨A, FinPtd.of 1, Ms⟩ ⟨B, FinPtd.of 1, Ns⟩)
    (hF : F.hom.indexHom = 𝟙 _) :
    ∃ b : (⟨A, Ms 0⟩ : SemifreePair k) ⟶ ⟨B, Ns 0⟩,
      SemifreePair.edge b = SemifreeTuples.edge F ∧
        ∀ x : ∀ a, (Ms a).toDGModule.Homog,
          (F.hom.maps (0 : Fin 1)).toFun x = DGModuleOver.Hom.apply b (x 0).val := by
  obtain ⟨M, rfl⟩ : ∃ M, Ms = fun _ => M :=
    ⟨Ms 0, funext fun a => congrArg Ms (Fin.fin_one_eq_zero a)⟩
  obtain ⟨N, rfl⟩ : ∃ N, Ns = fun _ => N :=
    ⟨Ns 0, funext fun a => congrArg Ns (Fin.fin_one_eq_zero a)⟩
  obtain ⟨g, hg⟩ := MultilinearMap.exists_semilinear_hom_eq (F.hom.maps (0 : Fin 1))
    (a := (0 : Fin 1)) (by rw [hF]; exact ModuleTuple.fibre_id _)
  let b : (⟨A, M⟩ : SemifreePair k) ⟶ ⟨B, N⟩ :=
    DGModuleOver.homMk (X := (⟨A.1.obj, M.toDGModule⟩ : DGModuleOver.{u} k))
      (Y := (⟨B.1.obj, N.toDGModule⟩ : DGModuleOver.{u} k)) F.hom.algHom.hom
      g.toLinearMap.toAddMonoidHom (fun a x => g.toLinearMap.map_smul a x)
      (fun h => g.map_mem h) g.map_d
  have hb : (SemifreePair.toTuples k).map b = F := by
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl hF.symm fun a x => ?_)
    obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
    exact (hg x).symm
  refine ⟨b, ?_, fun x => hg x⟩
  refine (SemifreePair.edge_eq_ofNerve b).trans (Eq.symm ?_)
  refine Eq.trans ?_ (congrArg (fun G => (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
    (ComposableArrows.mk₁ ((tupleConstantForms k).map G))) hb.symm)
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

namespace DeRhamLine

variable [Field k] [CharZero k]

/-- The pair of the exponential crystal at a point. -/
abbrev exponentialPair (z : LinePoint k) : SemifreePair k :=
  ⟨(pointsModel k).obj z, crystalModule (exponentialConnection k) z 0⟩

/-- The exponential crystal at a point has the tuple of the pair. -/
theorem crystalFunctor_obj_exponential (z : LinePoint k) :
    (crystalFunctor (exponentialConnection k)).obj z = (exponentialPair z).tuple :=
  crystalFunctor_obj z

/-- **The maps of the exponential crystal**: along a map of points the class of the frame is
pushed to its multiple by a cycle over the exponential of the displacement. -/
theorem exists_exponentialEdge {z w : LinePoint k} (f : z ⟶ w) :
    ∃ b : exponentialPair z ⟶ exponentialPair w,
      SemifreePair.edge b =
        SemifreeTuples.edge ((crystalFunctor (exponentialConnection k)).map f) ∧
      ∀ c : CommDGAlgCat.zeroCycles ((pointsModel k).obj w).1,
        resolutionPoint w.alg c = IsNilpotent.exp (displacement f) →
          SemifreePair.pushClass b (QuotientAddGroup.mk (exponentialFrame z 0)) =
            CommDGAlgCat.toZeroHomology ((pointsModel k).obj w).1 c •
              (QuotientAddGroup.mk (exponentialFrame w 0) :
                (exponentialPair w).module.toDGModule.homology 0) := by
  obtain ⟨b, hb, hb'⟩ := SemifreePair.exists_edge_eq_tuples_edge
    (A := (pointsModel k).obj z) (B := (pointsModel k).obj w)
    (Ms := fun a => crystalModule (exponentialConnection k) z a)
    (Ns := fun a => crystalModule (exponentialConnection k) w a)
    ((crystalFunctor (exponentialConnection k)).map f) (by
      rw [crystalFunctor_map_hom]
      rfl)
  refine ⟨b, hb, fun c hc => ?_⟩
  refine (SemifreePair.pushClass_mk b _).trans
    (Eq.trans ?_ (rfl : DGModule.onCycles (exponentialPair w).module.toDGModule 0 c
      (exponentialFrame w 0) = _))
  refine (DGModule.mk_eq_mk_iff_sub_mem _ _ _).2 ?_
  have h := single_exponentialFrame_sub_mem_boundaries f 0 c.2.1 c.2.2 hc
  refine Eq.mp ?_ h
  refine congrArg (· ∈ _) (congrArg (· - _) ?_)
  refine (hb' _).trans (congrArg (DGModuleOver.Hom.apply b) ?_)
  have key : ∀ {A : DGAlgCat.{u} k} {M : Fin 1 → DGModule A} (v : ∀ a, (M a).Homog)
      (p : (M 0).Homog), (Function.update v 0 p 0).val = p.val :=
    fun v p => congrArg DGModule.Homog.val (Function.update_self 0 p v)
  exact key _ _

end DeRhamLine

end DerivedGeometry

end
