import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.FlatDescent.CoCartesianEdges
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.PairClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.SemifreeLinePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.SingleModuleSections

/-!
# A sheaf on the de Rham prestack of the line, on semifree algebras with a class

A sheaf on the de Rham prestack of the line gives a module over each semifree algebra with a
class and, along each map of these, a semilinear map on classes of degree zero. These maps
compose and take frames to frames.

## Main definitions and results

* `LanglandsStatement.classesPair e p`, `LanglandsStatement.classesEdge e f`;
* `LanglandsStatement.classesPush e f`, with `classesPush_comp` and
  `isFrame_pushCycle_classesEdge`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry InfinityCat CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The map of semifree algebras of a map is the morphism of the map. -/
theorem algebraMapHom_eq_homOfMap {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1) :
    algebraMapHom φ = homOfMap (X := X) (Y := Y) φ :=
  (homOfMap_underlyingAlgMap _).symm.trans
    (congrArg (homOfMap (X := X) (Y := Y)) (underlyingAlgMap_algebraMapHom φ))

/-- The edge of the map of a morphism is the morphism. -/
theorem algebraEdge_underlyingAlgMap {X Y : (semifreeAlgebras k).Obj} (φ : X ⟶ Y) :
    (algebraEdge (underlyingAlgMap φ)).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) := by
  refine congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)) ?_
  exact congrArg ComposableArrows.mk₁
    ((algebraMapHom_eq_homOfMap _).trans (homOfMap_underlyingAlgMap φ))

/-- The algebra at a vertex of a family over a chain of semifree algebras. -/
theorem alg_tupleOf_eq [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
    {F : C ⥤ (semifreeAlgebras k).Obj} (σ : nerve C ⟶ moduleFamily k)
    (h : σ ≫ moduleFamilyToAlgebra k = nerveMap F ≫ CoherentNerve.ofNerve _) (c : C)
    {X : SemifreeTuple k} (hX : tupleOf (σ.app _ (nerveEquiv.symm c)) = X) : X.alg = F.obj c :=
  (congrArg SemifreeTuple.alg hX).symm.trans (congrArg (fun v => simplexAlgebra v 0)
    (show (moduleFamilyToAlgebra k).app (op ⦋0⦌) (σ.app _ (nerveEquiv.symm c)) =
        (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
          ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c)) from
      ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (nerveEquiv.symm c)))

end DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)

/-- The family of the sheaf on semifree algebras with a class. -/
def classesFamily : nerve (semifreeClasses k).Elements ⟶ moduleFamily k :=
  linePoints k ≫ Prestack.sectionMap _ e

/-- The family has one position. -/
theorem classesFamily_comp_toNFin :
    classesFamily e ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) :=
  (Category.assoc _ _ _).trans ((congrArg (linePoints k ≫ ·)
    (Prestack.sectionMap_comp_toNFin e)).trans (SSet.comp_const _ _))

/-- The family lies over the semifree algebras. -/
theorem classesFamily_comp_toAlgebra :
    classesFamily e ≫ moduleFamilyToAlgebra k =
      nerveMap (CategoryOfElements.π (semifreeClasses k)) ≫
        CoherentNerve.ofNerve (semifreeAlgebras k).Obj :=
  (Category.assoc _ _ _).trans ((congrArg (linePoints k ≫ ·)
    (sectionMap_moduleFamilyToAlgebra e)).trans (linePoints_algebra k))

/-- The value at a semifree algebra with a class is a module over this algebra. -/
theorem exists_classesModule (p : (semifreeClasses k).Elements) :
    ∃ M : SemifreeModule p.1.1.obj,
      tupleOf ((classesFamily e).app _ (nerveEquiv.symm p)) =
        (SemifreePair.tuple ⟨p.1, M⟩ : SemifreeTuple k) := by
  obtain ⟨⟨A, M⟩, hX⟩ := SemifreePair.exists_vertexPair _ (classesFamily_comp_toNFin e)
    (nerveEquiv.symm p)
  obtain rfl : A = p.1 :=
    alg_tupleOf_eq (classesFamily e) (classesFamily_comp_toAlgebra e) p hX
  exact ⟨M, hX⟩

/-- The module of the sheaf at a semifree algebra with a class. -/
def classesModule (p : (semifreeClasses k).Elements) : SemifreeModule p.1.1.obj :=
  (exists_classesModule e p).choose

/-- The module of the sheaf at a semifree algebra with a class, as a pair. -/
abbrev classesPair (p : (semifreeClasses k).Elements) : SemifreePair k :=
  ⟨p.1, classesModule e p⟩

/-- Its tuple is that of the sheaf. -/
theorem tupleOf_classesFamily (p : (semifreeClasses k).Elements) :
    tupleOf ((classesFamily e).app _ (nerveEquiv.symm p)) = (classesPair e p).tuple :=
  (exists_classesModule e p).choose_spec

variable {p q r : (semifreeClasses k).Elements}

/-- The edge at a map is that of a map of pairs. -/
theorem exists_classesEdge (f : p ⟶ q) : ∃ g : classesPair e p ⟶ classesPair e q,
    SemifreePair.edge g = (classesFamily e).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  refine SemifreePair.exists_edgeMap _ (classesFamily_comp_toNFin e) _ ?_ ?_
  · refine Eq.trans (congrArg (fun v => tupleOf ((classesFamily e).app _ v)) ?_)
      (tupleOf_classesFamily e p)
    exact ComposableArrows.ext₀ rfl
  · refine Eq.trans (congrArg (fun v => tupleOf ((classesFamily e).app _ v)) ?_)
      (tupleOf_classesFamily e q)
    exact ComposableArrows.ext₀ rfl

/-- The map of pairs of the sheaf at a map of semifree algebras with classes. -/
def classesEdge (f : p ⟶ q) : classesPair e p ⟶ classesPair e q :=
  (exists_classesEdge e f).choose

/-- Its edge is that of the sheaf. -/
theorem edge_classesEdge (f : p ⟶ q) :
    SemifreePair.edge (classesEdge e f) = (classesFamily e).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  (exists_classesEdge e f).choose_spec

/-- It lies over the map of algebras. -/
theorem algMap_classesEdge (f : p ⟶ q) :
    SemifreePair.algMap (classesEdge e f) = underlyingAlgMap f.val := by
  refine SemifreePair.algMap_eq_of_edge _ ?_
  refine (congrArg _ (edge_classesEdge e f)).trans ?_
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (classesFamily_comp_toAlgebra e) (op ⦋1⦌)) _).trans ?_
  refine Eq.trans ?_ (algebraEdge_underlyingAlgMap f.val).symm
  exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The map on classes of degree zero along a map of semifree algebras with classes. -/
def classesPush (f : p ⟶ q) : (classesPair e p).module.toDGModule.homology 0 →ₛₗ[
    (zeroHomologyMap (underlyingAlgMap f.val)).toRingHom]
      (classesPair e q).module.toDGModule.homology 0 where
  toFun := SemifreePair.pushClass (classesEdge e f)
  map_add' := map_add _
  map_smul' c v := by
    refine ((SemifreePair.pushClass (classesEdge e f)).map_smulₛₗ c v).trans ?_
    exact congrArg (fun φ => (zeroHomologyMap φ).toRingHom c •
      SemifreePair.pushClass (classesEdge e f) v) (algMap_classesEdge e f)

/-- The class of a cycle is pushed to that of its image. -/
theorem classesPush_mk (f : p ⟶ q) (v : (classesPair e p).module.toDGModule.cycles 0) :
    classesPush e f (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (pushCycle (classesEdge e f) v) :=
  SemifreePair.pushClass_mk _ v

/-- The maps on classes compose. -/
theorem classesPush_comp (f : p ⟶ q) (g : q ⟶ r)
    (c : (classesPair e p).module.toDGModule.homology 0) :
    classesPush e (f ≫ g) c = classesPush e g (classesPush e f c) := by
  have := quasicategory_moduleFamily (k := k)
  refine (SemifreePair.pushClass_of_triangle
    (t := (classesFamily e).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) ?_ ?_ ?_ c).symm
  · exact ((SSet.δ_naturality_apply (classesFamily e) 2 _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq f g))).trans (edge_classesEdge e f).symm
  · exact ((SSet.δ_naturality_apply (classesFamily e) 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq f g))).trans (edge_classesEdge e g).symm
  · exact ((SSet.δ_naturality_apply (classesFamily e) 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq f g))).trans (edge_classesEdge e (f ≫ g)).symm

/-- The maps of pairs take frames to frames. -/
theorem isFrame_pushCycle_classesEdge (f : p ⟶ q)
    {v : (classesPair e p).module.toDGModule.cycles 0}
    (hv : IsFrame (R := (classesPair e p).alg.1) (classesPair e p).module.toDGModule v) :
    IsFrame (R := (classesPair e q).alg.1) (classesPair e q).module.toDGModule
      (pushCycle (classesEdge e f) v) := by
  refine IsFrame.apply_pair ((SemifreePair.isCoCartesianEdge_edge_proj_iff _).1 ?_) hv
  exact (edge_classesEdge e f).symm ▸
    Prestack.isCoCartesianEdge_sectionMap_app e ((linePoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ f))

end LanglandsStatement

end
