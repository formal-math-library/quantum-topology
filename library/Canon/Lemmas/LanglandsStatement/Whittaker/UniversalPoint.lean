import Canon.Lemmas.DerivedGeometry.ReducedPoints.ResolutionClasses
import Canon.Lemmas.LanglandsStatement.Whittaker.ClassesFamily
import Mathlib.RingTheory.FiniteType

/-!
# The universal lift

The resolution of `k[t]` with the class of a cycle over `t` is universal among semifree algebras
with a class and a lift of the class: each lift gives a map out of it, compatibly with all maps.
The map of the cycle itself is idempotent and fixes the classes of frames of a sheaf.

## Main definitions and results

* `LanglandsStatement.lineAlgebra k`, `LanglandsStatement.lineCycle k`,
  `LanglandsStatement.linePoint k`;
* `LanglandsStatement.pointHom p a ha`, with `pointHom_comp`;
* `LanglandsStatement.zeroCyclesMap_pointMap_lineCycle`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet DerivedGeometry CommDGAlgCat

namespace LanglandsStatement

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The polynomial ring in one variable, as an algebra of finite type. -/
def lineAlgebra : RanContractible.Algebras k :=
  ⟨CommAlgCat.of k (MvPolynomial (Fin 1) k),
    inferInstanceAs (Algebra.FiniteType k (MvPolynomial (Fin 1) k))⟩

/-- A cycle of its resolution over the variable. -/
theorem exists_lineCycle :
    ∃ x : zeroCycles ((RanContractible.resolution k).obj (lineAlgebra k)).1,
      DerivedGeometry.resolutionPoint (lineAlgebra k).obj x = MvPolynomial.X (0 : Fin 1) := by
  let i := (RanContractible.resolutionPiZeroIso k).app (lineAlgebra k)
  obtain ⟨x, hx⟩ := RanContractible.surjective_cycleClass
    ((RanContractible.resolution k).obj (lineAlgebra k))
    (i.inv.hom (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k))
  refine ⟨x, (RanContractible.resolutionPiZeroIso_cycleClass (lineAlgebra k) x).symm.trans ?_⟩
  refine (congrArg i.hom.hom hx).trans ?_
  exact congr($(i.inv_hom_id).hom (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k))

/-- The cycle over the variable. -/
def lineCycle : zeroCycles ((RanContractible.resolution k).obj (lineAlgebra k)).1 :=
  (exists_lineCycle k).choose

/-- It lies over the variable. -/
theorem resolutionPoint_lineCycle :
    DerivedGeometry.resolutionPoint (lineAlgebra k).obj (lineCycle k) = MvPolynomial.X (0 : Fin 1) :=
  (exists_lineCycle k).choose_spec

/-- The universal semifree algebra with a class and a lift. -/
def linePoint : (semifreeClasses k).Elements :=
  ⟨(RanContractible.resolution k).obj (lineAlgebra k),
    ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass
      ((RanContractible.resolution k).obj (lineAlgebra k)) (lineCycle k))⟩

variable {k} (p : (semifreeClasses k).Elements) (a : zeroCycles p.1.1)

/-- The map of dg algebras that takes the variable to a cycle. -/
def pointMap : ((RanContractible.resolution k).obj (lineAlgebra k)).1 ⟶ p.1.1 :=
  RanContractible.augmentation (lineAlgebra k) ≫
    ofZeroCyclesHom (MvPolynomial.aeval fun _ : Fin 1 => a)

/-- It evaluates the polynomial below a cycle at the cycle. -/
theorem zeroCyclesMap_pointMap
    (x : zeroCycles ((RanContractible.resolution k).obj (lineAlgebra k)).1) :
    zeroCyclesMap (pointMap p a) x = MvPolynomial.aeval (fun _ : Fin 1 => a)
      (show MvPolynomial (Fin 1) k from
        DerivedGeometry.resolutionPoint (lineAlgebra k).obj x) :=
  Subtype.ext rfl

/-- It takes the cycle over the variable to the cycle. -/
theorem zeroCyclesMap_pointMap_lineCycle :
    zeroCyclesMap (pointMap p a) (lineCycle k) = a :=
  (zeroCyclesMap_pointMap p a _).trans
    ((congrArg (MvPolynomial.aeval fun _ : Fin 1 => a) (resolutionPoint_lineCycle k)).trans
      (MvPolynomial.aeval_X _ _))

variable (ha : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 a) = p.2)

/-- A lift of the class, as a map out of the universal one. -/
def pointHom : linePoint k ⟶ p :=
  CategoryOfElements.homMk _ _ (homOfMap (pointMap p a)) (by
    refine Eq.trans ?_ ha
    refine Eq.trans ?_ (congrArg (fun x => ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.cycleClass p.1 x)) (zeroCyclesMap_pointMap_lineCycle p a))
    exact (congrArg ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.semifreePiZero_map_homOfMap_cycleClass
        (X := (linePoint k).1) (pointMap p a) (lineCycle k))))

/-- Its map of dg algebras. -/
theorem underlyingAlgMap_pointHom : underlyingAlgMap (pointHom p a ha).val = pointMap p a :=
  underlyingAlgMap_homOfMap _

/-- Two lifts with equal cycles give one map. -/
theorem pointHom_congr {b : zeroCycles p.1.1} (h : a = b)
    (hb : ((CommAlgCat.toReduction k).app _).hom (RanContractible.cycleClass p.1 b) = p.2) :
    pointHom p a ha = pointHom p b hb := by
  subst h
  rfl

include ha in
omit [Algebra ℚ k] in
/-- The image of a lift is a lift. -/
theorem toReduction_cycleClass_map {q : (semifreeClasses k).Elements} (f : p ⟶ q) :
    ((CommAlgCat.toReduction k).app _).hom
      (RanContractible.cycleClass q.1 (zeroCyclesMap (underlyingAlgMap f.val) a)) = q.2 := by
  refine Eq.trans ?_ f.2
  refine Eq.trans ?_ (congrArg ((reducedSemifreePiZero k).map f.val).hom ha)
  exact congrArg ((CommAlgCat.toReduction k).app _).hom
    (RanContractible.semifreePiZero_map_cycleClass f.val a).symm

/-- A map takes the map of a lift to that of its image. -/
theorem pointHom_comp {q : (semifreeClasses k).Elements} (f : p ⟶ q) :
    pointHom p a ha ≫ f =
      pointHom q _ (toReduction_cycleClass_map p a ha f) := by
  refine CategoryOfElements.ext _ _ _ ?_
  show homOfMap (pointMap p a) ≫ f.val = homOfMap (pointMap q _)
  rw [← homOfMap_underlyingAlgMap f.val, ← homOfMap_comp, underlyingAlgMap_homOfMap]
  refine congrArg homOfMap ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext ?_)
  refine AlgHom.ext fun x => ?_
  exact congrArg (fun φ : MvPolynomial (Fin 1) k →ₐ[k] zeroCycles q.1.1 => (φ x).1)
    (MvPolynomial.comp_aeval (fun _ : Fin 1 => a) (zeroCyclesMap (underlyingAlgMap f.val)))

variable (k) in
/-- The map of the cycle over the variable. -/
def lineProjection : linePoint k ⟶ linePoint k :=
  pointHom (linePoint k) (lineCycle k) rfl

variable (k) in
/-- It is idempotent. -/
theorem lineProjection_comp : lineProjection k ≫ lineProjection k = lineProjection k :=
  (pointHom_comp _ _ _ _).trans (pointHom_congr _ _ _
    ((congrArg (fun φ => zeroCyclesMap φ (lineCycle k)) (underlyingAlgMap_pointHom _ _ _)).trans
      (zeroCyclesMap_pointMap_lineCycle _ _)) _)

variable (k) in
/-- It fixes all classes of degree zero. -/
theorem zeroHomologyMap_lineProjection (c : (linePoint k).1.1.zeroHomology) :
    zeroHomologyMap (underlyingAlgMap (lineProjection k).val) c = c := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine Ideal.Quotient.eq.2 ?_
  rw [← RanContractible.ker_cycleClass, RingHom.mem_ker, map_sub, sub_eq_zero]
  let i := (RanContractible.resolutionPiZeroIso k).app (lineAlgebra k)
  refine (fun h => ((congr($(i.hom_inv_id).hom _)).symm.trans (congrArg i.inv.hom h)).trans
    congr($(i.hom_inv_id).hom _)) ?_
  refine (RanContractible.resolutionPiZeroIso_cycleClass (lineAlgebra k) _).trans
    (Eq.trans ?_ (RanContractible.resolutionPiZeroIso_cycleClass (lineAlgebra k) x).symm)
  refine (congrArg (fun φ => DerivedGeometry.resolutionPoint (lineAlgebra k).obj (zeroCyclesMap φ x))
    (underlyingAlgMap_pointHom (linePoint k) (lineCycle k) rfl)).trans ?_
  refine (congrArg (DerivedGeometry.resolutionPoint (lineAlgebra k).obj)
    (zeroCyclesMap_pointMap (linePoint k) (lineCycle k) x)).trans ?_
  refine (MvPolynomial.comp_aeval_apply _ _ _).trans ?_
  refine (congrArg (fun v : MvPolynomial (Fin 1) k =>
    MvPolynomial.aeval (fun _ : Fin 1 => v) _) (resolutionPoint_lineCycle k)).trans ?_
  have h : (fun _ : Fin 1 => (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) = MvPolynomial.X :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [h]
  exact MvPolynomial.aeval_X_left_apply _

variable (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)

/-- **It fixes the classes of frames.** -/
theorem classesPush_lineProjection {v : (classesPair e (linePoint k)).module.toDGModule.cycles 0}
    (hv : IsFrame (R := (classesPair e (linePoint k)).alg.1)
      (classesPair e (linePoint k)).module.toDGModule v) :
    classesPush e (lineProjection k) (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := by
  obtain ⟨r, hr⟩ := hv.bijective_smul_class.2 (classesPush e (lineProjection k) (QuotientAddGroup.mk v))
  have h2 : (r * r) • (QuotientAddGroup.mk v : (classesPair e (linePoint k)).module.toDGModule.homology 0) =
      r • QuotientAddGroup.mk v := by
    have h := classesPush_comp e (lineProjection k) (lineProjection k) (QuotientAddGroup.mk v)
    rw [lineProjection_comp, ← hr, map_smulₛₗ, ← hr] at h
    rw [mul_smul]
    exact (congrArg (fun c => c • r • _) (zeroHomologyMap_lineProjection k r)).symm.trans h.symm
  obtain ⟨s, hs⟩ := ((isFrame_pushCycle_classesEdge e (lineProjection k) hv).bijective_smul_class.2
    (QuotientAddGroup.mk v))
  have h1 : s * r = 1 := by
    refine hv.bijective_smul_class.1 ?_
    show (s * r) • _ = (1 : (linePoint k).1.1.zeroHomology) • _
    rw [one_smul, mul_smul]
    refine (congrArg (s • ·) hr).trans ?_
    exact (congrArg (s • ·) (classesPush_mk e _ v)).trans hs
  have h3 : r * r = r := hv.bijective_smul_class.1 h2
  have h4 : r = 1 := by
    calc r = (s * r) * r := by rw [h1, one_mul]
      _ = s * (r * r) := mul_assoc _ _ _
      _ = 1 := by rw [h3, h1]
  exact hr.symm.trans ((congrArg (· • _) h4).trans (one_smul _ _))

end LanglandsStatement

end
