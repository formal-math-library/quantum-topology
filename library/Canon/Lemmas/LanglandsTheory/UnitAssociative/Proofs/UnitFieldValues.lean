import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.TupleTransport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitBounds
import Canon.Lemmas.LanglandsTheory.UnitSection.Locus

/-!
# The values at field points of the pullback along the unit section

Pulled back along the unit section to the curve, a sheaf on the local Hecke space of one point that
is the delta crystal at the unit over every rational point is not zero at rational points, and it
has lines as values at the points with field algebras when its values at field points of the unit
locus live in degree zero and are at most lines.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.

## Main results

* `LanglandsTheory.nontrivial_modules_unitSection`: the values at rational points are not zero;
* `LanglandsTheory.fieldValues_unitSection`: the values at points with field algebras.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement AlgebraicGeometry

noncomputable section

namespace LanglandsTheory

section Pairs

variable {k : Type u} [CommRing k]

/-- Classes that are multiples of each non-zero one, read on a tuple of a pair. -/
theorem exists_smul_eq_of_tuple_eq {P : SemifreePair k} {T : SemifreeTuple k} (hP : P.tuple = T)
    (h : ∀ i, ∀ x : (T.toModuleTuple.obj i).homology 0, x ≠ 0 →
      ∀ z, ∃ t : T.toModuleTuple.alg.zeroHomology, t • x = z)
    (x y : P.module.toDGModule.homology 0) (hy : y ≠ 0) :
    ∃ t : P.alg.1.zeroHomology, t • y = x := by
  subst hP
  exact h (0 : Fin 1) y hy x

/-- Where homology in degree zero of a pair is zero it vanishes at the tuple of the pair. -/
theorem homologyVanishes_zero_of_subsingleton {P : SemifreePair k} {T : SemifreeTuple k}
    (hP : P.tuple = T) [Subsingleton (P.module.toDGModule.homology 0)] :
    ∀ i, (T.obj i).toDGModule.HomologyVanishes 0 := by
  subst hP
  exact fun _ x hx => AddSubgroup.mem_addSubgroupOf.1
    ((QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : P.module.toDGModule.cycles 0)).1
      (Subsingleton.elim _ _))

/-- The tuple of a pair has a position. -/
theorem nonempty_index_of_tuple_eq {P : SemifreePair k} {T : SemifreeTuple k}
    (hP : P.tuple = T) : Nonempty (Fin T.index.card) := by
  subst hP
  exact ⟨(0 : Fin 1)⟩

/-- A tuple with classes in degree zero alone has no homology in the other degrees. -/
theorem homologyVanishes_of_forall_eq_zero {T : SemifreeTuple k}
    (h : ∀ i, (∀ (q : ℤ) (x : (T.toModuleTuple.obj i).homology q), x ≠ 0 → q = 0) ∧
      ∀ x : (T.toModuleTuple.obj i).homology 0, x ≠ 0 →
        ∀ z, ∃ t : T.toModuleTuple.alg.zeroHomology, t • x = z) {n : ℤ}
    (hn : n ≠ 0) : ∀ i, (T.obj i).toDGModule.HomologyVanishes n := fun i x hx => by
  by_contra hxb
  exact hn ((h i).1 n (QuotientAddGroup.mk ⟨x, hx⟩) fun he => hxb
    (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 he)))

end Pairs

namespace CrystalPoint

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k}

/-- The point under the dg point of a point is that point. -/
theorem classicalPointAt_dgPoint (z : CrystalPoint Y) :
    ClassicalPrestack.classicalPointAt (dgPoint z) = z.pt := by
  have e : toDgPoints Y ≫ ClassicalPrestack.classicalPoints Y = nerveMap (toPoint Y) :=
    ((reassoc_of% (Prestack.isPullback_dgPoints Y.deRham).lift_fst _ _ (toDeRham_proj Y)) _).trans
      ((isPullback_fibreProduct _ _).lift_fst _ _ (nerveMap_toPoint_proj Y))
  exact congrArg nerveEquiv
    (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) (nerveEquiv.symm z))

/-- The dg point of a point with a field algebra is one over a field algebra. -/
theorem isFieldAlgebra_resolvedObj (z : CrystalPoint Y) (hz : IsField z.alg) :
    IsFieldAlgebra (resolvedObj k z.alg) :=
  let := hz.toField
  isFieldAlgebra_resolvedAlgebra (k := k) z.alg

/-- Where the classes in degree zero of the value at a point are multiples of each non-zero one, so
are the elements of its module. -/
theorem exists_smul_eq_of_valueTuple_eq (F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (w : CrystalPoint Y) {T : SemifreeTuple k} (hT : valueTuple Y.deRham F (dgPoint w) = T)
    (h : ∀ i, (∀ (q : ℤ) (x : (T.toModuleTuple.obj i).homology q), x ≠ 0 → q = 0) ∧
      ∀ x : (T.toModuleTuple.obj i).homology 0, x ≠ 0 →
        ∀ z, ∃ t : T.toModuleTuple.alg.zeroHomology, t • x = z)
    (x y : ((modules F).obj w).module) (hy : y ≠ 0) : ∃ c : w.alg, x = c • y := by
  obtain ⟨t, ht⟩ := exists_smul_eq_of_tuple_eq ((tuple_sheafPair F _).trans hT)
    (fun i => (h i).2) x y hy
  obtain ⟨c, rfl⟩ := (CommAlgCat.algEquivOfIso (modulesRingIso F w)).surjective t
  exact ⟨c, ht.symm⟩

/-- Where the module at a point is zero, homology in degree zero vanishes at the value. -/
theorem homologyVanishes_zero_of_valueTuple_eq
    (F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (w : CrystalPoint Y) {T : SemifreeTuple k} (hT : valueTuple Y.deRham F (dgPoint w) = T)
    (h : ¬ Nontrivial ((modules F).obj w).module) :
    ∀ i, (T.obj i).toDGModule.HomologyVanishes 0 :=
  have : Subsingleton ((Prestack.sheafPair F (dgPoint w)).module.toDGModule.homology 0) :=
    not_nontrivial_iff_subsingleton.1 h
  homologyVanishes_zero_of_subsingleton ((tuple_sheafPair F _).trans hT)

end CrystalPoint

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)
  (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
include hH in
/-- Points with trivial modification over one rational point are related by a morphism. -/
theorem nonempty_hom_of_isTrivialModification {A B : RootedGrassmannianPoint k H X 0}
    (hA : UnitLocus.IsTrivialModification A) (hB : UnitLocus.IsTrivialModification B)
    (eA : A.point.chain.algebra ≅ CommAlgCat.of k k)
    (eB : B.point.chain.algebra ≅ CommAlgCat.of k k) {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hpA : ∀ i, LanglandsStatement.testHom eA.hom ≫ A.point.chain.points i = x)
    (hpB : ∀ i, LanglandsStatement.testHom eB.hom ≫ B.point.chain.points i = x) :
    Nonempty (A ⟶ B) := by
  let r : k ≃+* B.point.chain.algebra := (CommAlgCat.algEquivOfIso eB.symm).toRingEquiv
  have : IsLocalRing A.point.chain.algebra :=
    (CommAlgCat.algEquivOfIso eA.symm).toRingEquiv.isLocalRing
  have : IsLocalRing B.point.chain.algebra := r.isLocalRing
  have hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c := fun c _ => by
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (r.symm c)
    exact ⟨r d, by rw [← map_mul, ← hd, RingEquiv.apply_symm_apply]⟩
  obtain ⟨φ, -⟩ := Grassmannian.exists_hom_of_isTrivialModification hH hA hB hsq
    (eA.hom ≫ eB.inv) fun p => by
      rw [PuncturedDiscData.testHom_comp, Category.assoc, hpA, ← hpB p, ← Category.assoc,
        ← PuncturedDiscData.testHom_comp, Iso.hom_inv_id, PuncturedDiscData.testHom_id,
        Category.id_comp]
  exact ⟨φ⟩

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
include hH in
/-- **The delta crystal at the unit is not zero in degree zero at a rational point with trivial
modification.** -/
theorem not_forall_homologyVanishes_of_isTrivialModification
    (hdelta : ∀ x, IsDeltaAtUnit P M hM x) (z : CrystalPoint (grassmannianGerbe k H X 0))
    (hz : IsField z.alg) (e : (grassmannianGerbe k H X 0).p.obj z.pt ≅ CommAlgCat.of k k)
    (htriv : UnitLocus.IsTrivialModification z.pt.obj) :
    ¬ ∀ i, ((valueTuple _ (grassmannianRestriction M hM)
      (CrystalPoint.dgPoint z)).obj i).toDGModule.HomologyVanishes 0 := by
  intro hv₀
  let x : testScheme (CommAlgCat.of k k) ⟶ X :=
    LanglandsStatement.testHom e.hom ≫ z.pt.obj.point.chain.points 0
  obtain ⟨b₀, hb₀, -, -, hval⟩ := hdelta x
  obtain ⟨y₀, hy₀, ⟨i⟩⟩ := GrassmannianValueFixtures.exists_point_over _ b₀
    (nonempty_iso_of_mem_pointsOver hb₀)
  have hline := (hval y₀ (isChart_ground _ hy₀) ⟨i⟩).2
  obtain ⟨e₀⟩ := nonempty_iso_of_mem_pointsOver hb₀
  have hpos := (mem_pointsOver_orbitPoints.1 hb₀).2
  have := subsingleton_label z.pt.obj
  have hlab : ∀ p, LanglandsStatement.testHom e.hom ≫ z.pt.obj.point.chain.points p = x :=
    fun p => congrArg (fun p => LanglandsStatement.testHom e.hom ≫ z.pt.obj.point.chain.points p)
      (Subsingleton.elim p 0)
  have hfb : ∀ j, LanglandsStatement.testHom e₀.hom ≫ b₀.obj.obj.point.chain.points j = x :=
    fun j => (congrArg (_ ≫ ·) (b₀.property j)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ x) (((PuncturedDiscData.testHom_comp _ _).symm.trans
        (congrArg LanglandsStatement.testHom
          (CommAlgCat.hom_ext (Subsingleton.elim _ _) : _ = 𝟙 (CommAlgCat.of k k)))).trans
            (PuncturedDiscData.testHom_id _))).trans (Category.id_comp x)))
  obtain ⟨φ⟩ := nonempty_hom_of_isTrivialModification hH
    (UnitLocus.isTrivialModification_of_hasPosition_zero b₀.obj.obj hpos) htriv e₀ e hfb hlab
  have hshape := (hasPosition_iff_shape.1 hpos).2
  have hy : (Prestack.dgPoints.algebra _).app _ ((Prestack.dgPointsMap
      (ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion (H := H) x))).app _ y₀) =
      algebraVertex (groundSemifree k) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra _) (op ⦋0⦌)) y₀).trans hy₀
  have hv := forall_homologyVanishes_of_common_label hH M hM
    (CrystalPoint.isFieldAlgebra_resolvedObj z hz) (isFieldAlgebra_groundSemifree k)
    (CrystalPoint.algebra_dgPoint z) hy (c := z.pt) (c' := b₀.obj)
    (eqToHom (CrystalPoint.classicalPointAt_dgPoint z)) i.hom.hom k e.hom.hom e₀.hom.hom
    (fun p q => (hlab p).trans (hfb q).symm) (hasPositionShape_of_hom φ hshape) hshape hv₀
  have hv' : ValueVanishes _ (fibreRestriction M hM x) y₀ 0 := by
    refine (valueVanishes_fibreRestriction_iff M hM x y₀ 0).2 ?_
    unfold ValueVanishes
    rwa [tupleOf_sectionValue]
  have hne : Nonempty (Fin (tupleOf
      (Prestack.sectionValue _ (fibreRestriction M hM x) y₀)).index.card) := by
    rw [tupleOf_sectionValue]
    exact nonempty_index_of_tuple_eq (tuple_sheafPair _ _)
  obtain ⟨a⟩ := hne
  obtain ⟨c, hc, hcb, -⟩ := hline a
  exact hcb (hv' a hc)

/-- The pullback to tuples of one label along the unit section. -/
abbrev unitCrystal :
    (Prestack.QCoh (pointsStack X (ULift.{u} (Fin 1))).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (ClassicalPrestack.deRhamMap (UnitSection.unitSection hH (n := 0)))).app _
    (grassmannianRestriction M hM)

/-- The unit over a point of the curve in the reduction of an algebra. -/
abbrev unitCrystalPoint (w : CrystalPoint (CrystalPoint.schemePrestack X)) :
    CrystalPoint (grassmannianGerbe k H X 0) :=
  (CrystalPoint.mapPoints (UnitSection.unitSection hH (n := 0))).obj
    ((CrystalPoint.mapPoints (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj w)

/-- The values at a point of the curve are those at the unit over it. -/
theorem valueTuple_unitSection (w : CrystalPoint (CrystalPoint.schemePrestack X)) :
    valueTuple _ ((underlyingPullback (ClassicalPrestack.deRhamMap
        (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app (op ⦋0⦌) (unitCrystal hH M hM))
        (CrystalPoint.dgPoint w) =
      valueTuple _ (grassmannianRestriction M hM)
        (CrystalPoint.dgPoint (unitCrystalPoint hH w)) :=
  (CrystalPoint.valueTuple_pullback_deRhamMap _ _ w).trans
    (CrystalPoint.valueTuple_pullback_deRhamMap _ _ _)

/-- **The pullback along the unit section is not zero at rational points.** -/
theorem nontrivial_modules_unitSection (hdelta : ∀ x, IsDeltaAtUnit P M hM x)
    (w : CrystalPoint (CrystalPoint.schemePrestack X))
    (hw : Function.Bijective (algebraMap k w.alg)) :
    Nontrivial ((CrystalPoint.modules ((underlyingPullback (ClassicalPrestack.deRhamMap
      (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app (op ⦋0⦌)
        (unitCrystal hH M hM))).obj w).module := by
  by_contra hn
  let z := unitCrystalPoint hH w
  have hfield : IsField w.alg :=
    (RingEquiv.ofBijective _ hw).toMulEquiv.symm.isField (Field.toIsField k)
  have : IsReduced w.alg := by
    let := hfield.toField
    infer_instance
  let e : CommAlgCat.of k k ≅ (grassmannianGerbe k H X 0).p.obj z.pt :=
    CommAlgCat.isoMk ((AlgEquiv.ofBijective (Algebra.ofId k w.alg) hw).trans
      ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero w.alg)).trans
        (AlgEquiv.quotientBot k w.alg)).symm) ≪≫
      ((resolvedReductionIso k).app w.alg).symm ≪≫ eqToIso z.p_pt.symm
  exact not_forall_homologyVanishes_of_isTrivialModification hH M hM hdelta z hfield e.symm
    (UnitSection.unitSection_mem_unitLocus hH _) (CrystalPoint.homologyVanishes_zero_of_valueTuple_eq
      _ w (valueTuple_unitSection hH M hM w) hn)

/-- **The values at points with field algebras of the pullback along the unit section**, from
those at field points of the unit locus. -/
theorem fieldValues_unitSection
    (hline : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌, (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
      ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0 →
      ∀ i, (∀ (q : ℤ) (x : ((valueTuple _ (grassmannianRestriction M hM) y).toModuleTuple.obj
          i).homology q), x ≠ 0 → q = 0) ∧
        ∀ x : ((valueTuple _ (grassmannianRestriction M hM) y).toModuleTuple.obj i).homology 0,
          x ≠ 0 → ∀ z, ∃ t : (valueTuple _ (grassmannianRestriction M hM)
            y).toModuleTuple.alg.zeroHomology, t • x = z)
    (w : CrystalPoint (CrystalPoint.schemePrestack X)) (hw : IsField w.alg) :
    (∀ a, ∀ n : ℤ, 0 < n → ((valueTuple (pointsStack X (ULift.{u} (Fin 1))).deRham
      (unitCrystal hH M hM) (CrystalPoint.dgPoint ((CrystalPoint.mapPoints
        (CrystalPoint.constantTuple X (ULift.{u} (Fin 1)))).obj w))).obj
          a).toDGModule.HomologyVanishes n) ∧
    ∀ x y : ((CrystalPoint.modules ((underlyingPullback (ClassicalPrestack.deRhamMap
      (CrystalPoint.constantTuple X (ULift.{u} (Fin 1))))).app (op ⦋0⦌)
        (unitCrystal hH M hM))).obj w).module, y ≠ 0 → ∃ c : w.alg, x = c • y := by
  have h := hline _ (CrystalPoint.isFieldAlgebra_resolvedObj (unitCrystalPoint hH w) hw)
    (CrystalPoint.dgPoint (unitCrystalPoint hH w))
    (CrystalPoint.algebra_dgPoint (unitCrystalPoint hH w)) (by
      rw [CrystalPoint.classicalPointAt_dgPoint]
      exact UnitSection.unitSection_mem_unitLocus hH _)
  exact ⟨fun a n hn => CrystalPoint.homologyVanishes_pullback_deRhamMap _
      (homologyVanishes_of_forall_eq_zero h hn.ne') a,
    CrystalPoint.exists_smul_eq_of_valueTuple_eq _ w (valueTuple_unitSection hH M hM w) h⟩

end LanglandsTheory

end
