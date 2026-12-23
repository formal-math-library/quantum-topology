import Canon.Lemmas.LanglandsTheory.Grassmannian.SimpleWeightExamples
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitWeight
import Canon.Lemmas.LanglandsTheory.GrassmannianMaps
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.EtaleCoverAt
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.NonzeroRestriction
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.GerbeAtPoint
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.GroundSimple
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.OriginCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointSimple

/-!
# The half-twisted simple crystal of the trivial group

For the trivial group some half-twisted sheaf on the local Hecke spaces has at every rational point
of the curve a crystal that is free of rank one at the rational points of the Grassmannian.  It is
the simple perverse one of the cocharacter zero and the delta crystal at the unit.  Its shift by one
has the same support and is not perverse.

## Main results

* `DerivedGeometry.Prestack.pointValue_eq_sectionMap`: two forms of the value at a point.
* `SatakeTheory.AreEquivalentModules.nonempty_iso`: equivalent modules are isomorphic.
* `LanglandsStatement.IsFreeAtRoots.isSimpleOfWeightAt`: the simple crystal.
* `LanglandsStatement.IsFreeAtRoots.isDeltaAtUnit`: the delta crystal.
* `LanglandsStatement.exists_isHalfTwisted_not_isSimplePerverse`: the shift.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsTheory

noncomputable section

section Values

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The value of a sheaf in the modules over the algebra of a point is its value in the family. -/
theorem DerivedGeometry.Prestack.pointValue_eq_sectionMap {Y : Prestack k}
    {w : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra Y).app _ w = algebraVertex R)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (moduleCategoryIncl R).app _ ((Prestack.pointValue hw).app _ F) =
      (Prestack.sectionMap _ F).app _ w := by
  rw [← NatTrans.comp_app_apply, Prestack.pointValue_incl, Prestack.sectionMap_eq_qcohFamily]
  exact congrArg ((Prestack.qcohFamily Y).app _) (Prod.ext (InfinityCat.const_app_zero w F)
    (InfinityCat.const_app_zero F w).symm)

/-- Equivalent modules over one algebra are isomorphic in its homotopy category. -/
theorem SatakeTheory.AreEquivalentModules.nonempty_iso {x y : (moduleCategory R) _⦋0⦌}
    (h : AreEquivalentModules ((moduleCategoryIncl R).app _ x) ((moduleCategoryIncl R).app _ y)) :
    Nonempty (hoObj x ≅ hoObj y) := by
  obtain ⟨e, he, hp, h₁, h₀⟩ := h
  let v := algebraVertex R
  let e₁ : (Mod v : SSet.{u + 1}) _⦋1⦌ := ⟨e, (mem_ofSimplex_vertex_iff _ _).2
    ((congrArg Prod.fst hp).trans (congrArg ((DGAlgebra k).σ 0)
      ((mem_ofSimplex_vertex_iff _ _).1 x.1.2)))⟩
  let e₂ : (moduleCategory R) _⦋1⦌ := ⟨e₁, (mem_ofSimplex_vertex_iff _ _).2
    ((congrArg Prod.snd hp).trans (congrArg ((NFin.{u + 1}).σ 0)
      ((mem_ofSimplex_vertex_iff _ _).1 x.2)))⟩
  have := (isSymmetricMonoidal_modProj R).isCoCartesianFibration.1
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk e₂ (Subtype.ext (Subtype.ext h₁))
    (Subtype.ext (Subtype.ext h₀)) : Edge x y)
      (.of_isPullback (Prestack.isPullback_mod v) he : IsCoCartesianEdge (modProj v) e₁)
  exact ⟨@asIso _ _ _ _ _ (isIso_homMk_of_invStruct I)⟩

end Values

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- A value over the ground field that is free of rank one in degree zero is a line. -/
theorem valueIsLine_of_unit_iso {Y : ClassicalPrestack k}
    {w : (Prestack.dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex (groundSemifree k))
    {F : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (i : hoObj ((Prestack.pointValue hw).app _ F) ≅
      hoObj (SatakeTheory.freeLineModule (groundSemifree k) 0)) : ValueIsLine Y F w := by
  refine ⟨fun n => (valueVanishes_iff_ne_zero hw i.symm n).2, ?_⟩
  have := (isSmoothIntegral_ground k).isDomain
  have : Nontrivial (algebraOf (algebraVertex (groundSemifree k))).1.zeroHomology :=
    inferInstanceAs (Nontrivial (groundSemifree k).1.zeroHomology)
  rw [tupleOf_sectionValue_eq, ← Prestack.tupleOf_sectionMap,
    ← Prestack.pointValue_eq_sectionMap hw]
  exact exists_generator_of_unit_iso (y := groundUnitObject k) i rfl

/-- For the trivial group every crystal at a rational point has the support of the cocharacter
zero, if it does not vanish at a dg point over the ground field. -/
theorem isSupportedIn_zero_of_trivialGroup {x : testScheme (CommAlgCat.of k k) ⟶ X}
    {w : (Prestack.dgPoints (grassmannianGerbeAt (H := k) x).deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex (groundSemifree k))
    {F : (Prestack.QCoh (grassmannianGerbeAt (H := k) x).deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (hF : ¬ ValueVanishes _ F w m) :
    IsSupportedIn _ F (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
      ¬ IsSupportedIn _ F (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
        orbitPoints (TrivialGroup.borelTorus k) x 0)) := by
  have hH : HopfAlgebra.IsReductive k k := LanglandsSatake.isReductive_field k
  refine ⟨LanglandsTheory.Grassmannian.isSupportedIn_of_forall_mem _ fun c hc => ?_, fun hn =>
    hF (hn 0 w (isChart_ground _ hw) (fun c hc _ => absurd hc ?_) m)⟩
  · obtain ⟨l, hl, -⟩ := existsUnique_mem_orbitPoints (TrivialGroup.borelTorus k) hH c hc
    obtain rfl : l = 0 := AddMonoidHom.ext fun z => by
      rw [Subsingleton.elim z 0, map_zero, map_zero]
    rwa [LanglandsTheory.Grassmannian.orbitClosurePoints_zero _ hH]
  · rw [LanglandsTheory.Grassmannian.orbitClosurePoints_zero _ hH, Set.sdiff_self]
    exact fun ⟨_, h⟩ => h

section FreeAtRoots

variable {M : (localHeckeSheaves k k X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))} {l : ℤ}
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

omit [IsAlgClosed k] in
/-- A sheaf that is free on one generator of degree `l` at the points with free roots is so at a dg
point over the ground field at each rational point of the curve. -/
theorem IsFreeAtRoots.exists_pointValue (h : IsFreeAtRoots (grassmannianRestriction M hM) l) :
    ∃ (w : (Prestack.dgPoints (grassmannianGerbeAt (H := k) x).deRham : SSet.{u + 1}) _⦋0⦌)
      (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex (groundSemifree k)),
      Nonempty (hoObj ((Prestack.pointValue hw).app _ (fibreRestriction M hM x)) ≅
        hoObj (SatakeTheory.freeLineModule (groundSemifree k) l)) := by
  let R := algebraVertex (groundSemifree k)
  let A := (toAnimated k).app (op ⦋0⦌) R
  let C := ((animatedAlgebras.reducedPiZero k).app _ A : ComposableArrows _ 0).left
  let b : (grassmannianGerbeAt (H := k) x).obj :=
    ⟨⟨TrivialGroupChain.grassmannianPoint fun _ =>
      testHom (CommAlgCat.ofHom (Algebra.ofId k C)) ≫ x,
        TrivialGroupChain.hasBaseChanges_grassmannianPoint _⟩, fun i => rfl⟩
  let w : (Prestack.dgPoints (grassmannianGerbeAt (H := k) x).deRham : SSet.{u + 1}) _⦋0⦌ :=
    ⟨(⟨(ComposableArrows.mk₀ b, A), ComposableArrows.ext₀ rfl⟩, R), rfl⟩
  refine ⟨w, rfl, SatakeTheory.AreEquivalentModules.nonempty_iso ?_⟩
  rw [(Prestack.pointValue_eq_sectionMap rfl (fibreRestriction M hM x)).trans
    (congrArg (fun f => f.app _ w) (GrassmannianMaps.fibreRestriction_value M hM x))]
  exact h _ ((Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (k := k)
    (grassmannianGerbeAt.inclusion (H := k) x))).app _ w) _ rfl rfl

/-- **A sheaf that is free on one generator of degree zero at the points with free roots** gives the
simple crystal of the cocharacter zero if it is half-twisted. -/
theorem IsFreeAtRoots.isSimpleOfWeightAt (h : IsFreeAtRoots (grassmannianRestriction M hM) 0)
    (ht : IsHalfTwisted M) : IsSimpleOfWeightAt (TrivialGroup.borelTorus k) M hM x 0 := by
  obtain ⟨w, hw, ⟨i⟩⟩ := h.exists_pointValue x
  obtain ⟨a, hk, ha⟩ := TrivialGroupChain.exists_etaleCover_grassmannianGerbeAt x
  obtain ⟨hc, hn⟩ := isSupportedIn_zero_of_trivialGroup hw (m := 0)
    fun h => (valueVanishes_iff_ne_zero hw i.symm 0).1 h rfl
  exact ⟨fun _ _ => le_rfl, isSimplePerverse_of_coversReduced ha.coversReduced ⟨eqToIso hk⟩ hw
    (nonempty_iso_grassmannianGerbeAt _ _ ⟨eqToIso hk⟩ (nonempty_iso_of_ground hw))
      (fun _ => mem_perverseCoconnective_grassmannianGerbeAt_iff hw) i.symm, hc, hn, ht⟩

/-- **It gives the delta crystal at the unit.** -/
theorem IsFreeAtRoots.isDeltaAtUnit (h : IsFreeAtRoots (grassmannianRestriction M hM) 0) :
    IsDeltaAtUnit (TrivialGroup.borelTorus k) M hM x := by
  obtain ⟨w, hw, ⟨i⟩⟩ := h.exists_pointValue x
  obtain ⟨b, hb⟩ := LanglandsTheory.Grassmannian.exists_mem_orbitPoints
    (LanglandsSatake.isReductive_field k) (TrivialGroup.borelTorus k) x (l := 0) fun _ _ => le_rfl
  have hb' := nonempty_iso_of_mem_pointsOver hb
  refine ⟨b, hb, hb', LanglandsTheory.Grassmannian.isSupportedIn_of_forall_mem _ fun c hc =>
    nonempty_iso_grassmannianGerbeAt _ _ hb' hc, fun y hy _ => ?_⟩
  obtain ⟨-, ⟨e⟩⟩ := eq_zero_and_nonempty_edge hw nonempty_iso_grassmannianGerbeAt hy
  exact (valueIsLine_ground_iff e hw hy).2 (valueIsLine_of_unit_iso hw i)

end FreeAtRoots

/-- **A half-twisted simple crystal** on the Grassmannian of the trivial group at a rational point:
it is perverse, and its support is the Schubert variety of the cocharacter zero. -/
theorem exists_isHalfTwisted_isSimplePerverse (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧ IsSimplePerverse _ (fibreRestriction M hM x) ∧
        IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
            orbitPoints (TrivialGroup.borelTorus k) x 0)) := by
  obtain ⟨M, hM, ht, h⟩ := exists_isHalfTwisted_restriction X 0 0
  obtain ⟨-, hs, hc, hn, -⟩ := h.isSimpleOfWeightAt x ht
  exact ⟨M, hM, ht, hs, hc, hn⟩

/-- **A half-twisted crystal with the same support that is not perverse**: the shift of that simple
one by one. -/
theorem exists_isHalfTwisted_not_isSimplePerverse (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧ ¬ IsSimplePerverse _ (fibreRestriction M hM x) ∧
        IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
            orbitPoints (TrivialGroup.borelTorus k) x 0)) := by
  obtain ⟨M, hM, ht, h⟩ := exists_isHalfTwisted_restriction X 0 1
  obtain ⟨w, hw, ⟨i⟩⟩ := h.exists_pointValue x
  have hch := isChart_ground (grassmannianGerbeAt (H := k) x) hw
  have hv : ¬ ValueVanishes _ (fibreRestriction M hM x) w 1 := fun hv => by
    unfold ValueVanishes at hv
    rw [tupleOf_sectionValue_eq, ← Prestack.tupleOf_sectionMap,
      ← Prestack.pointValue_eq_sectionMap hw] at hv
    have := (isSmoothIntegral_ground k).isDomain
    exact LanglandsTheory.Grassmannian.not_homologyVanishes_free_one (forall_tupleOf_of_retract
      i.symm.retract (fun P => P.HomologyVanishes 1) (fun g h hgh hN => hN.of_maps g h hgh) hv
        (0 : Fin 1))
  exact ⟨M, hM, ht, fun h => hv (h.1.2 0 w hch 1 (show -((0 : ℕ) : ℤ) < 1 by norm_num)),
    isSupportedIn_zero_of_trivialGroup hw hv⟩

end LanglandsStatement

end
