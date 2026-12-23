import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleCover
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CoveredCrystals
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CrystalMaps
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Point

/-!
# Crystals of rank one on a prestack covered by a rational point

Let a rational point of a prestack cover the reduced points, and let perverse coconnectivity of a
crystal be read on its value there.  Then maps of crystals are read there too, and a crystal with
the field as its value, such as the structure crystal, is a simple object of the perverse crystals.

## Main results

* `LanglandsStatement.isSimplePerverse_of_coversReduced`: the crystals of rank one.
* `LanglandsStatement.isSimplePerverse_structureSheaf_of_coversReduced`: the structure crystal.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat SatakeTheory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hw : (dgPoints.algebra Y).app _ w = algebraVertex R)

include hw in
/-- The value at a dg point in the fibre of the modules is the value in the modules over the algebra
of the point. -/
theorem underlyingEvaluation_iff_pointValue
    (P : ∀ T : SSet.{u + 1}, ((QCoh Y : SSet.{u + 1}) ⟶ T) → Prop) :
    P _ (underlyingEvaluation Y w) ↔ P _ (pointValue hw) := by
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (e : (QCoh Y : SSet.{u + 1}) ⟶ underlying (modProj v)),
      e ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = pointValue hw ≫ moduleCategoryIncl R →
        (P _ e ↔ P _ (pointValue hw)) := by
    rintro v rfl e he
    rw [(cancel_mono (moduleCategoryIncl R)).1 he]
  exact key _ hw _ (underlyingEvaluation_incl hw)

/-- The value at a point keeps small colimits. -/
theorem preservesSmallColimits_value : SSet.PreservesSmallColimits.{u} (pointValue hw) := by
  refine (underlyingEvaluation_iff_pointValue hw fun _ e => SSet.PreservesSmallColimits.{u} e).1 ?_
  obtain ⟨hY, hcol⟩ := SheafSuspensions.qcoh_stable_colimits Y
  have := hY.quasicategory
  have : Quasicategory (underlying (modProj ((dgPoints.algebra Y).app _ w)) : SSet.{u + 1}) := by
    rw [hw]
    exact quasicategory_moduleCategory R
  exact (preservesSmallColimits_iff _).2 fun K hK d z hd => (hcol K hK d z hd.1).1 hd _

end DerivedGeometry.Prestack

/-- Over a field the endomorphisms of a shift of the algebra are zero or invertible. -/
theorem DerivedGeometry.eq_zero_or_isIso {k : Type u} [CommRing k] [Algebra ℚ k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsField R.1.zeroHomology) {n : ℤ}
    (g : (stableUnit R)⟦n⟧ ⟶ (stableUnit R)⟦n⟧) : g = 0 ∨ IsIso g := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_id g
  refine (eq_or_ne r 0).imp (fun h => by rw [h, zero_smul]) fun h => ?_
  obtain ⟨s, hs⟩ := hR.mul_inv_cancel h
  exact ⟨s • 𝟙 _, by rw [Linear.smul_comp, Category.id_comp, smul_smul, hs, one_smul],
    by rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_comm, hs, one_smul]⟩

namespace LanglandsStatement

open DerivedGeometry Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k}
  {w : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌}

/-- The value at a dg point, on the triangulated homotopy categories. -/
abbrev stableValue {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R) :
    StableHomotopy (SheafSuspensions.qcoh_stable_colimits Y.deRham).1 ⥤ StableModules R :=
  StableHomotopy.map _ _ (pointValue hw)

/-- The value is the module. -/
theorem exists_stableValue_eq {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
    (F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) : ∃ M : SemifreeModule R.1.obj,
      (stableValue hw).obj (stableObj _ F) = stableModule M ∧
        tupleOf (sectionValue _ F w) = oneTuple R M := by
  obtain ⟨M, hM⟩ := exists_eq_moduleObject ((pointValue hw).app _ F)
  refine ⟨M, congrArg (stableObj _) hM, ?_⟩
  have h := congrArg (fun f : (QCoh Y.deRham : SSet.{u + 1}) ⟶ moduleFamily k =>
    f.app (op ⦋0⦌) F) (underlyingEvaluation_incl hw)
  rw [sectionValue_eq_underlyingEvaluation]
  refine (congrArg tupleOf h).trans ?_
  refine (tupleOf_moduleCategoryIncl R ((pointValue hw).app _ F)).trans ?_
  rw [hM, moduleOf_moduleObject]

/-- The value of the structure crystal is the algebra. -/
theorem stableValue_structureSheaf {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R) :
    (stableValue hw).obj (stableObj _ (structureSheaf Y.deRham)) = stableUnit R := by
  obtain ⟨M, hF, hM⟩ := exists_stableValue_eq hw (structureSheaf Y.deRham)
  rw [tupleOf_sectionValue_eq, valueTuple_structureSheaf hw] at hM
  injection hM with _ _ h
  exact hF.trans (congrArg stableModule (congrFun h (⟨0, Nat.one_pos⟩ : Fin 1))).symm

/-- The value has no homology in a degree if there are no maps from that shift of the algebra. -/
theorem valueVanishes_iff_stableValue [IsAlgClosed k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex R)
    (G : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌) (m : ℤ) : ValueVanishes Y G w m ↔
      ∀ g : (stableUnit R)⟦m⟧ ⟶ (stableValue hw).obj (stableObj _ G), g = 0 := by
  obtain ⟨M, hG, hM⟩ := exists_stableValue_eq hw G
  rw [hG, forall_stableUnit_shift_eq_zero_iff]
  unfold ValueVanishes
  rw [hM]
  exact ⟨fun h => h (⟨0, Nat.one_pos⟩ : Fin 1), fun h _ => h⟩

variable [IsAlgClosed k]

/-- A value isomorphic to the ground field has homology in degree zero alone. -/
theorem valueVanishes_iff_ne_zero
    (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex (groundSemifree k))
    {F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (i : stableUnit (groundSemifree k) ≅ (stableValue hw).obj (stableObj _ F)) (m : ℤ) :
    ValueVanishes Y F w m ↔ m ≠ 0 := by
  let U := stableUnit (groundSemifree k)
  have h : ValueVanishes Y F w m ↔ ∀ g : U⟦m⟧ ⟶ U, g = 0 := by
    rw [valueVanishes_iff_stableValue hw]
    exact ⟨fun H g => (cancel_mono i.hom).1 ((H _).trans zero_comp.symm),
      fun H g => (cancel_mono i.inv).1 ((H _).trans zero_comp.symm)⟩
  have hK : IsField (groundSemifree k).1.zeroHomology :=
    (zeroHomologyGroundEquiv k).toMulEquiv.isField (Field.toIsField k)
  have := hK.isDomain
  rw [h, forall_stableUnit_shift_eq_zero_iff]
  refine ⟨?_, fun hm => ?_⟩
  · rintro h rfl
    exact not_unit_homologyVanishes _ h
  · have := (isSmoothIntegral_ground k).discrete m hm
    exact unit_homologyVanishes _

variable {a : Y.obj} (ha : Y.CoversReduced a) (hk : Nonempty (Y.p.obj a ≅ CommAlgCat.of k k))
  (hw : (dgPoints.algebra Y.deRham).app _ w = algebraVertex (groundSemifree k))
  (hwa : Nonempty (a ≅ ClassicalPrestack.classicalPointAt w))
  (hQ : ∀ G : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌,
    G ∈ perverseCoconnective Y ↔ ∀ m > 0, ValueVanishes Y G w m)

include ha hk hwa hQ

/-- **Crystals of rank one are simple perverse** on a prestack whose reduced points are covered by a
rational point at which perverse coconnectivity is read. -/
theorem isSimplePerverse_of_coversReduced {F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (i : stableUnit (groundSemifree k) ≅ (stableValue hw).obj (stableObj _ F)) :
    IsSimplePerverse Y F := by
  have hK : IsField (groundSemifree k).1.zeroHomology :=
    (zeroHomologyGroundEquiv k).toMulEquiv.isField (Field.toIsField k)
  have := hK.isDomain
  have hR := (isSmoothIntegral_ground k).discrete
  let e : MvPolynomial (Fin 0) k ≃ₐ[k] Y.p.obj a :=
    (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).trans (CommAlgCat.algEquivOfIso hk.some.symm)
  have he : e.toAlgHom.Etale := RingHom.Etale.of_bijective e.bijective
  let U := stableUnit (groundSemifree k)
  have hv := valueVanishes_iff_ne_zero hw i
  let u (m n : ℤ) (h : 1 + m = n) : U⟦(1 : ℤ)⟧⟦m⟧ ≅ U⟦n⟧ :=
    ((shiftFunctorAdd' (StableModules (groundSemifree k)) 1 m n h).app U).symm
  let i₀ : U⟦(0 : ℤ)⟧ ≅ (stableValue hw).obj (stableObj _ F) := (shiftFunctorZero _ ℤ).app U ≪≫ i
  have hS := (SheafSuspensions.qcoh_stable_colimits Y.deRham).1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hS)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory _)
    (preservesSmallColimits_value hw)
  refine isSimpleIn_coconnectiveHeart hS _ (preservesSmallColimits_value hw) (U⟦(1 : ℤ)⟧)
    (fun G => ?_) ⟨fun M hM M' hs => ?_, ?_⟩ ⟨(u (-1) 0 (by omega) ≪≫ i₀).hom, fun h => ?_⟩
    fun G hG q hq g hg => ?_
  · simp_rw [hQ, valueVanishes_iff_stableValue hw]
    exact ⟨fun H m hm g => (cancel_epi (u (m - 1) m (by omega)).hom).1
        ((H (m - 1) (by omega) _).trans comp_zero.symm),
      fun H m hm g => (cancel_epi (u m (1 + m) rfl).inv).1
        ((H _ (by omega) _).trans comp_zero.symm)⟩
  · refine ClassicalPrestack.subsingleton_hom_of_cover he hR hw hwa ha
      (fun m hm => (hv m).2 hm.ne) fun m hm => ?_
    have h := (hQ M).1 hM (m + 1) (by omega)
    unfold ValueVanishes at h
    rw [tupleOf_sectionValue_eq] at h ⊢
    exact (SheafSuspensions.homologyVanishes_iff_of_isSuspension
      (SheafSuspensions.isSuspension_underlyingEvaluation w hs) m).1 h
  · exact (hQ _).2 fun m hm => (hv m).2 (by omega)
  · refine (hv 0).1 ((valueVanishes_iff_stableValue hw _ 0).2 fun g => ?_) rfl
    have hi : i₀.hom = 0 := (cancel_epi (u (-1) 0 (by omega)).hom).1 (h.trans comp_zero.symm)
    rw [← Category.comp_id g, ← i₀.inv_hom_id, hi, comp_zero, comp_zero]
  · let j := u (-1) 0 (by omega)
    obtain h | h := eq_zero_or_isIso hK (j.inv ≫ g ≫ i₀.inv)
    · exact (cancel_epi j.inv).1 ((cancel_mono i₀.inv).1 (by simpa using h))
    have : IsIso (g ≫ i₀.inv) := IsIso.of_isIso_comp_left j.inv _
    have : IsIso g := IsIso.of_isIso_comp_right _ i₀.inv
    let z : stableObj hS F ⟶ stableObj hS G := 0
    exact absurd (ClassicalPrestack.hom_ext_of_cover he hR hw hwa ha
      (fun m hm => (hv m).2 hm.ne) ((hQ G).1 hG)
      ((underlyingEvaluation_iff_pointValue hw fun _ e => (hoFunctor.map e).toFunctor.map q =
        (hoFunctor.map e).toFunctor.map z).2 ((cancel_epi g).1 (hg.trans
          (comp_zero.symm.trans (congrArg _ (Functor.map_zero (stableValue hw) _ _).symm)))))) hq

include hw in
/-- In particular the structure crystal is. -/
theorem isSimplePerverse_structureSheaf_of_coversReduced :
    IsSimplePerverse Y (structureSheaf Y.deRham) :=
  isSimplePerverse_of_coversReduced ha hk hw hwa hQ (eqToIso (stableValue_structureSheaf hw).symm)

end LanglandsStatement
