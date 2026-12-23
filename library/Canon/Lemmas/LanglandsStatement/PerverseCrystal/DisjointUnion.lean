import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.CoproductFibres
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.InfinityCat.ProductMaps
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Functions
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PerverseDegree
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointHeart

/-!
# Perverse crystals on disjoint unions

Crystals on a disjoint union of prestacks in groupoids are the families of crystals on its parts.
Such a crystal is perverse exactly when its restrictions to the parts are, whatever the dimensions
of the parts.

## Main results

* `LanglandsStatement.bijective_dmodPullback_coproductι`: crystals on a disjoint union.
* `LanglandsStatement.isPerverse_coproduct_iff`: perverse crystals on a disjoint union.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace LanglandsStatement

open DerivedGeometry Prestack
open ClassicalPrestack (coproduct coproductι)
open MainEquivalence.PerverseExamples (valueVanishes_iff_of_isSuspension)

variable {k : Type u} [Field k] {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k} {i : ι}

/-- The smooth charts of a part of a disjoint union. -/
theorem isSmoothQuasiFiniteChart_coproductι_iff [IsAlgClosed k] {d : ℕ}
    (y : (dgPoints (X' i).deRham : SSet.{u + 1}) _⦋0⦌) :
    IsSmoothQuasiFiniteChart (coproduct X') d
        ((dgPointsMap (ClassicalPrestack.deRhamMap (coproductι i))).app _ y) ↔
      IsSmoothQuasiFiniteChart (X' i) d y :=
  and_congr Iff.rfl (ClassicalPrestack.forall_finite_coproductι_iff _)

variable [CharZero k]

/-- The value of a pullback of crystals at a point is the value at its image. -/
theorem valueVanishes_dmodPullback_iff {X Y : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (F : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌)
    (y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    ValueVanishes X ((ClassicalPrestack.dmodPullback f).app _ F) y n ↔
      ValueVanishes Y F ((dgPointsMap (ClassicalPrestack.deRhamMap f)).app _ y) n := by
  have h := valueTuple_pullback (ClassicalPrestack.deRhamMap f) F y
  unfold ValueVanishes
  rw [tupleOf_sectionValue_eq, tupleOf_sectionValue_eq, ← h]
  rfl

/-- The values of a zero crystal have no homology. -/
theorem valueVanishes_of_isZeroVertex {X : ClassicalPrestack k}
    {F : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} (hF : IsZeroVertex _ F)
    (y : (dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) (n : ℤ) : ValueVanishes X F y n := by
  unfold ValueVanishes
  rw [sectionValue_eq_underlyingEvaluation]
  exact homologyVanishes_of_isZeroVertex ((isZeroVertex_qcoh_iff _ F).1 hF y) n

/-- **Simplices of crystals on a disjoint union** are families of simplices of crystals on its
parts. -/
theorem bijective_dmodPullback_coproductι (n : ℕ) : Function.Bijective
    fun (F : (QCoh (coproduct X').deRham : SSet.{u + 1}) _⦋n⦌) i =>
      (ClassicalPrestack.dmodPullback (coproductι i)).app _ F := by
  have := ClassicalPrestack.isIso_piLift_dmodPullback_coproductι (X' := X')
  let p := Pi.lift fun i => ClassicalPrestack.dmodPullback (coproductι (X' := X') i)
  have hp i : p ≫ Pi.π _ i = ClassicalPrestack.dmodPullback (coproductι i) := Pi.lift_π _ i
  refine ⟨fun F G h => yonedaEquiv.symm.injective ((cancel_mono p).1 (Pi.hom_ext _ _ fun i =>
    yonedaEquiv.injective ?_)), fun s =>
      ⟨yonedaEquiv (Pi.lift (fun i => yonedaEquiv.symm (s i)) ≫ inv p), funext fun i => ?_⟩⟩
  · rw [Category.assoc, Category.assoc, hp, yonedaEquiv_comp, yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrFun h i
  · change (ClassicalPrestack.dmodPullback (coproductι i)).app _ _ = _
    rw [← yonedaEquiv_comp, Category.assoc, ← hp, IsIso.inv_hom_id_assoc, Pi.lift_π,
      Equiv.apply_symm_apply]

variable [IsAlgClosed k] {F : (QCoh (coproduct X').deRham : SSet.{u + 1}) _⦋0⦌}

/-- A crystal on a disjoint union is coconnective exactly when its restrictions to the parts are. -/
theorem mem_perverseCoconnective_coproduct_iff : F ∈ perverseCoconnective (coproduct X') ↔
    ∀ i, (ClassicalPrestack.dmodPullback (coproductι i)).app _ F ∈ perverseCoconnective (X' i) := by
  refine ⟨fun h i d y hy n hn => (valueVanishes_dmodPullback_iff (coproductι i) F y n).2
    (h d _ ((isSmoothQuasiFiniteChart_coproductι_iff y).2 hy) n hn), fun h d z hz n hn => ?_⟩
  obtain ⟨⟨i, y⟩, rfl⟩ := (bijective_dgPointsMap (fun i => ClassicalPrestack.deRhamMap
    (coproductι (X' := X') i)) ClassicalPrestack.bijective_deRhamMap_coproductι _).2 z
  exact (valueVanishes_dmodPullback_iff (coproductι i) F y n).1
    (h i d y ((isSmoothQuasiFiniteChart_coproductι_iff y).1 hz) n hn)

/-- **A crystal on a disjoint union is perverse** exactly when its restrictions to the parts are. -/
theorem isPerverse_coproduct_iff : IsPerverse (coproduct X') F ↔
    ∀ i, IsPerverse (X' i) ((ClassicalPrestack.dmodPullback (coproductι i)).app _ F) := by
  classical
  have hs (W : ClassicalPrestack k) := (SheafSuspensions.qcoh_stable_colimits W.deRham).1
  have hq (W : ClassicalPrestack k) := (hs W).quasicategory
  have key (M N : (QCoh (coproduct X').deRham : SSet.{u + 1}) _⦋0⦌) :=
    subsingleton_hom_iff_of_bijective (x := M) (y := N) bijective_dmodPullback_coproductι
      fun i => by
        obtain ⟨z, hz⟩ := (hs (X' i)).exists_zero
        exact ⟨(isZero_hoObj hz).from_ _ ≫ (isZero_hoObj hz).to_ _⟩
  refine ⟨fun h i => ⟨fun M hM M' hs' => ?_, mem_perverseCoconnective_coproduct_iff.1 h.2 i⟩,
    fun h => ⟨fun M hM M' hs' => (key _ _).2 fun i => (h i).1 _
      (mem_perverseCoconnective_coproduct_iff.1 hM i) _
        (SheafSuspensions.isSuspension_underlyingPullback _ hs'),
      mem_perverseCoconnective_coproduct_iff.2 fun i => (h i).2⟩⟩
  let z i : (QCoh (X' i).deRham : SSet.{u + 1}) _⦋0⦌ := (hs (X' i)).exists_zero.choose
  obtain ⟨N', hN'⟩ := (bijective_dmodPullback_coproductι 0).2 (Function.update z i M')
  obtain ⟨N, hN⟩ := exists_isSuspension (hs _) N'
  replace hN' j : (ClassicalPrestack.dmodPullback (coproductι j)).app _ N' =
    Function.update z i M' j := congrFun hN' j
  refine (hN' i).trans (Function.update_self i M' z) ▸ (key _ _).1
    (h.1 N (mem_perverseCoconnective_coproduct_iff.2 fun j d y hy n hn => ?_) N' hN) i
  have hv := (valueVanishes_iff_of_isSuspension (SheafSuspensions.isSuspension_underlyingPullback
    (ClassicalPrestack.deRhamMap (coproductι j)) hN) y (n - 1)).2
  rw [sub_add_cancel] at hv
  refine hv ?_
  change ValueVanishes _ ((ClassicalPrestack.dmodPullback (coproductι j)).app _ N') y (n - 1)
  rw [hN' j]
  obtain rfl | hj := eq_or_ne j i
  · rw [Function.update_self, ← valueVanishes_iff_of_isSuspension hs', sub_add_cancel]
    exact hM d y hy n hn
  · rw [Function.update_of_ne hj]
    exact valueVanishes_of_isZeroVertex (hs (X' j)).exists_zero.choose_spec y (n - 1)

end LanglandsStatement
