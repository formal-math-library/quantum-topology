import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.DetectChart
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.ExhaustionBound

/-!
# Classes at strongly initial points and bounds at field points

Out of a sheaf whose value at a strongly initial dg point is the algebra, the classes into the
translates of a sheaf are the homology of its value there.  Over a field the endomorphisms of
such a sheaf are a field and it has no other classes.  The bound at field points holds for
coproducts of bounded sheaves.

## Main results

* `LanglandsTheory.forall_hom_shift_eq_zero_iff`: classes as homology;
* `LanglandsTheory.isIso_of_ne_zero_of_hasUnitValue`: endomorphisms over a field;
* `LanglandsTheory.isClosedUnderColimitsOfShape_fieldBound`: coproducts.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory.Triangulated

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (ha : (dgPoints.algebra Z).app _ a = algebraVertex R) (hai : IsStronglyInitial a)

/-- The endomorphisms of a sheaf whose value is the algebra act on values as scalars. -/
theorem exists_scalarEnd_eq {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) (f : U ⟶ U) :
    ∃ c : CommDGAlgCat.zeroHomology R.1, scalarEnd c _ = (valueFunctor ha).map f := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  obtain ⟨ε⟩ := hU
  let e := ε ≪≫ unitShiftZeroIso.symm
  obtain ⟨c, hc⟩ :=
    bijective_scalarEnd_unitObject.2 (e.inv ≫ (valueFunctor ha).map f ≫ e.hom)
  refine ⟨c, (cancel_mono e.hom).1 ?_⟩
  rw [← scalarEnd_naturality]
  exact (congrArg (e.hom ≫ ·) hc).trans (e.hom_inv_id_assoc _)

include hai

/-- The endomorphisms of a sheaf whose value is the algebra commute. -/
theorem comp_comm_of_hasUnitValue {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U)
    (f g : U ⟶ U) : f ≫ g = g ≫ f := by
  have := isEquivalence_valueFunctor ha hai
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  obtain ⟨c, hc⟩ := exists_scalarEnd_eq ha hU g
  refine (valueFunctor ha).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, ← hc]
  exact scalarEnd_naturality c _

variable [Preadditive (qcohHo.obj (op Z))]

/-- A non-zero endomorphism of a sheaf whose value is a field in degree zero is invertible. -/
theorem isIso_of_ne_zero_of_hasUnitValue (hR : IsField R.1.zeroHomology)
    {U : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) (f : U ⟶ U) (hf : f ≠ 0) : IsIso f := by
  have := isEquivalence_valueFunctor ha hai
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := additive_valueFunctor ha hai
  obtain ⟨c, hc⟩ := exists_scalarEnd_eq ha hU f
  let V := (valueFunctor ha).obj U
  have hmul : ∀ x y, scalarEnd (x * y) V = scalarEnd y V ≫ scalarEnd x V := fun x y =>
    congrArg (fun z : CatCenter _ => z.app V) (map_mul (scalarCenter R) x y)
  have hone : scalarEnd 1 V = 𝟙 V :=
    congrArg (fun z : CatCenter _ => z.app V) (map_one (scalarCenter R))
  have hc₀ : c ≠ 0 := by
    rintro rfl
    refine hf ((valueFunctor ha).map_injective (hc.symm.trans ?_))
    rw [Functor.map_zero]
    exact congrArg (fun z : CatCenter _ => z.app V) (map_zero (scalarCenter R))
  obtain ⟨d, hd⟩ := hR.mul_inv_cancel hc₀
  have : IsIso ((valueFunctor ha).map f) := by
    rw [← hc]
    exact ⟨scalarEnd d V, by rw [← hmul, mul_comm, hd, hone],
      by rw [← hmul, hd, hone]⟩
  exact isIso_of_reflects_iso f (valueFunctor ha)

/-- A sheaf whose value is a non-zero algebra has non-zero endomorphisms. -/
theorem nontrivial_end_of_hasUnitValue [Nontrivial R.1.zeroHomology] {U : qcohHo.obj (op Z)}
    (hU : HasUnitValue ha U) : Nontrivial (End U) := by
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := additive_valueFunctor ha hai
  refine ⟨⟨(𝟙 U : U ⟶ U), (0 : U ⟶ U), fun h => zero_ne_one (α := R.1.zeroHomology) ?_⟩⟩
  obtain ⟨ε⟩ := hU
  refine bijective_scalarEnd_unitObject.1 ((IsZero.of_iso ?_
    (ε ≪≫ unitShiftZeroIso.symm).symm).eq_of_src _ _)
  exact (IsZero.iff_id_eq_zero _).2 ((CategoryTheory.Functor.map_id _ U).symm.trans
    ((congrArg (valueFunctor ha).map h).trans ((valueFunctor ha).map_zero U U)))

/-- The maps out of a sheaf whose value is the algebra detect the homology of values in degree
zero. -/
theorem forall_hom_eq_zero_iff {U M : qcohHo.obj (op Z)} (hU : HasUnitValue ha U) :
    (∀ x : U ⟶ M, x = 0) ↔
      (moduleOf R ((pointValue ha).app _ M.as.as)).toDGModule.HomologyVanishes 0 := by
  have := isEquivalence_valueFunctor ha hai
  let := hoPreadditive (isStableCategory_moduleCategory R)
  have := hasBinaryBiproducts_hoModule R
  have := additive_valueFunctor ha hai
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  change _ ↔ (moduleOf R ((pointValue ha).app _ F)).toDGModule.HomologyVanishes 0
  obtain ⟨N, hN⟩ := exists_eq_moduleObject ((pointValue ha).app _ F)
  rw [hN, moduleOf_moduleObject, ← forall_hom_shift_unit_eq_zero_iff R 0 N]
  obtain ⟨ε⟩ := hU
  let j : (valueFunctor ha).obj (SSet.hoObj F) ≅ SSet.hoObj (moduleObject R N) :=
    eqToIso (congrArg SSet.hoObj hN)
  refine ⟨fun h f => ?_, fun h x => ?_⟩
  · obtain ⟨x, hx⟩ := (valueFunctor ha).map_surjective (ε.hom ≫ f ≫ j.inv)
    have h₀ := hx.symm.trans ((congrArg (valueFunctor ha).map (h x)).trans
      ((valueFunctor ha).map_zero _ _))
    rw [← cancel_epi ε.hom, ← cancel_mono j.inv, Category.assoc, h₀, comp_zero, zero_comp]
  · refine (valueFunctor ha).map_injective (Eq.trans ?_ ((valueFunctor ha).map_zero _ _).symm)
    rw [← cancel_epi ε.inv, ← cancel_mono j.hom, comp_zero, zero_comp]
    exact h _

omit hai [Preadditive (qcohHo.obj (op Z))]

omit [CharZero k] in
/-- The unit of an algebra without homology off degree zero has none either. -/
theorem homologyVanishes_unit_shift_zero_of_subsingleton
    (hd : ∀ q : ℤ, q ≠ 0 → Subsingleton (R.1.homologyModule q)) {n : ℤ} (hn : n ≠ 0) :
    ((SemifreeModule.unit R.1.obj).shift 0).toDGModule.HomologyVanishes n := by
  rw [SemifreeModule.unit_shift_zero]
  refine (SemifreeModule.homologyVanishes_unit_iff n).2 fun x hx hdx => ?_
  have := hd n hn
  exact (CommDGAlgCat.toHomologyModule_eq_zero_iff ⟨x, hx, hdx⟩).1 (Subsingleton.elim _ _)

/-- A sheaf with the algebra as every value at field points is bounded by zero. -/
theorem fieldBound_zero_of_hasUnitValue {U : qcohHo.obj (op Z)}
    (hU : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (hp : (dgPoints.algebra Z).app _ p = algebraVertex S), HasUnitValue hp U) :
    fieldBound Z 0 U :=
  fieldBound_iff.2 fun S p hp hS n hn => by
    obtain ⟨ε⟩ := hU S p hp
    refine homologyVanishes_moduleOf_of_iso (R := S) ε.symm ?_
    rw [moduleOf_moduleObject]
    exact homologyVanishes_unit_shift_zero_of_subsingleton hS.2 hn.ne'

/-- A coproduct of sheaves bounded at field points is bounded. -/
theorem isClosedUnderColimitsOfShape_fieldBound [HasCoproducts.{u} (qcohHo.obj (op Z))]
    (m : ℤ) (J : Type u) :
    ObjectProperty.IsClosedUnderColimitsOfShape
      (fieldBound Z m : ObjectProperty (qcohHo.obj (op Z))) (Discrete J) :=
  ⟨fun M ⟨pr⟩ => fieldBound_iff.2 fun S p hp hS n hn => by
    classical
    have := (isStableCategory_qcoh Z).quasicategory
    have := quasicategory_moduleCategory S
    let := hoPreadditive (isStableCategory_moduleCategory S)
    have hC : SSet.IsCocomplete.{u} (moduleCategory S) :=
      fun K hK q => moduleCategory_exists_isColimitCocone S K hK q
    have : HasCoproducts.{u} (SSet.hoFunctor.obj (moduleCategory S)) :=
      DiscreteDiagram.hasCoproducts.{u, u + 1} hC
    have hJ : PreservesColimitsOfShape (Discrete J) (valueFunctor hp) :=
      DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_qcoh Z)
        (fun _ _ => (preservesSmallColimits_iff _).1 (preservesSmallColimits_pointValue hp) _
          fun _ => ‹Small.{u} _›) _
    let E : SSet.hoFunctor.obj (moduleCategory S) :=
      SSet.hoObj (moduleObject S ((SemifreeModule.unit S.1.obj).shift n))
    have key : ∀ X : qcohHo.obj (op Z), (∀ f : E ⟶ (valueFunctor hp).obj X, f = 0) ↔
        (moduleOf S ((pointValue hp).app _ X.as.as)).toDGModule.HomologyVanishes n := fun X => by
      obtain ⟨F, rfl⟩ : ∃ F : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
          (SSet.hoObj F : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) = X :=
        SSet.Truncated.HomotopyCategory.mk_surjective X
      change (∀ f : E ⟶ SSet.hoObj ((pointValue hp).app _ F), f = 0) ↔
        (moduleOf S ((pointValue hp).app _ F)).toDGModule.HomologyVanishes n
      obtain ⟨N, hN⟩ := exists_eq_moduleObject ((pointValue hp).app _ F)
      rw [hN, moduleOf_moduleObject, ← forall_hom_shift_unit_eq_zero_iff S n N]
    refine (key M).1 fun f => ?_
    let Y : J → SSet.hoFunctor.obj (moduleCategory S) :=
      fun j => (valueFunctor hp).obj (pr.diag.obj ⟨j⟩)
    let e : ∐ Y ≅ (valueFunctor hp).obj M := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor Y))
      (@isColimitOfPreserves _ _ _ _ _ _ _ (valueFunctor hp) _ pr.isColimit hJ.preservesColimit)
      (Discrete.natIso fun _ => Iso.refl _)
    obtain ⟨s, hs⟩ := factorsFiniteSums_shift_unit S n Y (f ≫ e.inv)
    rw [← cancel_mono e.inv, zero_comp, ← hs, CompactThick.sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Category.assoc]
    exact (congrArg (· ≫ Sigma.ι Y j)
      ((key _).2 (fieldBound_iff.1 (pr.prop_diag_obj ⟨j⟩) S p hp hS n hn) _)).trans zero_comp⟩

section Triangulated

variable [HasShift (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh Z : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))
  {U : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hU : HasUnitValue ha U)

include hai φ hU

/-- **Classes out of a sheaf whose value is the algebra are the homology of values.** -/
theorem forall_hom_shift_eq_zero_iff (M : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})) (i : ℤ) :
    (∀ x : U ⟶ M⟦i⟧, x = 0) ↔
      (moduleOf R ((pointValue ha).app _ M.as.as)).toDGModule.HomologyVanishes (-i) := by
  let : Preadditive (qcohHo.obj (op Z)) :=
    inferInstanceAs (Preadditive (SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})))
  rw [← isZero_valueHomology_shift_iff ha φ (isStableCategory_qcoh Z) M i]
  refine (forall_hom_eq_zero_iff ha hai hU).trans ?_
  have h := isZero_valueHomology_shift_iff ha φ (isStableCategory_qcoh Z) (M⟦i⟧) 0
  rw [neg_zero] at h
  exact h.symm.trans ((valueHomologyGroup ha).mapIso
    ((shiftFunctorZero _ ℤ).app (M⟦i⟧))).isZero_iff

/-- Over an algebra without homology off degree zero there are no classes in other degrees. -/
theorem hom_shift_self_eq_zero (hd : ∀ q : ℤ, q ≠ 0 → Subsingleton (R.1.homologyModule q))
    (n : ℤ) (hn : n ≠ 0) (f : U ⟶ U⟦n⟧) : f = 0 :=
  (forall_hom_shift_eq_zero_iff ha hai φ hU U n).2 (by
    refine homologyVanishes_moduleOf_of_iso (R := R) hU.some.symm ?_
    rw [moduleOf_moduleObject]
    exact homologyVanishes_unit_shift_zero_of_subsingleton hd (neg_ne_zero.2 hn)) f

/-- A bound at field points bounds the classes over a Noetherian algebra without higher
homology. -/
theorem hom_shift_eq_zero_of_fieldBound [IsNoetherianRing R.1.zeroHomology]
    (hd : ∀ q : ℤ, q ≠ 0 → Subsingleton (R.1.homologyModule q)) {m : ℤ}
    {M : SSet.hoFunctor.obj (QCoh Z : SSet.{u + 1})} (hM : fieldBound Z m M) (i : ℤ)
    (hi : i < -m) (f : U ⟶ M⟦i⟧) : f = 0 := by
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh Z : SSet.{u + 1}) _⦋0⦌, SSet.hoObj F = M :=
    SSet.Truncated.HomotopyCategory.mk_surjective M
  refine (forall_hom_shift_eq_zero_iff ha hai φ hU _ i).2 ?_ f
  have h := forall_homologyVanishes_of_fieldBound hM hd ha (n := -i) (by omega)
  rw [valueTuple_eq_pointValue ha F] at h
  exact h 0

end Triangulated

omit [CharZero k] in
/-- The product of the polynomial line with a field is Noetherian, without higher homology. -/
theorem noetherian_discrete_tensorSemifree
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R) :
    IsNoetherianRing (tensorSemifree (polynomialDGAlgebra k 1) R).1.zeroHomology ∧
      ∀ q : ℤ, q ≠ 0 →
        Subsingleton ((tensorSemifree (polynomialDGAlgebra k 1) R).1.homologyModule q) := by
  obtain ⟨η, t, -, hη, ht⟩ := exists_polynomialDGAlgebra_coordinate (k := k)
  refine ⟨?_, fun q hq => ?_⟩
  · let : Field R.1.zeroHomology := hR.1.toField
    exact isNoetherianRing_of_surjective _ _
      (Polynomial.eval₂RingHom _ _)
      (bijective_eval₂_tensorRight η hη R.2 t ht).2
  · have := hR.2 q hq
    exact subsingleton_homologyModule_of_isFlatMap (isFlatMap_tensorRight η hη R.2)

end LanglandsTheory

end
