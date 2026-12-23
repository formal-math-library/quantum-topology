import Canon.Bridge.Proofs.InfinityCat.CoherentNerveHom.Comparison
import Canon.DerivedGeometry.DG.Perfect
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.InfinityCat.LeftClasses.Compact
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.ModulesStable
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# The modules over a semifree algebra are presentable

Let `k` be any commutative `ℚ`-algebra and `R` a semifree dg algebra over `k`.  The shifts of `R`
are compact modules and detect equivalences, so the modules are a presentable infinity-category.
Their idempotents split up to homotopy, so the retracts of finite semifree modules are dualisable.

See more: Lurie, *Higher algebra*, Propositions 7.1.1.4 and 7.2.4.4.

## Main results

* `FurtherNotions.PerfectStack.isCardinalCompact_shift_unit` and
  `FurtherNotions.PerfectStack.detectsInvertible_unitShifts`: the shifts of the algebra.
* `FurtherNotions.PerfectStack.exists_isPresentable_moduleCategory`: presentability.
* `FurtherNotions.PerfectStack.isDualisable_of_isRetractOfFinite`: retracts of finite modules are
  dualisable.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits SSet InfinityCat
open DerivedGeometry DerivedGeometry.SemifreeModule DerivedGeometry.DGModule

namespace FurtherNotions.PerfectStack

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The mapping spaces of the coherent nerve of the semifree modules have small models. -/
theorem exists_small_homSpace_semifreeModules
    (a b : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌) :
    ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
      (f : Y ⟶ SSet.homSpace (SimplicialNerve (semifreeModules R).Obj) a b),
        SSet.IsWeakEquivalence f := by
  have : KanComplex (SSet.coneSlice.homSpace a b) :=
    (SSet.Ulift.kanComplex_iff.{u + 1} _).2 inferInstance
  obtain ⟨φ, hφ, -⟩ := SSet.coneSlice.exists_isWeakEquivalence_homSpace a b
    fun A B => inferInstance
  exact ⟨_, fun n => small_of_injective (β := (sHom _ _).obj n)
    (f := ULift.down) (fun _ _ h => ULift.ext _ _ h), φ,
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 hφ)⟩

/-- The mapping spaces of the modules over a semifree algebra have small models. -/
theorem exists_small_homSpace_moduleCategory (a b : (moduleCategory R) _⦋0⦌) :
    ∃ (Y : SSet.{u + 1}) (_ : ∀ n, Small.{u} (Y.obj n))
      (f : Y ⟶ SSet.homSpace (moduleCategory R) a b), SSet.IsWeakEquivalence f := by
  obtain ⟨Y, hY, f, hf⟩ := exists_small_homSpace_semifreeModules R
    ((moduleNerveIso R).inv.app _ a) ((moduleNerveIso R).inv.app _ b)
  have := quasicategory_moduleCategory R
  have h := (exists_small_homSpace_iff_of_trivialFibration
    (π := (moduleNerveIso R).hom) (fun _ _ _ _ => inferInstance) _ _).1 ⟨Y, hY, f, hf⟩
  rwa [(moduleNerveIso R).inv_hom_id_app_apply _ a,
    (moduleNerveIso R).inv_hom_id_app_apply _ b] at h

variable [Algebra ℚ k]

/-- **The shifts of the algebra are compact modules.** -/
theorem isCardinalCompact_shift_unit (n : ℤ) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := by
  have := quasicategory_moduleCategory R
  obtain ⟨o, ho⟩ := (isStableCategory_moduleCategory R).exists_zero
  let _ : HasZeroMorphisms ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    (isZero_hoObj ho).hasZeroMorphisms
  exact isCardinalCompact_aleph0_of_meetsFinitely (isStableCategory_moduleCategory R)
    (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p)
    (meetsFinitely_shift_unit R n) (liftsAlong_shift_unit R n)

variable {R} in
/-- A map of modules along which the homotopy classes of maps out of a shift of the unit lift
uniquely is bijective on the homology of that degree. -/
theorem homology_bijective_of_unitShift {P Q : SemifreeModule R.1.obj} {n : ℤ}
    (g : P.toDGModule ⟶ Q.toDGModule)
    (hlift : ∀ b : SSet.Edge (moduleObject R ((unit R.1.obj).shift n)) (moduleObject R Q),
      ∃ a : SSet.Edge (moduleObject R ((unit R.1.obj).shift n)) (moduleObject R P),
        edgeClass a ≫ edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) = edgeClass b)
    (hinj : ∀ a₁ a₂ : SSet.Edge (moduleObject R ((unit R.1.obj).shift n)) (moduleObject R P),
      edgeClass a₁ ≫ edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) =
        edgeClass a₂ ≫ edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) →
          edgeClass a₁ = edgeClass a₂) :
    (∀ y ∈ Q.toDGModule.cycles n, ∃ x ∈ P.toDGModule.cycles n,
      g.toLinearMap x - y ∈ Q.toDGModule.boundaries n) ∧
      ∀ x ∈ P.toDGModule.cycles n, g.toLinearMap x ∈ Q.toDGModule.boundaries n →
        x ∈ P.toDGModule.boundaries n := by
  have := quasicategory_moduleCategory R
  let u₀ : ((unit R.1.obj).shift n).basis := PUnit.unit
  have comp : ∀ f : ((unit R.1.obj).shift n).toDGModule ⟶ P.toDGModule,
      edgeClass (chainMapEdge (R := R) (homCycleOfHom f)) ≫
        edgeClass (chainMapEdge (R := R) (homCycleOfHom g)) =
          edgeClass (chainMapEdge (R := R) (homCycleOfHom (f ≫ g))) := fun f =>
    (homMk_chainMapEdge_comp _ _).trans (congrArg (fun c => edgeClass (chainMapEdge (R := R) c))
      (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨f, hf⟩ := exists_hom_unitShift hy
    obtain ⟨a, ha⟩ := hlift (chainMapEdge (homCycleOfHom f))
    obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq a
    obtain ⟨f', rfl⟩ := exists_homCycleOfHom_eq c
    rw [comp] at ha
    have h := (homClass_eq_iff_unitShift _ _ u₀).1 (homMk_chainMapEdge_eq_iff.1 ha)
    rw [DGModule.comp_apply, hf] at h
    exact ⟨_, DGModule.map_mem_cycles f' (gen_mem_cycles_unitShift _), h⟩
  · obtain ⟨f, hf⟩ := exists_hom_unitShift hx
    have h0 : edgeClass (chainMapEdge (R := R) (homCycleOfHom (f ≫ g))) =
        edgeClass (chainMapEdge (R := R)
          (homCycleOfHom ((0 : _ ⟶ P.toDGModule) ≫ g))) := by
      refine homMk_chainMapEdge_eq_iff.2 ((homClass_eq_iff_unitShift _ _ u₀).2 ?_)
      rw [DGModule.comp_apply, hf, DGModule.comp_apply, DGModule.zero_apply, map_zero, sub_zero]
      exact hb
    rw [← comp, ← comp] at h0
    have h := (homClass_eq_iff_unitShift _ _ u₀).1
      (homMk_chainMapEdge_eq_iff.1 (hinj _ _ h0))
    rwa [hf, DGModule.zero_apply, sub_zero] at h

/-- **The shifts of the unit detect invertible edges of modules.** -/
theorem detectsInvertible_unitShifts :
    DetectsInvertible
      (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := by
  have := quasicategory_moduleCategory R
  intro a b e he
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject b
  obtain ⟨c, rfl⟩ := exists_chainMapEdge_eq e
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  have hq : DGModule.quasiIsomorphisms R.1.obj g := fun n =>
    homology_bijective_of_unitShift g (exists_lift_of_solvesBoxes _ (he _ ⟨n, rfl⟩))
      (edgeClass_eq_of_solvesBoxes _ (he _ ⟨n, rfl⟩))
  have hinv := invertsEdge_moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) hq
  exact InfinityCat.isInvertibleEdge_of_edge_eq
    (show ((SSet.Edge.mk' _).map (toModuleCategory R)).edge = _ from toModuleCategory_edge g)
    (InfinityCat.IsInvertibleEdge.map hinv (toModuleCategory R))

/-- **The modules over a semifree algebra are presentable.** -/
theorem exists_isPresentable_moduleCategory :
    ∃ h : Quasicategory (moduleCategory R),
      @InfinityCat.IsPresentable.{u} (moduleCategory R) h := by
  have := quasicategory_moduleCategory R
  have hC : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hC
    (exists_small_homSpace_moduleCategory R) Cardinal.isRegular_aleph0
    (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
    (Set.forall_mem_range.2 fun n => isCardinalCompact_shift_unit R n)
    (detectsInvertible_unitShifts R)
  refine ⟨this, hC, exists_small_homSpace_moduleCategory R, _, G, Cardinal.isRegular_aleph0,
    hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hfil, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hfil, hk, hh.sset, ha⟩

/-- Idempotents split in the homotopy category of modules. -/
theorem isIdempotentComplete_moduleCategory :
    IsIdempotentComplete ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
  isIdempotentComplete_of_stable.{u, u + 1} (C := moduleCategory R)
    (isStableCategory_moduleCategory R) (moduleCategory_exists_isColimitCocone R)

variable {R} in
/-- A retract up to homotopy of a finite semifree module is dualisable. -/
theorem isDualisable_of_isRetractOfFinite {Q : SemifreeModule R.1.obj}
    (hQ : Q.IsRetractOfFinite) : IsDualisable (modProj (algebraVertex R)) (moduleObject R Q) := by
  obtain ⟨P, hP, i, hi, r, hr, hir⟩ := hQ
  have : IsIdempotentComplete ((truncation 2).obj
      (underlying (modTensorCategory R).proj : SSet.{u + 1})).HomotopyCategory :=
    isIdempotentComplete_moduleCategory R
  refine Operators.isDualisable_of_retract (C := modTensorCategory R) (b := moduleObject R P)
    { i := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨i, hi⟩).toTruncated
      r := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨r, hr⟩).toTruncated
      retract := ?_ } (isDualisable_of_finite P)
  refine (homMk_chainMapEdge_comp _ _).trans ?_
  refine Eq.trans (homMk_chainMapEdge_eq_iff.2 (Eq.symm ?_)) homMk_chainMapEdge_id
  exact QuotientAddGroup.eq_iff_sub_mem.2 hir

end FurtherNotions.PerfectStack
