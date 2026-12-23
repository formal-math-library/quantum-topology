import Canon.DerivedGeometry.DG.AtiyahNaturality

/-!
# The Atiyah class as the obstruction to a connection

The Atiyah class of a semifree module `F` over a commutative dg algebra vanishes exactly when the
jets split, and exactly when there is a connection `F → Ω ⊗ F` that commutes with the differential.

* `FurtherTheory.AtiyahConnection.atiyahClass_eq_zero_iff_section`
* `FurtherTheory.AtiyahConnection.atiyahClass_eq_zero_iff_connection`
-/

universe u v

open CategoryTheory DirectSum DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.DG

namespace FurtherTheory.AtiyahConnection

variable {k : Type v} [CommRing k] {R : CommDGAlgCat.{u} k} (F : SemifreeModule R.obj)

/-- The Atiyah class vanishes exactly when the jets split as an extension of dg modules. -/
theorem atiyahClass_eq_zero_iff_section :
    atiyahClass F = 0 ↔ ∃ s ∈ homCycles F.toDGModule (jets F) 0,
      (projectionMap F).comp s = AddMonoidHom.id F.toDGModule.carrier := by
  refine (homClass_eq_zero_iff _).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, h⟩
    rw [neg_add_cancel] at hg h
    have hi := homD_comp (M := F.toDGModule) (P := jets F) 0 0 (inclusionMap F) g
    rw [show homD ((differentials R).tensorSemifree F) (jets F) 0 (inclusionMap F) = 0 from
      (inclusionMap_mem F).2, AddMonoidHom.zero_comp, zero_add, Int.negOnePow_zero, Units.val_one,
      one_smul, zero_add, h] at hi
    have hs : sectionMap F - (inclusionMap F).comp g ∈ gradedHom F.toDGModule (jets F) 0 :=
      sub_mem (sectionMap_mem F) (by simpa using comp_mem_gradedHom (inclusionMap_mem F).1 hg)
    refine ⟨sectionMap F - (inclusionMap F).comp g, ⟨hs, ?_⟩, ?_⟩
    · change homD F.toDGModule (jets F) 0 _ = 0
      rw [map_sub, hi, inclusionMap_comp_boundaryMap, sub_self]
    · rw [AddMonoidHom.comp_sub, projectionMap_comp_sectionMap, ← AddMonoidHom.comp_assoc,
        projectionMap_comp_inclusionMap, AddMonoidHom.zero_comp, sub_zero]
  · rintro ⟨s, hs, hps⟩
    have hp : (projectionMap F).comp (sectionMap F - s) = 0 := by
      rw [AddMonoidHom.comp_sub, projectionMap_comp_sectionMap, hps, sub_self]
    refine ⟨retract (sectionMap F - s), ?_, ?_⟩
    · rw [neg_add_cancel]
      exact retract_mem (sub_mem (sectionMap_mem F) hs.1) hp
    · rw [neg_add_cancel]
      refine AddMonoidHom.ext fun x => inclusionMap_injective F ?_
      refine (DFunLike.congr_fun (inclusionMap_comp_homD (n := 0) hp) x).trans ?_
      refine Eq.trans ?_ (DFunLike.congr_fun (inclusionMap_comp_boundaryMap F) x).symm
      rw [map_sub, show homD F.toDGModule (jets F) 0 s = 0 from hs.2, sub_zero]

/-- The jet of an element. -/
noncomputable def jet : F.toDGModule.carrier →+ (jets F).carrier :=
  F.toBaseChange (derivationSection R).hom

theorem projectionMap_comp_jet : (projectionMap F).comp (jet F) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun (x : F.basis →₀ R.obj.carrier) =>
    Finsupp.ext fun i => augmentation_derivationSection_apply (x i)

theorem jet_mem {n : ℤ} {x : F.toDGModule.carrier} (hx : x ∈ F.toDGModule.deg n) :
    jet F x ∈ (jets F).deg n :=
  F.toBaseChange_mem (derivationSection R).hom hx

theorem jet_d (x : F.toDGModule.carrier) : jet F (F.toDGModule.d x) = (jets F).d (jet F x) :=
  F.toBaseChange_d (derivationSection R).hom x

/-- The map `x ↦ dr ⊗ x`, for `r` of degree `m`. -/
noncomputable def differentialTensor (m : ℤ) (r : R.obj.carrier) :
    F.toDGModule.carrier →+ ((differentials R).tensorSemifree F).carrier :=
  (differentials R).rightMulVec m (universalDerivation R r)

/-- The *Leibniz rule* for jets: the jet of `r x` is `r` times that of `x` plus `dr ⊗ x`. -/
theorem jet_smul {m : ℤ} {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) (x : F.toDGModule.carrier) :
    jet F (r • x) = inclusionMap F (differentialTensor F m r x) + r • jet F x := by
  let y : F.basis →₀ R.obj.carrier := x
  refine Finsupp.ext fun i => ?_
  let s := (zeroSection R).hom.toAlgHom
  let δ := (derivationSection R).hom.toAlgHom
  change δ (r * y i) = s (Twist.twistPow R.obj m (y i)) * (δ r - s r) + s r * δ (y i)
  have hm : δ r - s r ∈ (firstNeighbourhood R).obj.deg m :=
    sub_mem ((derivationSection R).hom.map_mem hr) ((zeroSection R).hom.map_mem hr)
  have h0 : (augmentation R).hom.toAlgHom (δ r - s r) = 0 := (universalDerivation R r).2
  have h : (δ r - s r) * δ (y i) = s (Twist.twistPow R.obj m (y i)) * (δ r - s r) := by
    rw [mul_derivationSection_eq h0, Twist.mul_eq_twistPow_mul (R := firstNeighbourhood R) hm,
      SemifreeModule.twistPow_map]
  rw [← h, map_mul, sub_mul, sub_add_cancel]

theorem smul_of_mem {M N : DGModule R.obj} {f : M.carrier →+ N.carrier}
    (hf : f ∈ homCycles M N 0) {m : ℤ} {r : R.obj.carrier} (hr : r ∈ R.obj.deg m) (x : M.carrier) :
    f (r • x) = r • f x := by
  rw [hf.1.2 hr, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

theorem d_of_mem {M N : DGModule R.obj} {f : M.carrier →+ N.carrier}
    (hf : f ∈ homCycles M N 0) (x : M.carrier) : N.d (f x) = f (M.d x) := by
  have h : homD M N 0 f x = 0 := DFunLike.congr_fun hf.2 x
  rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul, sub_eq_zero] at h
  exact h

/-- A *connection* on a semifree module that commutes with the differential: a map `F → Ω ⊗ F` of
degree zero with `D (r x) = dr ⊗ x + r D x`. -/
structure IsConnection
    (D : F.toDGModule.carrier →+ ((differentials R).tensorSemifree F).carrier) : Prop where
  map_mem : ∀ {n x}, x ∈ F.toDGModule.deg n → D x ∈ ((differentials R).tensorSemifree F).deg n
  leibniz : ∀ {m r}, r ∈ R.obj.deg m → ∀ x, D (r • x) = differentialTensor F m r x + r • D x
  map_d : ∀ x, D (F.toDGModule.d x) = ((differentials R).tensorSemifree F).d (D x)

/-- The Atiyah class vanishes exactly when there is a connection that commutes with the
differential. -/
theorem atiyahClass_eq_zero_iff_connection : atiyahClass F = 0 ↔ ∃ D, IsConnection F D := by
  rw [atiyahClass_eq_zero_iff_section]
  constructor
  · rintro ⟨s, hs, hps⟩
    have hp : (projectionMap F).comp (jet F - s) = 0 := by
      rw [AddMonoidHom.comp_sub, projectionMap_comp_jet, hps, sub_self]
    have e : ∀ x, inclusionMap F (retract (jet F - s) x) = jet F x - s x :=
      fun x => DFunLike.congr_fun (inclusionMap_comp_retract hp) x
    refine ⟨retract (jet F - s), fun {n x} hx => ?_, fun {m r} hr x => inclusionMap_injective F ?_,
      fun x => inclusionMap_injective F ?_⟩
    · have h := sub_mem (jet_mem F hx) (by simpa using hs.1.1 hx)
      rw [← e x] at h
      exact h
    · rw [e, map_add, smul_of_mem (inclusionMap_mem F) hr, e, jet_smul F hr, smul_of_mem hs hr,
        smul_sub, add_sub_assoc]
    · rw [e, ← d_of_mem (inclusionMap_mem F), e, map_sub, jet_d, d_of_mem hs]
  · rintro ⟨D, hD⟩
    refine ⟨jet F - (inclusionMap F).comp D, ⟨⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, ?_⟩, ?_⟩
    · rw [add_zero]
      exact sub_mem (jet_mem F hx) (by simpa using (inclusionMap_mem F).1.1 (hD.map_mem hx))
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      change jet F (a • x) - inclusionMap F (D (a • x)) = a • (jet F x - inclusionMap F (D x))
      rw [jet_smul F ha, hD.leibniz ha, map_add, smul_of_mem (inclusionMap_mem F) ha, smul_sub]
      abel
    · refine AddMonoidHom.ext fun x => ?_
      rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
      change (jets F).d (jet F x - inclusionMap F (D x)) -
        (jet F (F.toDGModule.d x) - inclusionMap F (D (F.toDGModule.d x))) = 0
      rw [map_sub, jet_d, hD.map_d, d_of_mem (inclusionMap_mem F), sub_self]
    · rw [AddMonoidHom.comp_sub, projectionMap_comp_jet, ← AddMonoidHom.comp_assoc,
        projectionMap_comp_inclusionMap, AddMonoidHom.zero_comp, sub_zero]

end FurtherTheory.AtiyahConnection
