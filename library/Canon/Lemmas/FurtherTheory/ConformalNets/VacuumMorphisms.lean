/-
Maps between vacuum sectors that commute with one half.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# Maps of vacuum sectors that commute with one half

An isomorphism of defects induces a unitary of vacuum sectors. A bounded map of vacuum sectors
intertwines the lower halves along the isomorphism exactly when it is that unitary followed by the
action of an element of the upper half, and it intertwines both halves exactly when this element
may be taken central.

## Main results

* `FurtherTheory.ConformalNets.vacuum_comm_right_iff`: maps commuting with the lower half.
* `FurtherTheory.ConformalNets.vacuum_comm_both_iff`: maps commuting with both halves.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

variable (O : FieldTheoryResults.ConformalNets.Operations) {X Y : DefectObj} (f : X ⟶ Y)

/-- **Maps of vacuum sectors over the lower half.** A bounded map commutes with the right actions
along an isomorphism of defects exactly when it is the induced unitary followed by the left action
of an element of the upper half. -/
theorem vacuum_comm_right_iff
    (T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space) :
    (∀ y v, T (((O.vacuum X.defect).sector.toBimodule.right y).unop v) =
        ((O.vacuum Y.defect).sector.toBimodule.right (f.iso.hom standard y)).unop (T v)) ↔
      ∃ b, ∀ v, T v = (O.vacuum Y.defect).sector.upper _ BiInterval.isUpper_standard b
        (SectorHom.toCLM (O.vacuumFunctor.map f) v) := by
  obtain ⟨W, hW, hT⟩ := (O.isVacuumMap_vacuumFunctor f).exists_isCanonicalUnitary
  obtain ⟨hl, hr⟩ := O.isBimoduleUnitary_vacuumIso X.defect
  obtain ⟨hl', hr'⟩ := O.isBimoduleUnitary_vacuumIso Y.defect
  let u := O.vacuumIso X.defect
  let u' := O.vacuumIso Y.defect
  constructor
  · intro h
    let t : (O.standard Y.defect).space →L[ℂ] (O.standard Y.defect).space :=
      (u'.symm.toContinuousLinearEquiv : (O.vacuum Y.defect).sector.space →L[ℂ] _) ∘L T ∘L
        (u.toContinuousLinearEquiv : (O.standard X.defect).space →L[ℂ] _) ∘L
          (W.symm.toContinuousLinearEquiv : (O.standard Y.defect).space →L[ℂ] _)
    have ht : t ∈ Set.centralizer (Set.centralizer (Set.range (O.standard Y.defect).rep)) := by
      intro z hz
      obtain ⟨y', rfl⟩ := ((O.standard Y.defect).mem_commutant z).1 hz
      obtain ⟨y, rfl⟩ := (f.iso.bijective standard).2 y'
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨w, rfl⟩ := W.surjective v
      show ((O.standard Y.defect).right (f.iso.hom standard y)).unop
          (u'.symm (T (u (W.symm (W w))))) =
        u'.symm (T (u (W.symm
          (((O.standard Y.defect).right (f.iso.hom standard y)).unop (W w)))))
      rw [← hW.right y w, W.symm_apply_apply, W.symm_apply_apply]
      refine (u'.symm_apply_eq.2 ?_).symm
      exact ((congrArg T (hr y w)).trans (h y (u w))).trans
        ((congrArg _ (u'.apply_symm_apply (T (u w))).symm).trans (hr' _ _).symm)
    obtain ⟨b, hb⟩ := (O.standard Y.defect).mem_range_rep t ht
    refine ⟨b, fun v => ?_⟩
    obtain ⟨w, rfl⟩ := u.surjective v
    have hbw : (O.standard Y.defect).rep b (W w) = u'.symm (T (u w)) := by
      rw [hb]
      show u'.symm (T (u (W.symm (W w)))) = _
      rw [W.symm_apply_apply]
    refine Eq.trans ?_ (congrArg _ (hT w).symm)
    exact ((congrArg u' hbw).trans (u'.apply_symm_apply _)).symm.trans (hl' b (W w))
  · rintro ⟨b, hb⟩ y v
    refine (hb _).trans (Eq.trans ?_ (congrArg _ (hb v)).symm)
    obtain ⟨w, rfl⟩ := u.surjective v
    refine Eq.trans (congrArg _ ((congrArg _ (hr y w).symm).trans ((hT _).trans
      ((congrArg u' (hW.right y w)).trans ((hr' _ _).trans (congrArg _ (hT w).symm)))))) ?_
    exact DFunLike.congr_fun
      ((O.vacuum Y.defect).sector.toBimodule.left_right_comm b (f.iso.hom standard y)) _

/-- **Maps of vacuum sectors over both halves.** A bounded map intertwines both halves along an
isomorphism of defects exactly when it is the induced unitary followed by the action of a central
element of the upper half. -/
theorem vacuum_comm_both_iff
    (T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space) :
    ((∀ x v, T ((O.vacuum X.defect).sector.upper _ BiInterval.isUpper_standard x v) =
        (O.vacuum Y.defect).sector.upper _ BiInterval.isUpper_standard (f.iso.hom standard x)
          (T v)) ∧
      ∀ y v, T (((O.vacuum X.defect).sector.toBimodule.right y).unop v) =
        ((O.vacuum Y.defect).sector.toBimodule.right (f.iso.hom standard y)).unop (T v)) ↔
      ∃ b, (∀ x, b * x = x * b) ∧
        ∀ v, T v = (O.vacuum Y.defect).sector.upper _ BiInterval.isUpper_standard b
          (SectorHom.toCLM (O.vacuumFunctor.map f) v) := by
  obtain ⟨W, hW, hT⟩ := (O.isVacuumMap_vacuumFunctor f).exists_isCanonicalUnitary
  obtain ⟨hl, -⟩ := O.isBimoduleUnitary_vacuumIso X.defect
  obtain ⟨hl', -⟩ := O.isBimoduleUnitary_vacuumIso Y.defect
  have key : ∀ b, (∀ v, T v = (O.vacuum Y.defect).sector.upper _ BiInterval.isUpper_standard b
      (SectorHom.toCLM (O.vacuumFunctor.map f) v)) → ∀ x w,
      T ((O.vacuum X.defect).sector.upper _ BiInterval.isUpper_standard x
          (O.vacuumIso X.defect w)) =
        O.vacuumIso Y.defect ((O.standard Y.defect).rep (b * f.iso.hom standard x) (W w)) := by
    intro b hb x w
    refine (congrArg T (hl x w).symm).trans ((hb _).trans ?_)
    rw [map_mul]
    exact (congrArg _ ((hT _).trans (congrArg _ (hW.1 x w)))).trans (hl' b _).symm
  have apply_T : ∀ b, (∀ v, T v = (O.vacuum Y.defect).sector.upper _ BiInterval.isUpper_standard b
      (SectorHom.toCLM (O.vacuumFunctor.map f) v)) → ∀ w,
      T (O.vacuumIso X.defect w) = O.vacuumIso Y.defect ((O.standard Y.defect).rep b (W w)) :=
    fun b hb w => (hb _).trans ((congrArg _ (hT w)).trans (hl' b _).symm)
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨b, hb⟩ := (vacuum_comm_right_iff O f T).1 h₂
    refine ⟨b, fun x' => ?_, hb⟩
    obtain ⟨x, rfl⟩ := (f.iso.bijective standard).2 x'
    refine (O.standard Y.defect).rep_injective (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := W.surjective v
    refine (O.vacuumIso Y.defect).injective ((key b hb x w).symm.trans ((h₁ x _).trans ?_))
    rw [map_mul]
    exact (congrArg _ (apply_T b hb w)).trans (hl' _ _).symm
  · rintro ⟨b, hc, hb⟩
    refine ⟨fun x v => ?_, (vacuum_comm_right_iff O f T).2 ⟨b, hb⟩⟩
    obtain ⟨w, rfl⟩ := (O.vacuumIso X.defect).surjective v
    refine (key b hb x w).trans (Eq.trans ?_ (congrArg _ (apply_T b hb w)).symm)
    rw [hc, map_mul]
    exact hl' _ _

end FurtherTheory.ConformalNets

end
