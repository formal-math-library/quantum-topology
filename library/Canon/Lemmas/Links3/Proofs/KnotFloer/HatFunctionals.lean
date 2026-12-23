/-
The functionals `v̂ₛ` and `ĥₛ` of the proofs as the official chain maps on homology.
-/
import Canon.Lemmas.KnotFloer.HatCone.HatFunctionals
import Canon.Published3.KnotFloer.HatCone

/-!
# The functionals `v̂ₛ` and `ĥₛ`

The homology of the complex `B̂` of a knot in the three-sphere has dimension one, and so the proofs
take `v̂ₛ` and `ĥₛ` to be functionals, on the homology of the part of `A⁺ₛ` that the variable kills.
This part is the official complex `Âₛ`, and the functionals are the official chain maps on homology.

## Main results

* `Published3.Links.HatFunctionals.exists_cycleClass_eq`: the classes are those of the cycles of
  the official complex.
* `Published3.Links.HatFunctionals.vHat_cycleClass_eq_zero_iff`,
  `Published3.Links.HatFunctionals.hHat_cycleClass_eq_zero_iff`: the functional is zero on the class
  of a cycle exactly when the chain map sends the cycle to a boundary.
-/

noncomputable section

namespace Published3.Links.HatFunctionals

open _root_.KnotFloer HatCone PlusCone SurgeryFormula FloerAnalysis Published3.KnotFloer

variable {G : Type*} {C : KnotComplex G} {s : ℤ}

/-- The variable kills the chains of `Âₛ` in `A⁺ₛ`. -/
theorem U_projection (a : (hatAComplex C s).Chain) :
    (aTower C s).U (projection LinearMap.id _ _ a) = 0 :=
  (isHatRegion_hookRegion s).U_projection (isUpperSet_aRegion s) a

/-- A chain of `Âₛ` is a cycle exactly when it is one in `A⁺ₛ`. -/
theorem d_projection_eq_zero_iff {a : (hatAComplex C s).Chain} :
    (aTower C s).d (projection LinearMap.id _ _ a) = 0 ↔
      (hatAComplex C s).differential a = 0 := by
  have h := LinearMap.congr_fun
    ((isHatRegion_hookRegion s).projection_comp_differential (isUpperSet_aRegion s) (C := C)) a
  simp only [LinearMap.comp_apply] at h
  refine ⟨fun h0 => ?_, fun h0 => h.symm.trans (by rw [h0, map_zero])⟩
  rw [← (isHatRegion_hookRegion s).projection_injective C.alexander
    ((hatAComplex C s).differential a), h]
  exact (congrArg _ h0).trans (map_zero _)

/-- The class of a cycle of the official complex `Âₛ` in the homology of the proofs. -/
def cycleClass (a : (hatAComplex C s).Chain) (ha : (hatAComplex C s).differential a = 0) :
    hatSpace C s :=
  hatClass (projection LinearMap.id _ _ a) (U_projection a) (d_projection_eq_zero_iff.2 ha)

/-- Every class of the proofs is that of a cycle of the official complex. -/
theorem exists_cycleClass_eq (x : hatSpace C s) : ∃ a ha, cycleClass a ha = x := by
  obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq x
  have h := (isHatRegion_hookRegion s).projection_projection (isUpperSet_aRegion s) x hU
  refine ⟨projection LinearMap.id _ _ x, d_projection_eq_zero_iff.1 (by rw [h, hd]), ?_⟩
  simp only [cycleClass, h]

variable (hcol : HasSphereColumn C)

/-- The functional of a map of towers is zero on the class of a cycle exactly when the restriction
of the map sends the cycle to a boundary of `B̂`. -/
theorem hatFunctional_cycleClass_eq_zero_iff {c : ℤ}
    {f : (aComplex C s).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (hf : IsGradedChainMap (aComplex C s) (bComplex C) c f)
    (hf' : (aTower C s).IsChainMap (columnTower C) c f) {a : (hatAComplex C s).Chain}
    (ha : (hatAComplex C s).differential a = 0) :
    hatFunctional hcol hf' (cycleClass a ha) = 0 ↔
      ∃ b, (hatBComplex C).differential b = hatRestriction (hookRegion s) {p | p.1 = 0} f a := by
  have hw := (isHatRegion_hookRegion s).projection_hatRestriction (isUpperSet_aRegion s)
    isUpperSet_bRegion isHatRegion_column hf a
  have hd (b : (hatBComplex C).Chain) := LinearMap.congr_fun
    (isHatRegion_column.projection_comp_differential isUpperSet_bRegion (C := C)) b
  simp only [LinearMap.comp_apply] at hd
  have h0 : hatFunctional hcol hf' (cycleClass a ha) = columnValue hcol
    (projection LinearMap.id _ _ (hatRestriction (hookRegion s) {p | p.1 = 0} f a)) := by
    rw [hw]
    rfl
  rw [h0]
  constructor
  · intro h
    have hdw : (columnTower C).d
        (projection LinearMap.id _ _ (hatRestriction (hookRegion s) {p | p.1 = 0} f a)) = 0 := by
      rw [hw]
      exact (hf'.map_d _).symm.trans (by rw [d_projection_eq_zero_iff.2 ha, map_zero])
    obtain ⟨k, u, hu, hk⟩ := hcol.choose_spec.span _
      (isHatRegion_column.U_projection isUpperSet_bRegion
        (hatRestriction (hookRegion s) {p | p.1 = 0} f a)) hdw
    rw [hk, map_add, map_smul, columnValue_d, columnValue_choose, add_zero, smul_eq_mul,
      mul_one] at h
    rw [h, zero_smul, zero_add] at hk
    refine ⟨projection LinearMap.id _ _ u, ?_⟩
    rw [← isHatRegion_column.projection_injective C.alexander ((hatBComplex C).differential _),
      hd, isHatRegion_column.projection_projection isUpperSet_bRegion u hu]
    exact (congrArg _ hk.symm).trans (isHatRegion_column.projection_injective C.alexander _)
  · rintro ⟨b, hb⟩
    rw [← hb, hd]
    exact columnValue_d hcol _

/-- **The functional `v̂ₛ`** of the proofs is the official chain map `v̂ₛ` on homology. -/
theorem vHat_cycleClass_eq_zero_iff {a : (hatAComplex C s).Chain}
    (ha : (hatAComplex C s).differential a = 0) :
    vHat hcol s (cycleClass a ha) = 0 ↔
      ∃ b, (hatBComplex C).differential b = (hatVerticalMap C s).1 a :=
  hatFunctional_cycleClass_eq_zero_iff (f := (verticalMap C s).1) hcol (verticalMap C s).2
    isChainMap_vertical ha

/-- **The functional `ĥₛ`** of the proofs is the official chain map `ĥₛ` on homology. -/
theorem hHat_cycleClass_eq_zero_iff (hC : HasFlipEquivalence C) {a : (hatAComplex C s).Chain}
    (ha : (hatAComplex C s).differential a = 0) :
    hHat hcol hC s (cycleClass a ha) = 0 ↔
      ∃ b, (hatBComplex C).differential b = (hatHorizontalMap C s hC).1 a := by
  rw [hatHorizontalMap_eq hC.isCanonicalFlip]
  exact hatFunctional_cycleClass_eq_zero_iff (f := (horizontalMap C s hC).1) hcol
    (horizontalMap C s hC).2 (isChainMap_horizontal hC) ha

end Published3.Links.HatFunctionals

end
