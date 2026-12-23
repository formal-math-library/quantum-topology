import Canon.Lemmas.KnotFloer.HatCone.ConeKilled
import Canon.Lemmas.Links3.Proofs.KnotFloer.HatFunctionals

/-!
# The map of the hat cone on homology

The map of the hat cone in the proofs goes from the sum of the homology groups of the complexes
`Âₛ` with `s = ⌊n / q⌋`, for all integers `n`, to a sum of copies of the field with two elements,
the homology of `B̂`. Its part for the labels `i + p n` is the official chain map `D̂` of the
structure `i` on homology.

## Main results

* `Published3.Links.HatConeMap.exists_cycleClass_eq`: the families of classes are those of the
  cycles of the sum of the complexes.
* `Published3.Links.HatConeMap.hatConeMap_apply_eq_zero_iff`: a component of the map vanishes on
  the classes of a cycle iff this component of the image of the cycle is a boundary.
-/

noncomputable section

open DirectSum HeegaardFloer FloerAnalysis KnotFloer KnotFloer.HatCone KnotFloer.PlusCone
  KnotFloer.SurgeryFormula Published3.KnotFloer Published3.Links.HatFunctionals

namespace Published3.Links.HatConeMap

variable {G : Type*} {C : KnotComplex G}

/-- Every family of classes is that of a cycle of the sum of the complexes `Âₛ`. -/
theorem exists_cycleClass_eq (s : ℤ → ℤ) (x : Π₀ n, (hatSpace C (s n) : Type _)) :
    ∃ (a : ⨁ n : ℤ, (hatAComplex C (s n)).Chain)
      (ha : ∀ n, (hatAComplex C (s n)).differential (a n) = 0),
      ∀ n, x n = cycleClass (a n) (ha n) := by
  classical
  choose a ha hx using fun n => HatFunctionals.exists_cycleClass_eq (x n)
  let b : ⨁ n : ℤ, (hatAComplex C (s n)).Chain := DFinsupp.mk x.support fun n => a n
  have h (n : ℤ) : b n = if n ∈ x.support then a n else 0 := DFinsupp.mk_apply
  refine ⟨b, fun n => ?_, fun n => ?_⟩
  · rw [h]
    split_ifs
    · exact ha n
    · exact map_zero _
  · by_cases hn : n ∈ x.support
    · simp only [h, if_pos hn, hx]
    · simp only [h, if_neg hn]
      rw [DFinsupp.notMem_support_iff.1 hn]
      exact (hatClass_eq_zero.2 ⟨0, map_zero _, (map_zero _).trans (map_zero _).symm⟩).symm

variable (i p q : ℤ)

/-- A component of the chain map. -/
theorem hatConeMap_apply (e : FlipEquivalence C)
    (a : ⨁ n : ℤ, (hatAComplex C ((i + p * n) / q)).Chain) (m : ℤ) :
    Published3.KnotFloer.hatConeMap C e i p q a m =
      (hatVerticalMap C ((i + p * m) / q)).1 (a m) +
        (hatHorizontalMap C ((i + p * (m - 1)) / q) e).1 (a (m - 1)) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb, DirectSum.add_apply, DirectSum.add_apply, map_add,
      map_add, add_add_add_comm]
  | of n a =>
    rw [Published3.KnotFloer.hatConeMap, ← DirectSum.lof_eq_of (ZMod 2), DirectSum.toModule_lof,
      LinearMap.add_apply, DirectSum.add_apply]
    simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
    congr 1
    · rcases eq_or_ne m n with rfl | h
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
    · rcases eq_or_ne (m - 1) n with rfl | h
      · rw [DirectSum.of_eq_same, sub_add_cancel, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero, DirectSum.of_eq_of_ne]
        omega

/-- The map of the hat cone sends cycles to cycles. -/
theorem differential_hatConeMap (e : FlipEquivalence C)
    (a : ⨁ n : ℤ, (hatAComplex C ((i + p * n) / q)).Chain)
    (ha : ∀ n, (hatAComplex C ((i + p * n) / q)).differential (a n) = 0) (m : ℤ) :
    (hatBComplex C).differential (Published3.KnotFloer.hatConeMap C e i p q a m) = 0 := by
  have h1 := LinearMap.congr_fun (hatVerticalMap C ((i + p * m) / q)).2.1 (a m)
  have h2 := LinearMap.congr_fun (hatHorizontalMap C ((i + p * (m - 1)) / q) e).2.1 (a (m - 1))
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, map_zero] at h1 h2
  rw [hatConeMap_apply, map_add, ← h1, ← h2, add_zero]

/-- The map of the hat cone in the proofs is the chain map `D̂` on homology: its component with the
label `i + p m` vanishes on a family of classes iff, for a cycle that represents the classes with
the labels `i + p n`, the component of the image with the label `m` is a boundary. -/
theorem hatConeMap_apply_eq_zero_iff (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)
    {a : ⨁ n : ℤ, (hatAComplex C ((i + p * n) / q)).Chain}
    {ha : ∀ n, (hatAComplex C ((i + p * n) / q)).differential (a n) = 0}
    {x : Π₀ n, (hatSpace C (n / q) : Type _)}
    (hx : ∀ n, x (i + p * n) = cycleClass (a n) (ha n)) (m : ℤ) :
    KnotFloer.HatCone.hatConeMap hcol hC (fun n => n / q) p x (i + p * m) = 0 ↔
      ∃ b, (hatBComplex C).differential b = Published3.KnotFloer.hatConeMap C hC i p q a m := by
  have hlabel : ∀ n, n = i + p * (m - 1) → hHat hcol hC (n / q) (x n) =
      hHat hcol hC ((i + p * (m - 1)) / q) (x (i + p * (m - 1))) := by
    rintro _ rfl
    rfl
  have hw : projection LinearMap.id _ _ (Published3.KnotFloer.hatConeMap C hC i p q a m) =
      (verticalMap C ((i + p * m) / q)).1 (projection LinearMap.id _ _ (a m)) +
        (horizontalMap C ((i + p * (m - 1)) / q) hC).1
          (projection LinearMap.id _ _ (a (m - 1))) := by
    rw [hatConeMap_apply, map_add, hatHorizontalMap_eq hC.isCanonicalFlip]
    exact congrArg₂ (· + ·)
      ((isHatRegion_hookRegion _).projection_hatRestriction (isUpperSet_aRegion _)
        isUpperSet_bRegion isHatRegion_column (verticalMap C _).2 _)
      ((isHatRegion_hookRegion _).projection_hatRestriction (isUpperSet_aRegion _)
        isUpperSet_bRegion isHatRegion_column (horizontalMap C _ hC).2 _)
  have hd (b : (hatBComplex C).Chain) :
      projection LinearMap.id _ _ ((hatBComplex C).differential b) =
        (columnTower C).d (projection LinearMap.id _ _ b) :=
    LinearMap.congr_fun
      (isHatRegion_column.projection_comp_differential isUpperSet_bRegion (C := C)) b
  rw [KnotFloer.HatCone.hatConeMap, coneMap_apply, hlabel _ (by ring), hx, hx, cycleClass,
    cycleClass, vHat_hatClass, hHat_hatClass, ← map_add, ← hw]
  constructor
  · intro h
    have hz := hd (Published3.KnotFloer.hatConeMap C hC i p q a m)
    rw [differential_hatConeMap i p q hC a ha, map_zero] at hz
    obtain ⟨u, hu, he⟩ := exists_killed_eq hcol
      (isHatRegion_column.U_projection isUpperSet_bRegion _) hz.symm
    rw [h, zero_smul, zero_add] at he
    refine ⟨projection LinearMap.id _ _ u, ?_⟩
    rw [← isHatRegion_column.projection_injective C.alexander
        ((hatBComplex C).differential _), hd,
      isHatRegion_column.projection_projection isUpperSet_bRegion u hu, ← he,
      isHatRegion_column.projection_injective]
  · rintro ⟨b, hb⟩
    rw [← hb, hd, columnValue_d]

end Published3.Links.HatConeMap
