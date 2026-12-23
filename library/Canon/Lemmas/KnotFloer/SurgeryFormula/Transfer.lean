/-
The surgery cones of equivalent knot complexes.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeMap
import Canon.Lemmas.KnotFloer.SurgeryFormula.FlipTransfer

/-!
# Transfer of surgery cones along equivalences of knot complexes

Equivalent knot complexes with the homology of the sphere on both axes have the same flips up to
equivalence and isomorphic cone homology for every pair of flips, with the relative grading when
the labels are consecutive.  So the surgery formula holds of a knot complex when it holds of an
equivalent one.

## Main results

* `SurgeryFormula.KnotEquivalence.nonempty_coneHomology_equiv`: the homology modules agree.
* `SurgeryFormula.KnotEquivalence.hasRelativelyGradedEquiv`: the graded pieces agree.
-/

noncomputable section

open Finsupp HeegaardFloer
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {G G' : Type*}

/-- A homotopy between two maps is one between them in the other order. -/
theorem IsRegionHomotopy.symm {P : GradedUComplex G} {Q : GradedUComplex G'} {c : ℤ}
    {f g H : P.Chain →ₗ[ZMod 2] Q.Chain} (h : IsRegionHomotopy P Q c f g H) :
    IsRegionHomotopy P Q c g f H :=
  ⟨h.map_U, h.hom, fun v => (add_comm _ _).trans (h.eq v)⟩

/-- The shift that leads from `A⁺ₛ` to `C{j ≥ 0}` keeps the levels outside `A⁺ₛ` out. -/
theorem mem_aRegion_of_sub_mem (s i j : ℤ) (h : (i - s, j - s) ∈ bRegion') :
    (i, j) ∈ aRegion s :=
  le_max_of_le_right (show (0 : ℤ) ≤ j - s from h)

/-- The projection from `A⁺ₛ` to `B⁺` keeps the levels outside `A⁺ₛ` out. -/
theorem mem_aRegion_of_mem_bRegion (s i j : ℤ) (h : (i - 0, j - 0) ∈ bRegion) :
    (i, j) ∈ aRegion s :=
  le_max_of_le_left (show (0 : ℤ) ≤ i by simpa [bRegion] using h)

namespace KnotEquivalence

variable {C : KnotComplex G} {C' : KnotComplex G'} (E : KnotEquivalence C C')
  (e : FlipEquivalence C) (s : ℤ → ℤ)

/-- An equivalence commutes with the vertical maps. -/
theorem vertical (k : ℤ) (v : (aComplex C k).Chain) :
    (verticalMap C' k).1 (onRegion C C' (aRegion k) E.toMap v) =
      E.onB ((verticalMap C k).1 v) := by
  rw [verticalMap_eq_regionShift, verticalMap_eq_regionShift]
  exact (LinearMap.congr_fun (E.isFilteredMap_toMap.onRegion_comp_shift isUpperSet_bRegion
    (mem_aRegion_of_mem_bRegion k)) v).symm

/-- An equivalence commutes with the powers of `U` that lead to `C{j ≥ 0}`. -/
theorem onB'_comp_shift (k : ℤ) :
    regionShift C' k (aRegion k) bRegion' ∘ₗ onRegion C C' (aRegion k) E.toMap =
      E.onB' ∘ₗ regionShift C k (aRegion k) bRegion' :=
  (E.isFilteredMap_toMap.onRegion_comp_shift isUpperSet_bRegion'
    (mem_aRegion_of_sub_mem k)).symm

/-- The homotopy for the horizontal map of label `k`. -/
theorem horizontal (k : ℤ) :
    IsRegionHomotopy (aComplex C k) (bComplex C') (-(2 * k))
      ((horizontalMap C' k (E.mapFlip e)).1 ∘ₗ onRegion C C' (aRegion k) E.toMap)
      (E.onB ∘ₗ (horizontalMap C k e).1)
      (E.onB ∘ₗ e.1 ∘ₗ onRegion C C bRegion' E.homotopy ∘ₗ
        regionShift C k (aRegion k) bRegion') := by
  rw [horizontalMap_eq_regionShift, horizontalMap_eq_regionShift,
    LinearMap.comp_assoc, E.onB'_comp_shift]
  exact (((E.isRegionHomotopy isUpperSet_bRegion').comp_right (isRegionMap_regionShift C k)
    (add_zero _)).comp_left (isGradedChainMap_iff.1 e.2.1.1) (add_zero _)).comp_left
      (E.isRegionMap isUpperSet_bRegion) (add_zero _)

/-- The homotopy for the horizontal map of label `k` of the map back. -/
theorem horizontal_symm (k : ℤ) :
    IsRegionHomotopy (aComplex C' k) (bComplex C) (-(2 * k))
      ((horizontalMap C k e).1 ∘ₗ onRegion C' C (aRegion k) E.invMap)
      (E.symm.onB ∘ₗ (horizontalMap C' k (E.mapFlip e)).1)
      (onRegion C C bRegion E.homotopy ∘ₗ e.1 ∘ₗ E.symm.onB' ∘ₗ
        regionShift C' k (aRegion k) bRegion') := by
  rw [horizontalMap_eq_regionShift, horizontalMap_eq_regionShift, LinearMap.comp_assoc,
    show regionShift C k (aRegion k) bRegion' ∘ₗ onRegion C' C (aRegion k) E.invMap =
      E.symm.onB' ∘ₗ regionShift C' k (aRegion k) bRegion' from E.symm.onB'_comp_shift k]
  exact ((E.isRegionHomotopy isUpperSet_bRegion).comp_right
    ((isGradedChainMap_iff.1 e.2.1.1).comp ((E.symm.isRegionMap isUpperSet_bRegion').comp
      (isRegionMap_regionShift C' k) (add_zero _)) (add_zero _)) (add_zero _)).symm

/-- The maps of all copies, from the cones of a flip to those of the flip it gives. -/
def copyMaps : CopyMaps C e C' (E.mapFlip e) s where
  onA n := onRegion C C' (aRegion (s n)) E.toMap
  onB := E.onB
  corr n := E.onB ∘ₗ e.1 ∘ₗ onRegion C C bRegion' E.homotopy ∘ₗ
    regionShift C (s n) (aRegion (s n)) bRegion'
  isRegionMap_onA n := E.isRegionMap (isUpperSet_aRegion (s n))
  isRegionMap_onB := E.isRegionMap isUpperSet_bRegion
  vertical n := E.vertical (s n)
  horizontal n := E.horizontal e (s n)

/-- The maps of all copies back. -/
def copyMapsSymm : CopyMaps C' (E.mapFlip e) C e s where
  onA n := onRegion C' C (aRegion (s n)) E.invMap
  onB := E.symm.onB
  corr n := onRegion C C bRegion E.homotopy ∘ₗ e.1 ∘ₗ E.symm.onB' ∘ₗ
    regionShift C' (s n) (aRegion (s n)) bRegion'
  isRegionMap_onA n := E.symm.isRegionMap (isUpperSet_aRegion (s n))
  isRegionMap_onB := E.symm.isRegionMap isUpperSet_bRegion
  vertical n := E.symm.vertical (s n)
  horizontal n := E.horizontal_symm e (s n)

include E in
/-- Equivalent complexes, each with one flip up to homotopy, have isomorphic cone homology. -/
theorem nonempty_coneHomology_equiv (hC : HasFlipEquivalence C) (hC' : HasFlipEquivalence C')
    (step : ℤ) :
    Nonempty (coneHomology C hC s step ≃ₗ[(ZMod 2)[X]] coneHomology C' hC' s step) := by
  obtain ⟨Φ⟩ := nonempty_coneHomology_equiv_of_maps (E.copyMaps (flipEquivalence C hC) s)
    (E.copyMapsSymm (flipEquivalence C hC) s)
    (fun n => ⟨_, E.isRegionHomotopy (isUpperSet_aRegion (s n))⟩)
    ⟨_, E.isRegionHomotopy isUpperSet_bRegion⟩
    (fun n => ⟨_, E.symm.isRegionHomotopy (isUpperSet_aRegion (s n))⟩)
    ⟨_, E.symm.isRegionHomotopy isUpperSet_bRegion⟩ step
  obtain ⟨Ψ⟩ := nonempty_coneHomology_equiv_flip hC' (E.mapFlip (flipEquivalence C hC)) s step
  exact ⟨Φ.trans Ψ.symm⟩

include E in
/-- With consecutive labels the relatively graded modules agree. -/
theorem hasRelativelyGradedEquiv (hC : HasFlipEquivalence C) (hC' : HasFlipEquivalence C') :
    HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1)
      (coneHomologyDegree C' hC' s 1) :=
  hasRelativelyGradedEquiv_trans (hasRelativelyGradedEquiv_of_maps
    (E.copyMaps (flipEquivalence C hC) s) (E.copyMapsSymm (flipEquivalence C hC) s)
    (fun n => ⟨_, E.isRegionHomotopy (isUpperSet_aRegion (s n))⟩)
    ⟨_, E.isRegionHomotopy isUpperSet_bRegion⟩
    (fun n => ⟨_, E.symm.isRegionHomotopy (isUpperSet_aRegion (s n))⟩)
    ⟨_, E.symm.isRegionHomotopy isUpperSet_bRegion⟩)
    (hasRelativelyGradedEquiv_symm
      (hasRelativelyGradedEquiv_flip hC' (E.mapFlip (flipEquivalence C hC)) s))

end KnotEquivalence

end KnotFloer.SurgeryFormula

end
