/-
The two hat functionals at the label zero when a negative surgery has the tower of the unknot.
-/
import Canon.Lemmas.KnotFloer.HatCone.HatThresholds
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryLabels

/-!
# `v̂₀ = ĥ₀`

For a negative slope the bottom of the tower of the class zero is that of the unknot only if no
cycle of `A⁺₀` is carried by `v₀` to the class of the three-sphere and by `h₀` to a boundary.
Adding the tower class, none is carried the other way round either, so `v̂₀ = ĥ₀`.

## Main results

* `KnotFloer.HatCone.vHat_zero_eq_hHat_zero`
-/

noncomputable section

open Finsupp HeegaardFloer

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G}

/-- **The tower of the unknot at the label zero gives `v̂₀ = ĥ₀`.** -/
theorem vHat_zero_eq_hHat_zero (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C) {p q : ℤ}
    (hp : p < 0) (hq : 0 < q)
    (hbot : -1 ∈ towerDegrees (ZMod 2)
      (coneHomologyDegree C hC (fun n => (0 + p * n) / q) 1)) :
    vHat hcol 0 = hHat hcol hC 0 := by
  obtain ⟨b, hb, hb0⟩ := hcol.choose_spec.exists_sphereSeq
  have h := (coneShift_le_add_one_of_mem_towerDegrees hb
    (coneShift_le_two_mul hp hq le_rfl (by omega)) hbot 0).2
  have none_split : ∀ z, (aTower C 0).d z = 0 →
      (verticalMap C 0).1 z - b 0 ∈ LinearMap.range (columnTower C).d →
      (horizontalMap C 0 hC).1 z ∈ LinearMap.range (columnTower C).d → False := by
    intro z hz hv hh
    have key : ∀ j : ℤ, j = 0 → ∃ z, (aTower C j).d z = 0 ∧
        (verticalMap C j).1 z - b 0 ∈ LinearMap.range (columnTower C).d ∧
        (horizontalMap C j hC).1 z ∈ LinearMap.range (columnTower C).d := by
      rintro j rfl
      exact ⟨z, hz, hv, hh⟩
    obtain ⟨z', hz', hv', hh'⟩ := key ((0 + p * 0) / q) (by simp)
    exact h z' hz' hv' hh' (by simp [coneShift])
  refine LinearMap.ext fun a => ?_
  obtain ⟨x, hU, hd, rfl⟩ := exists_hatClass_eq a
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases two (vHat hcol 0 (hatClass x hU hd)) with hv | hv <;>
    rcases two (hHat hcol hC 0 (hatClass x hU hd)) with hh | hh <;>
    first
      | exact hv.trans hh.symm
      | skip
  · exfalso
    rw [vHat_hatClass_eq_iff, zero_smul, sub_zero] at hv
    rw [hHat_hatClass_eq_iff, one_smul, ← hb0] at hh
    obtain ⟨t, ht⟩ := exists_towerLift hb 0
    refine none_split (x + t 0) (by rw [map_add, hd, ht.d_eq, add_zero]) ?_ ?_
    · rw [map_add, ht.map_v, add_sub_cancel_right]
      exact hv
    · have h2 := add_mem hh (ht.horizontal hb hC 0)
      rw [sub_zero, ZModModule.sub_eq_add, ZModModule.sub_eq_add, add_add_add_comm,
        ZModModule.add_self, add_zero, ← map_add] at h2
      exact h2
  · exfalso
    rw [vHat_hatClass_eq_iff, one_smul, ← hb0] at hv
    rw [hHat_hatClass_eq_iff, zero_smul, sub_zero] at hh
    exact none_split x hd hv hh

end KnotFloer.HatCone

end
