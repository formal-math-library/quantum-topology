/-
The pairing of cycles in the coordinates of a frame.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.FrameCoords

/-!
# Cycles in the basic cycles

A cycle on one cusp has no coefficients at the basic cycles of the others, and the pairing of two
cycles on it is the determinant of their coefficients, up to the sign of the basis.

## Main results

* `TuraevViro.GluedTetrahedra.CuspFrame.coord_eq_zero`: coefficients on other cusps vanish.
* `TuraevViro.GluedTetrahedra.CuspFrame.det_coords`: the pairing as a determinant.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra.CuspFrame

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (F : T.CuspFrame)

/-- A cycle on one cusp has no coefficients at the basic cycles of another. -/
theorem coord_eq_zero (hT : T.IsTorusCusped) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hsum : ∀ t a, ∑ b, φ t a b = 0) {c : F.Index → ℂ}
    (hc : ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ)) {h h' : T.Cusp} (hne : h' ≠ h)
    (hoff : ∀ t a, T.cuspAt t a ≠ h → ∀ b, φ t a b = 0) (s : Bool) :
    c (.inr (.inl (h', s))) = 0 := by
  have h0 := F.cuspPairing_cycle hT hsum hc h' !s
  rw [Bool.not_not, cuspPairing_eq_zero_of_disjoint fun t a => ?_] at h0
  · refine (mul_eq_zero.1 h0.symm).resolve_right fun h1 => ?_
    have h2 := F.cycle_pairing_sq hT h'
    cases s
    · rw [show (!false) = true from rfl] at h1
      rw [h1, zero_pow two_ne_zero] at h2
      exact zero_ne_one h2
    · rw [show (!true) = false from rfl, cuspPairing_swap] at h1
      rw [neg_eq_zero.1 h1, zero_pow two_ne_zero] at h2
      exact zero_ne_one h2
  · by_cases ha : T.cuspAt t a = h
    · refine Or.inr fun b => ?_
      show ((F.cycle (h', !s) t a b : ℤ) : ℂ) = 0
      rw [eq_zero_of_mem_cuspCycles (F.cycle_mem (h',
          !s)) (t := t) (a := a) (ha.trans_ne hne.symm) b,
        Int.cast_zero]
    · exact Or.inl (hoff t a ha)

/-- **The pairing of two cycles on a cusp** is the determinant of their coefficients. -/
theorem det_coords (hT : T.IsTorusCusped) {φ ψ : T.Tet → Fin 4 → Fin 4 → ℂ} (hψ : T.IsCuspCycle ψ)
    (hsum : ∀ t a, ∑ b, φ t a b = 0) {c d : F.Index → ℂ}
    (hc : ∀ t a b, φ t a b = ∑ i, c i * (F.flux i t a b : ℂ))
    (hd : ∀ t a b, ψ t a b = ∑ i, d i * (F.flux i t a b : ℂ)) {h : T.Cusp}
    (hoff : ∀ t a, T.cuspAt t a ≠ h → ∀ b, ψ t a b = 0) :
    (c (.inr (.inl (h, false))) * d (.inr (.inl (h, true))) -
        c (.inr (.inl (h, true))) * d (.inr (.inl (h, false)))) ^ 2 =
      T.cuspPairing φ ψ ^ 2 := by
  classical
  set σ := T.cuspPairing (T.complexFlux (F.cycle (h, false)))
    (T.complexFlux (F.cycle (h, true))) with hσ
  have hf := F.cuspPairing_cycle hT hψ.sum_eq_zero hd h false
  have ht := F.cuspPairing_cycle hT hψ.sum_eq_zero hd h true
  rw [show (!false) = true from rfl, cuspPairing_swap (T.complexFlux (F.cycle (h, false)))
    (T.complexFlux (F.cycle (h, true))), ← hσ] at hf
  rw [show (!true) = false from rfl, ← hσ] at ht
  have e : φ = ∑ i, c i • T.complexFlux (F.flux i) := by
    funext t a b
    simp [hc, complexFlux, Finset.sum_apply]
  have hp : T.cuspPairing φ ψ = c (.inr (.inl (h, false))) * (d (.inr (.inl (h, true))) * σ) +
      c (.inr (.inl (h, true))) * -(d (.inr (.inl (h, false))) * σ) := by
    rw [e, cuspPairing_sum_left, Fintype.sum_sum_type, Fintype.sum_sum_type,
      sum_eq_zero (s := (univ : Finset F.FreeTriangle)) fun x _ => by
        rw [F.triangle_coord hT hc x, hsum, zero_mul],
      add_zero, sum_eq_zero fun v _ => by
        rw [show F.flux (.inl v) = T.boundaryMap _ _ from rfl, complexFlux_boundaryMap,
          cuspPairing_boundary hψ _ (fun t π hπ => boundaryFlux_of_even _ t hπ), mul_zero],
      zero_add, Fintype.sum_prod_type, sum_eq_single h, Fintype.sum_bool,
      show F.flux (.inr (.inl (h, true))) = F.cycle (h, true) from rfl,
      show F.flux (.inr (.inl (h, false))) = F.cycle (h, false) from rfl,
      cuspPairing_swap ψ (T.complexFlux (F.cycle (h, true))),
      cuspPairing_swap ψ (T.complexFlux (F.cycle (h, false))), hf, ht]
    · ring
    · intro h' _ hne
      refine sum_eq_zero fun b _ => ?_
      rw [show F.flux (.inr (.inl (h', b))) = F.cycle (h', b) from rfl,
        cuspPairing_eq_zero_of_disjoint fun t a => ?_, mul_zero]
      by_cases ha : T.cuspAt t a = h
      · refine Or.inl fun x => ?_
        show ((F.cycle (h', b) t a x : ℤ) : ℂ) = 0
        rw [eq_zero_of_mem_cuspCycles (F.cycle_mem (h',
            b)) (t := t) (a := a) (ha.trans_ne hne.symm) x,
          Int.cast_zero]
      · exact Or.inr (hoff t a ha)
    · simp
  rw [hp, ← mul_one (_ ^ 2), ← F.cycle_pairing_sq hT h, ← hσ]
  ring

end TuraevViro.GluedTetrahedra.CuspFrame

end
