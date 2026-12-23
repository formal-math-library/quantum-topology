/-
Functions on braids with a skein relation and stabilisation rules relative to a block.
-/
import Canon.Lemmas.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Hecke.BraidHom
import Canon.Braid.Stabilisation

/-!
# Uniqueness of relative Markov traces

A function on the braids on at least `r` strands with a skein relation, two rules for a
stabilisation in the middle of a product and the value zero on `r` strands is zero.

## Main results

* `FurtherTheory.KRSSEuler.eq_zero_of_skein_markov`.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Braid HeckeAlgebraB

variable {F : Type*} [Field F] {z c c' : F} {r : ℕ}

/-- **Uniqueness.** -/
theorem eq_zero_of_skein_markov (hz : z ≠ 0) (hr : 1 ≤ r) (h : ∀ N, BraidGroup N → F)
    (hskein : ∀ N, r ≤ N → ∀ (x y : BraidGroup N) (i : Fin (N - 1)),
      h N (x * BraidGroup.σ i * y) - h N (x * (BraidGroup.σ i)⁻¹ * y) = z * h N (x * y))
    (hpos : ∀ m, r ≤ m + 1 → ∀ x y : BraidGroup (m + 1),
      h (m + 2) (BraidGroup.inclSucc (m + 1) x * BraidGroup.σ (n := m + 2) (Fin.last m) *
        BraidGroup.inclSucc (m + 1) y) = c * h (m + 1) (x * y))
    (hneg : ∀ m, r ≤ m + 1 → ∀ x y : BraidGroup (m + 1),
      h (m + 2) (BraidGroup.inclSucc (m + 1) x * (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ *
        BraidGroup.inclSucc (m + 1) y) = c' * h (m + 1) (x * y))
    (hbase : ∀ y, h r y = 0) : ∀ N, r ≤ N → ∀ y, h N y = 0 := by
  let _ : Invertible (1 : F) := invertibleOne
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact hbase
  | succ N hN ih =>
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hfree : ∀ x : BraidGroup (m + 1), h (m + 2) (BraidGroup.inclSucc (m + 1) x) = 0 := by
      intro x
      have e := hskein (m + 2) (by omega) (BraidGroup.inclSucc (m + 1) x) 1 (Fin.last m)
      have e1 := hpos m hN x 1
      have e2 := hneg m hN x 1
      rw [map_one, mul_one] at e1 e2
      rw [mul_one, mul_one, mul_one, e1, e2, ih, mul_zero, mul_zero, sub_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hz
    let π := braidHom z 1 (m + 2)
    let π' := braidHom z 1 (m + 1)
    have hπ : ∀ i, π (BraidGroup.σ i) = T z 1 i := fun i => braidHom_σ z 1 i
    have hπ' : ∀ i, π' (BraidGroup.σ i) = T z 1 i := fun i => braidHom_σ z 1 i
    obtain ⟨hbar, hh, -⟩ := exists_unique_skein_descent z (m + 2) π hπ (h (m + 2))
      fun x y i => by rw [smul_eq_mul]; exact hskein (m + 2) (by omega) x y i
    have h0 : (hbar ∘ₗ (incl z 1 (Nat.le_succ (m + 1))).toLinearMap) = 0 :=
      linearMap_ext_of_map_σ z (m + 1) π' hπ' fun β => by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, incl_braidHom, hh, hfree,
          LinearMap.zero_apply]
    let B : HeckeAlgebraB F z 1 (m + 1) →ₗ[F] HeckeAlgebraB F z 1 (m + 1) →ₗ[F] F :=
      LinearMap.mk₂ F (fun x y => hbar (incl z 1 (Nat.le_succ (m + 1)) x *
          T z 1 (n := m + 2) (Fin.last m) * incl z 1 (Nat.le_succ (m + 1)) y))
        (fun x x' y => by simp [add_mul]) (fun a x y => by simp)
        (fun x y y' => by simp [mul_add]) (fun a x y => by simp)
    have h1 : B = 0 := linearMap_ext_of_map_σ z (m + 1) π' hπ' fun β =>
      linearMap_ext_of_map_σ z (m + 1) π' hπ' fun γ => by
        simp only [B, LinearMap.mk₂_apply, LinearMap.zero_apply]
        rw [incl_braidHom, incl_braidHom, ← hπ, ← map_mul, ← map_mul, hh, hpos m hN, ih, mul_zero]
    intro y
    rw [← hh]
    have hall : ∀ u : HeckeAlgebraB F z 1 (m + 1 + 1), hbar u = 0 := fun u => by
      induction u using Induced.induction_up with
      | hup x => exact LinearMap.congr_fun h0 x
      | hmid x x' =>
        rw [Induced.gen_of_lt (Nat.lt_succ_self m)]
        exact LinearMap.congr_fun (LinearMap.congr_fun h1 x) x'
      | hadd u u' hu hu' => rw [map_add, hu, hu', add_zero]
    exact hall _

end FurtherTheory.KRSSEuler
