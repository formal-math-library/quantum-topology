/-
The alternatization of a bilinear pairing of two alternating values.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Alternatization of a pairing of pairs

If a four-linear map is `B (A (w 0) (w 1)) (A (w 2) (w 3))` with `A` alternating and `B`
symmetric, its alternatization is eight times the sum over the three splittings of four vectors
into two pairs.

## Main results

* `MultilinearMap.alternatization_bilinear_pairs`
-/

/-- The twenty-four terms of the alternatization of a symmetric pairing of two alternating values
reduce to the three splittings into pairs. -/
theorem MultilinearMap.alternatization_bilinear_pairs {V L : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup L] (m : MultilinearMap ℝ (fun _ : Fin 4 ↦ V) ℝ) (A : V → V → L) (B : L → L → ℝ)
    (hA : ∀ a b, A a b = -A b a) (hB : ∀ x y, B x y = B y x) (hneg : ∀ x y, B (-x) y = -B x y)
    (hm : ∀ w : Fin 4 → V, m w = B (A (w 0) (w 1)) (A (w 2) (w 3))) (v : Fin 4 → V) :
    MultilinearMap.alternatization m v =
      8 * (B (A (v 0) (v 1)) (A (v 2) (v 3)) - B (A (v 0) (v 2)) (A (v 1) (v 3)) +
        B (A (v 0) (v 3)) (A (v 1) (v 2))) := by
  have hneg' : ∀ x y, B x (-y) = -B x y := fun x y => by rw [hB, hneg, hB]
  have hm' : ∀ w : Fin 4 → V, m w = B (A (w 0) (w (Fin.succ 0)))
      (A (w (Fin.succ (Fin.succ 0))) (w (Fin.succ (Fin.succ (Fin.succ 0))))) := hm
  simp only [MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply, hm',
    Finset.univ_perm_fin_succ, Finset.sum_map, Equiv.toEmbedding_apply, ← Finset.univ_product_univ,
    Finset.sum_product, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  simp [Equiv.Perm.decomposeFin.symm_sign, Equiv.swap_apply_def, Units.smul_def, hA (v 1) (v 0),
    hA (v 2) (v 0), hA (v 3) (v 0), hA (v 2) (v 1), hA (v 3) (v 1), hA (v 3) (v 2), hneg, hneg',
    hB (A (v 2) (v 3)) (A (v 0) (v 1)), hB (A (v 1) (v 3)) (A (v 0) (v 2)),
    hB (A (v 1) (v 2)) (A (v 0) (v 3))]
  ring
