/-
The transposition of two by two matrices is positive and not completely positive.
-/
import Canon.Lemmas.VonNeumann.EllTwoStandardForm

/-!
# The transposition of two by two matrices

All two by two matrices form the standard space of their own algebra, with the positive matrices as
cone. The transposition keeps the cone and is not completely positive.

## Main definitions

* `FurtherNotions.ConformalNets.Transposition.transposition`: the transposition.

## Main results

* `FurtherNotions.ConformalNets.Transposition.transposition_mem_cone`: it is positive.
* `FurtherNotions.ConformalNets.Transposition.exists_sum_not_nonneg`: it is not completely positive.
-/

open VonNeumannAlgebra VonNeumannAlgebra.EllTwo GroupVonNeumann
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FurtherNotions.ConformalNets.Transposition

/-- The transposition of two by two matrices. -/
def transposition : GroupL2 (Bool × Bool) →L[ℂ] GroupL2 (Bool × Bool) :=
  ((lpReindex (Equiv.prodComm Bool Bool)).toContinuousLinearEquiv :
    GroupL2 (Bool × Bool) →L[ℂ] GroupL2 (Bool × Bool))

/-- The transpose of a product of a column and a row. -/
theorem transposition_pairing (u v : GroupL2 Bool) :
    transposition (pairing (Equiv.refl _) u v) = pairing (Equiv.refl _) v u :=
  lp.ext (funext fun _ => mul_comm _ _)

/-- **The transpose of a positive matrix is positive.** -/
theorem transposition_mem_cone {v : GroupL2 (Bool × Bool)} (hv : v ∈ (standard Bool).cone) :
    transposition v ∈ (standard Bool).cone := fun u => by
  have h := hv (conj Bool u)
  rw [conj_conj, ← transposition_pairing] at h
  exact h.trans_eq ((lpReindex (Equiv.prodComm Bool Bool)).inner_map_map _ (transposition v))

/-- The matrix with first column `a` and second column `0`. -/
def column (a : GroupL2 Bool) : (allOperators (GroupL2 Bool)).toStarSubalgebra :=
  ⟨InnerProductSpace.rankOne ℂ a (delta false), mem_allOperators _⟩

/-- Two such matrices act on the first matrix unit from the two sides. -/
theorem column_conj_column (a b : GroupL2 Bool) :
    (standard Bool).rep (column a) ((standard Bool).J ((standard Bool).rep (column b)
      (delta (false, false)))) = pairing (Equiv.refl _) a (conj Bool b) := by
  have h : ∀ a u : GroupL2 Bool, (standard Bool).rep (column a)
      (pairing (Equiv.refl _) (delta false) u) = pairing (Equiv.refl _) a u := fun a u =>
    (amp_pairing _ _ _ _).trans (by
      have hn : ((‖(delta false : GroupL2 Bool)‖ : ℝ) : ℂ) ^ 2 = 1 :=
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _).symm.trans
          ((inner_delta_left _ _).trans (delta_apply_self _))
      simp [column, hn])
  have e : (delta (false, false) : GroupL2 (Bool × Bool)) =
      pairing (Equiv.refl _) (delta false) (delta false) := (pairing_delta (Equiv.refl _) _ _).symm
  rw [e, h]
  refine (congrArg _ (flipConj_pairing _ _)).trans ?_
  rw [conj_delta]
  exact h _ _

/-- **The transposition is not completely positive.** -/
theorem exists_sum_not_nonneg :
    ∃ (y z : Bool → (allOperators (GroupL2 Bool)).toStarSubalgebra) (v : GroupL2 (Bool × Bool)),
      v ∈ (standard Bool).cone ∧ ¬ 0 ≤ ∑ p, ∑ q,
        ⟪(standard Bool).rep (z p) ((standard Bool).J ((standard Bool).rep (z q) v)),
          transposition ((standard Bool).rep (y p)
            ((standard Bool).J ((standard Bool).rep (y q) v)))⟫_ℂ := by
  let a : Bool → GroupL2 Bool := fun p => if p then -delta false else delta true
  have hi : ∀ (u : GroupL2 Bool) p, ⟪u, delta p⟫_ℂ = starRingEnd ℂ (u p) := fun u p => by
    rw [← inner_conj_symm, inner_delta_left]
  refine ⟨fun p => column (delta p), fun p => column (a p), delta (false, false), fun u => ?_, ?_⟩
  · have e : (delta (false, false) : GroupL2 (Bool × Bool)) =
        pairing (Equiv.refl _) (delta false) (delta false) :=
      (pairing_delta (Equiv.refl _) _ _).symm
    rw [e]
    refine le_of_le_of_eq ?_ (inner_pairing _ _ _ _ _).symm
    rw [hi, hi, conj_apply, Complex.mul_conj]
    exact Complex.zero_le_real.2 (Complex.normSq_nonneg _)
  · have h : ∀ p q, ⟪(standard Bool).rep (column (a p)) ((standard Bool).J
        ((standard Bool).rep (column (a q)) (delta (false, false)))),
        transposition ((standard Bool).rep (column (delta p)) ((standard Bool).J
          ((standard Bool).rep (column (delta q)) (delta (false, false)))))⟫_ℂ =
        starRingEnd ℂ (a p q) * a q p := fun p q => by
      rw [column_conj_column, column_conj_column, transposition_pairing, conj_delta]
      refine (inner_pairing _ _ _ _ _).trans ?_
      rw [hi, hi, conj_apply, Complex.conj_conj]
    have h₀ : (delta false : GroupL2 Bool) true = 0 := delta_apply_ne (by simp)
    have h₁ : (delta true : GroupL2 Bool) false = 0 := delta_apply_ne (by simp)
    simp only [h]
    simp [a, h₀, h₁, delta_apply_self, Complex.le_def]

end FurtherNotions.ConformalNets.Transposition

end
