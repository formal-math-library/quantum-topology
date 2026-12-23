import Canon.AlgebraicTopology.KTheory.Global.Connective.Fock
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Fin

/-!
# The inner product of products of linear forms

On products of linear forms the inner product of the polynomial model of `Sym(ℂⁿ)` is the
permanent of the matrix of inner products, so it is the invariant inner product of the symmetric
algebra.
-/

open MvPolynomial
open scoped ComplexConjugate

noncomputable section

namespace GlobalKTheory.Fock

variable {n : ℕ}

/-- The linear form with coefficients `v`. -/
def linearForm (v : Fin n → ℂ) : MvPolynomial (Fin n) ℂ := ∑ i, C (v i) * X i

/-- The derivative of a linear form. -/
theorem pderiv_linearForm (v : Fin n → ℂ) (i : Fin n) : pderiv i (linearForm v) = C (v i) := by
  classical
  simp [linearForm, pderiv_C_mul, pderiv_X, Pi.single_apply]

/-- The derivative of a finite product. -/
theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℂ) (i : Fin n) :
    pderiv i (∏ a ∈ s, f a) = ∑ a ∈ s, pderiv i (f a) * ∏ b ∈ s.erase a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc hs =>
    rw [Finset.prod_insert hc, pderiv_mul, hs, Finset.sum_insert hc, Finset.erase_insert hc,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : c ≠ a := fun h => hc (h ▸ ha)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => hc (Finset.mem_of_mem_erase h))]
    ring

/-- The product of all but one member of a family on `Fin (m + 1)`. -/
theorem prod_erase_swap {m : ℕ} (f : Fin (m + 1) → MvPolynomial (Fin n) ℂ) (j : Fin (m + 1)) :
    ∏ b ∈ Finset.univ.erase j, f b = ∏ a : Fin m, f (Equiv.swap 0 j a.succ) := by
  refine (Finset.prod_nbij (fun a : Fin m => Equiv.swap 0 j a.succ) (fun a _ => ?_) ?_ ?_
    fun a _ => rfl).symm
  · refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    exact Fin.succ_ne_zero a ((Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_left 0 j).symm))
  · exact fun a _ b _ h => Fin.succ_injective _ ((Equiv.swap 0 j).injective h)
  · intro b hb
    have hne : Equiv.swap 0 j b ≠ 0 := fun h => (Finset.mem_erase.1 hb).1
      ((Equiv.swap 0 j).injective (h.trans (Equiv.swap_apply_right 0 j).symm))
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 hne
    exact ⟨a, Finset.mem_univ _, by simp only [ha, Equiv.swap_apply_self]⟩

/-- A multiplication by a linear form in the first argument is a derivative in the second. -/
theorem pairing_linearForm_mul (v : Fin n → ℂ) (f g : MvPolynomial (Fin n) ℂ) :
    pairing (linearForm v * f) g = ∑ i, conj (v i) * pairing f (pderiv i g) := by
  classical
  rw [linearForm, Finset.sum_mul]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [pairing]
  | insert a s ha hs =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pairing_add_left, hs, mul_assoc,
      ← smul_eq_C_mul, pairing_smul_left, pairing_X_mul]

/-- Products of linear forms of different lengths are orthogonal, and for equal lengths their
inner product is the permanent of the inner products of the factors. -/
theorem pairing_prod_linearForm (m m' : ℕ) (v : Fin m → Fin n → ℂ) (w : Fin m' → Fin n → ℂ) :
    pairing (∏ a, linearForm (v a)) (∏ b, linearForm (w b)) =
      if h : m = m' then
        ∑ σ : Equiv.Perm (Fin m), ∏ a, ∑ i, conj (v a i) * w (Fin.cast h (σ a)) i
      else 0 := by
  classical
  induction m generalizing m' with
  | zero =>
    rw [Fin.prod_univ_zero, pairing_one_left, map_prod]
    rcases m' with _ | m'
    · simp
    · rw [dif_neg (Nat.succ_ne_zero m').symm, Finset.prod_eq_zero (Finset.mem_univ 0)]
      simp [linearForm]
  | succ m ih =>
    rw [Fin.prod_univ_succ, pairing_linearForm_mul]
    rcases m' with _ | m'
    · simp [pairing, dif_neg (Nat.succ_ne_zero m)]
    simp only [pderiv_finset_prod, pderiv_linearForm, prod_erase_swap, ← smul_eq_C_mul,
      pairing_sum_right, ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    by_cases h : m = m'
    · subst h
      simp only [dif_pos rfl, Fin.cast_eq_self]
      rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      simp only [dite_true, Finset.mul_sum]
      rw [Finset.sum_comm]
    · simp [dif_neg h, dif_neg fun h' : m + 1 = m' + 1 => h (Nat.succ.inj h')]

end GlobalKTheory.Fock
