import Canon.Lemmas.InvariantTheory.PairingInvariants
import Canon.Lemmas.PolynomialRep.OrthogonalGeneration
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The first fundamental theorem for the orthogonal group

A tensor fixed by the tensor powers of all orthogonal matrices over `ℂ` is a combination of the
pairing tensors of the identity matrix (`InvariantTheory.mem_pairSpan_orthogonal`). The rotations
give the infinitesimal invariance and the sign changes make every index occur an even number of
times, so for a tensor `T` orthogonal to the pairing tensors the sum of the squared lengths of the
`E_ab T` would be both `m` times and at least `2 m` times that of `T`.
-/

namespace InvariantTheory

open Matrix Polynomial
open scoped ComplexOrder

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {T : (ι → Fin N) → ℂ}

/-- An invariant of the orthogonal group is annihilated by the rotations of a coordinate plane. -/
theorem derivMatrix_single_mulVec_orthogonal
    (hT : ∀ g ∈ orthogonalGroup (Fin N) ℂ, piPower ι g *ᵥ T = T) (a c : Fin N) :
    derivMatrix ι (single c a (1 : ℂ)) *ᵥ T = derivMatrix ι (single a c (1 : ℂ)) *ᵥ T := by
  rcases eq_or_ne a c with rfl | hac
  · rfl
  refine sub_eq_zero.1 (funext fun i => ?_)
  let M : Matrix (Fin N) (Fin N) ℂ[X] := of fun p q =>
    if p = c then (if q = c then 1 - X ^ 2 else if q = a then 2 * X else 0)
    else if p = a then (if q = c then -(2 * X) else if q = a then 1 - X ^ 2 else 0)
    else if p = q then 1 + X ^ 2 else 0
  have hM : ∀ p q, (M p q).eval 0 = (1 : Matrix (Fin N) (Fin N) ℂ) p q := fun p q => by
    simp only [M, of_apply, one_apply]
    by_cases hp : p = c <;> by_cases hp' : p = a <;> by_cases hq : q = c <;>
      by_cases hq' : q = a <;> by_cases hpq : p = q <;>
        simp [hp, hp', hq, hq', hpq, hac, hac.symm] <;> subst_vars <;> simp_all
  have hM' : ∀ p q, (derivative (M p q)).eval 0 =
      (single c a (1 : ℂ) - single a c 1 + (single c a (1 : ℂ) - single a c 1) :
        Matrix (Fin N) (Fin N) ℂ) p q := fun p q => by
    simp only [M, of_apply, Matrix.add_apply, Matrix.sub_apply, single]
    by_cases hp : p = c <;> by_cases hp' : p = a <;> by_cases hq : q = c <;>
      by_cases hq' : q = a <;> by_cases hpq : p = q <;>
        simp [hp, hp', hq, hq', hpq, hac, hac.symm, Ne.symm, eq_comm]
          <;> norm_num
  have h := derivMatrix_mulVec_eq_derivative M hM hM' T i
  have hne : (1 + X ^ 2 : ℂ[X]) ≠ 0 := fun h0 => by simpa using congrArg (eval 0) h0
  have hp : (piPower ι M *ᵥ fun j => Polynomial.C (T j)) i =
      (1 + X ^ 2) ^ Fintype.card ι * Polynomial.C (T i) := by
    refine mul_left_cancel₀ hne (Polynomial.funext fun t => ?_)
    by_cases ht : 1 + t ^ 2 = 0
    · simp [ht]
    have hev : M.map (eval t) = (1 + t ^ 2) •
        OrthogonalGroup.rotationMatrix c a ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) := by
      ext p q
      simp only [M, Matrix.map_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
        OrthogonalGroup.rotationMatrix]
      split_ifs <;> simp <;> field_simp
    have hg := hT _ (OrthogonalGroup.rotationMatrix_mem hac.symm
      (c := (1 - t ^ 2) / (1 + t ^ 2)) (s := 2 * t / (1 + t ^ 2)) (by field_simp; ring))
    have hev' : eval t ((piPower ι M *ᵥ fun j => Polynomial.C (T j)) i) =
        (piPower ι (M.map (eval t)) *ᵥ T) i := by
      simp [mulVec, dotProduct, piPower, piProd, eval_finsetSum, eval_prod]
    rw [eval_mul, eval_mul, hev', hev, piPower_smul, smul_mulVec, hg]
    simp
  rw [hp] at h
  rw [derivMatrix_add, derivMatrix_sub, add_mulVec, sub_mulVec] at h
  simpa [derivative_mul, derivative_pow] using h

/-- In an invariant of the orthogonal group every index occurs an even number of times. -/
theorem even_card_of_ne_zero (hT : ∀ g ∈ orthogonalGroup (Fin N) ℂ, piPower ι g *ᵥ T = T)
    {i : ι → Fin N} (hi : T i ≠ 0) (a : Fin N) :
    Even (Finset.univ.filter fun x => i x = a).card := by
  have h := congrFun (hT _ (OrthogonalGroup.signMatrix_mem a)) i
  have hd : (piPower ι (OrthogonalGroup.signMatrix a) *ᵥ T) i =
      (∏ x, if i x = a then (-1 : ℂ) else 1) * T i := by
    simp only [mulVec, dotProduct, piPower, piProd, of_apply]
    rw [Finset.sum_eq_single i]
    · exact congrArg (· * T i) (Finset.prod_congr rfl fun x _ => diagonal_apply_eq _ _)
    · intro j _ hj
      obtain ⟨x, hx⟩ := Function.ne_iff.1 hj
      refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ x) ?_) _
      exact diagonal_apply_ne _ (Ne.symm hx)
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [hd, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h
  exact (neg_one_pow_eq_one_iff_even (by norm_num)).1
    (mul_right_cancel₀ hi (h.trans (one_mul _).symm))

/-- For an invariant of the orthogonal group the diagonal part of the sum of the squared lengths
of the infinitesimal translates is at least twice the number of factors. -/
theorem two_mul_card_mul_le (hT : ∀ g ∈ orthogonalGroup (Fin N) ℂ, piPower ι g *ᵥ T = T) :
    (2 * Fintype.card ι : ℂ) * (star T ⬝ᵥ T) ≤
      ∑ a, star (derivMatrix ι (single a a (1 : ℂ)) *ᵥ T) ⬝ᵥ
        (derivMatrix ι (single a a (1 : ℂ)) *ᵥ T) := by
  have hdiag : ∀ a i, (derivMatrix ι (single a a (1 : ℂ)) *ᵥ T) i =
      ((Finset.univ.filter fun x => i x = a).card : ℂ) * T i := fun a i => by
    rw [derivMatrix_mulVec, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : i x = a
    · subst hx; simp [single]
    · simp [single, hx, Ne.symm hx]
  calc (2 * Fintype.card ι : ℂ) * (star T ⬝ᵥ T)
      ≤ ∑ i, ((∑ a, (Finset.univ.filter fun x => i x = a).card ^ 2 : ℕ) : ℂ) *
          (star (T i) * T i) := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : T i = 0
        · simp [hi]
        refine mul_le_mul_of_nonneg_right ?_ (star_mul_self_nonneg _)
        have : 2 * Fintype.card ι ≤ ∑ a, (Finset.univ.filter fun x => i x = a).card ^ 2 := by
          rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := i) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          obtain ⟨r, hr⟩ := even_card_of_ne_zero hT hi a
          rw [hr]
          nlinarith [Nat.le_mul_self r]
        exact_mod_cast this
    _ = _ := by
        simp only [dotProduct, Pi.star_apply, hdiag, Nat.cast_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
        simp
        ring

/-- The first fundamental theorem for the orthogonal group: its invariant tensors are combinations
of the pairing tensors of the identity matrix. -/
theorem mem_pairSpan_orthogonal (hT : ∀ g ∈ orthogonalGroup (Fin N) ℂ, piPower ι g *ᵥ T = T) :
    T ∈ pairSpan (1 : Matrix (Fin N) (Fin N) ℂ) ι := by
  refine mem_pairSpan (G := orthogonalGroup (Fin N) ℂ)
    (fun g hg => by rw [mul_one]; exact (mem_orthogonalGroup_iff _ _).1 hg)
    (fun g hg => by rw [mul_one]; exact (mem_orthogonalGroup_iff' _ _).1 hg)
    (fun κ _ _ _ S hS horth => ?_) hT
  have hB : ∀ a c : Fin N, (of fun b f => (1 : Matrix (Fin N) (Fin N) ℂ) a b *
      (1 : Matrix (Fin N) (Fin N) ℂ) c f) = single a c (1 : ℂ) := fun a c => by
    ext b f
    simp [single, one_apply, ite_and]
    split_ifs <;> rfl
  have h := sum_derivMatrix_dot (ω := (1 : Matrix (Fin N) (Fin N) ℂ)) (ε := 1) (by simp)
    (fun a c => by rw [hB]; exact derivMatrix_single_mulVec_orthogonal hS a c) horth
  let F : Fin N → Fin N → ℂ := fun a c => star (derivMatrix κ (single c a (1 : ℂ)) *ᵥ S) ⬝ᵥ
    (derivMatrix κ (single c a (1 : ℂ)) *ᵥ S)
  have hF : ∀ a c, 0 ≤ F a c := fun a c => dotProduct_star_self_nonneg _
  have hle : (2 * Fintype.card κ : ℂ) * (star S ⬝ᵥ S) ≤ 1 * Fintype.card κ * (star S ⬝ᵥ S) :=
    ((two_mul_card_mul_le hS).trans (Finset.sum_le_sum fun a _ =>
      Finset.single_le_sum (f := F a) (fun c _ => hF a c) (Finset.mem_univ a))).trans_eq h
  have h0 : (Fintype.card κ : ℂ) * (star S ⬝ᵥ S) = 0 := by
    refine le_antisymm ?_ (mul_nonneg (Nat.cast_nonneg _) (dotProduct_star_self_nonneg S))
    have := sub_nonpos.2 hle
    convert this using 1
    ring
  exact dotProduct_star_self_eq_zero.1
    ((mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 Fintype.card_pos.ne'))

end InvariantTheory
