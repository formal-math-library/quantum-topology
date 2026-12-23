import Canon.Hecke.Star
import Canon.Lemmas.Hecke.ConjAnti
import Canon.Lemmas.Hecke.TowerInjective

/-!
# The star operation of the complex Hecke algebras

`HeckeAlgebraB.IsStarStructure` says which maps of a complex Hecke algebra to itself are its star
operation, and `HeckeAlgebraB.starAntiHom` constructs one, as a homomorphism to the opposite
algebra, for a parameter `q ≠ -1` that is real or of modulus one. For these parameters the
constructed map is the only star operation. For the other parameters `q ≠ -1` there is none, as soon
as there are two generators that satisfy a braid relation.

## Main results

* `Published.Links.HeckeStar.isStarStructure_iff`: the star operation is `starAntiHom`.
* `Published.Links.HeckeStar.exists_isStarStructure_iff`: the parameters with a star operation.
-/

open MulOpposite
open scoped ComplexConjugate

namespace Published.Links.HeckeStar

open HeckeAlgebraB

variable {q : ℂ} {n : ℕ}

section Values

variable {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n}

/-- A star operation fixes the unit. -/
theorem map_one (h : IsStarStructure q s) : s 1 = 1 := by
  simpa [h.2.2.2.1 1] using (h.2.2.1 (s 1) 1).symm

/-- The value of a star operation on a generator. -/
theorem map_T (h : IsStarStructure q s) (hq : 1 + q ≠ 0) (i : Fin (n - 1)) :
    s (T (q - 1) q i) = starGen q i := by
  have hT : T (q - 1) q i = q • (1 : HeckeAlgebraB ℂ (q - 1) q n) + (-(1 + q)) • idem q i := by
    rw [idem, smul_smul, neg_mul, mul_inv_cancel₀ hq, neg_one_smul]
    abel
  rw [starGen_eq q hq, hT, h.1, h.2.1, h.2.1, map_one h, h.2.2.2.2, map_neg, map_add,
    _root_.map_one, neg_smul]
  exact (sub_eq_add_neg _ _).symm

end Values

/-- **`HeckeAlgebraB.starAntiHom` is the star operation of `HeckeAlgebraB.IsStarStructure`.** For a
parameter `q ≠ -1` that is real or of modulus one, a map of the Hecke algebra to itself is a star
structure exactly when it is the homomorphism `starAntiHom` to the opposite algebra. -/
theorem isStarStructure_iff (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1)
    (s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n) :
    IsStarStructure q s ↔ ∀ x, op (s x) = starAntiHom q hq hβ n x := by
  have hstar (x) : starAntiHom q hq hβ n x = op (starAnti q hq hβ n x) := rfl
  simp only [hstar, op_inj]
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · induction x using Induced.induction_left with
    | h1 => rw [map_one h, starAnti_one]
    | hadd x y hx hy => rw [h.1, starAnti_add, hx, hy]
    | hsmul r x hx => rw [h.2.1, starAnti_smul, hx]
    | hmul i x hx => rw [h.2.2.1, starAnti_mul, hx, map_T h hq, starAnti_T]
  · obtain rfl : s = starAnti q hq hβ n := funext h
    exact ⟨starAnti_add hq hβ, starAnti_smul hq hβ, starAnti_mul hq hβ, starAnti_starAnti hq hβ,
      starAnti_idem hq hβ⟩

/-- The first two generators of a Hecke algebra on three or more strands are different. -/
theorem T_zero_ne_T_one (q : ℂ) (hn : 3 ≤ n) :
    T (q - 1) q (⟨0, by omega⟩ : Fin (n - 1)) ≠ T (q - 1) q ⟨1, by omega⟩ := by
  let M : Fin (3 - 1) → Matrix (Fin 2) (Fin 2) ℂ := ![!![-1, 1; 0, q], !![q, 0; q, -1]]
  let f : HeckeAlgebraB ℂ (q - 1) q 3 →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    lift (q - 1) q M
      (fun i => by
        fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply] <;> ring)
      (fun i j h => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by
          revert h; fin_cases i <;> fin_cases j <;> simp
        ext a b
        fin_cases a <;> fin_cases b <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two])
      (fun i j h => absurd j.2 (by omega))
  intro h
  have h₃ : T (q - 1) q (0 : Fin (3 - 1)) = T (q - 1) q 1 :=
    incl_injective (q - 1) q hn (by rw [incl_T, incl_T]; exact h)
  have := congrFun (congrFun (congrArg f h₃) 0) 1
  simp [f, lift_T, M] at this

/-- **The parameters with a star operation.** For `q ≠ -1`, the Hecke algebra on three or more
strands has a star structure exactly when `q` is real or of modulus one. -/
theorem exists_isStarStructure_iff (hq : 1 + q ≠ 0) (hn : 3 ≤ n) :
    (∃ s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n, IsStarStructure q s) ↔
      conj q = q ∨ q * conj q = 1 := by
  refine ⟨fun ⟨s, h⟩ => ?_, fun hβ => ⟨_, (isStarStructure_iff hq hβ _).2 fun _ => rfl⟩⟩
  have hb := congrArg s (T_braid (q - 1) q (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ rfl)
  simp only [h.2.2.1, map_T h hq, ← mul_assoc] at hb
  have h₀ := starGen_braid_sub q (⟨0, by omega⟩ : Fin (n - 1)) ⟨1, by omega⟩ rfl
  rw [hb, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at h₀
  have h₁ := h₀.resolve_right (T_zero_ne_T_one q hn)
  have h₂ : starA q + starB q * (q - 1) = (q * conj q - 1) / (1 + q) := by
    rw [starA, starB]
    field_simp
    ring
  rw [h₂, starA, starB, mul_eq_zero, mul_eq_zero, div_eq_zero_iff, div_eq_zero_iff,
    div_eq_zero_iff, sub_eq_zero, sub_eq_zero] at h₁
  have hq' := one_add_conj_ne_zero hq
  tauto

end Published.Links.HeckeStar
